From Stdlib Require Import List Classes.RelationClasses Setoid Morphisms String.

From McPTS Require Import PtsSignature LibTactics Base.
From McPTS.Core.Syntactic Require Export Syntax.
From Sumatra Require Import Modes Multiplicity Semiring Tactics.
From LContext Require Import Base Predicates Join Scaling JoinPredicates SemiringSingleton.


Import Syntax_Notations.
Local Open Scope sumatra_scope.

(** Context exhaustion *)
Notation "⊢wk Γ" := (ctx_is_zero Γ) (in custom judg at level 80, Γ custom ctx at level 10) : mcpts_scope.
(** Context lookups *)
Reserved Notation "'#' x : A ∈ Γ" (in custom judg at level 80, x constr at level 0, A custom exp, Γ custom ctx at level 50).
(** Judgments for global contexts *)
(** Judgments for local contexts *)
Reserved Notation "⊢ Γ" (in custom judg at level 80, Γ custom ctx).
Reserved Notation "⊢ Γ ≈ Γ'" (in custom judg at level 80, Γ custom ctx, Γ' custom ctx).
Reserved Notation "⊢ Γ ⊆ Γ'" (in custom judg at level 80, Γ custom ctx, Γ' custom ctx).
(** Judgments for expressions *)
Reserved Notation "Γ ⊢[ ϕ ] M : A" (in custom judg at level 80, Γ custom ctx, M custom exp, A custom exp, ϕ constr at level 0).
Reserved Notation "Γ ⊢[ ϕ ] M ≈ M' : A" (in custom judg at level 80, Γ custom ctx, M custom exp, M' custom exp, A custom exp, ϕ constr at level 0).
(** Judgments for types *)
Reserved Notation "Γ ⊢[ ϕ ] A" (in custom judg at level 80, Γ custom ctx, A custom exp, ϕ constr at level 0).
Reserved Notation "Γ ⊢[ ϕ ] A ≈ A'" (in custom judg at level 80, Γ custom ctx, A custom exp, A' custom exp, ϕ constr at level 0).
Reserved Notation "Γ ⊢[ ϕ ] A ⊆ A'" (in custom judg at level 80, Γ custom ctx, A custom exp, A' custom exp, ϕ constr at level 0).
(** Judgments for substitutions *)
Reserved Notation "Γ ⊢s σ : Δ" (in custom judg at level 80, Γ custom ctx, σ custom exp, Δ custom ctx).
Reserved Notation "Γ ⊢s σ ≈ σ' : Δ" (in custom judg at level 80, Γ custom ctx, σ custom exp, σ' custom exp, Δ custom ctx).

(** Expressions are typed either in the Present fragment, where resource usage
    is considered, or in Erased, where usage is unrestricted. *)
Inductive fragment : Set := Erased | Present.
Definition frag_grade (P : PtsSig) (ϕ : fragment) : R P :=
  match ϕ with
  | Erased => sr_zero
  | Present => sr_one
  end.

Generalizable All Variables.

(** * Judgments definition *)
(** Lookup in local contexts *)
Inductive ctx_lookup {P : PtsSig} : nat -> typ P -> ctx P -> Prop :=
  | here : `({{ #0 : A[Wk] ∈ Γ, A⊠ρ }})
  | there : `({{ #n : A ∈ Γ }} -> {{ #(S n) : A[Wk] ∈ Γ, B⊠ρ }})
where "'#' x : A ∈ Γ" := (ctx_lookup x A Γ) (in custom judg) : type_scope.

#[export]
  Hint Constructors ctx_lookup : mcpts.

(** Well-formedness for local contexts *)
Inductive wf_ctx {P : PtsSig} : ctx P -> Prop :=
| wf_ctx_empty : {{ ⊢ ⋅ }}
| wf_ctx_extend :
  `( {{ ⊢ Γ }} ->
     {{ Γ ⊢[Erased] A }} ->
     {{ ⊢ Γ, A⊠ρ }} )
where "⊢ Γ" := (wf_ctx Γ) (in custom judg) : type_scope


(** subtyping for local contexts *)
with wf_ctx_subtyp {P : PtsSig} : ctx P -> ctx P -> Prop :=
| wf_ctx_sub_empty : {{ ⊢ ⋅ ⊆ ⋅ }}
| wf_ctx_sub_extend : 
  `( {{ ⊢ Γ ⊆ Γ' }} ->
     {{ Γ ⊢[Erased] A }} ->
     {{ Γ' ⊢[Erased] A' }} ->
     {{ Γ ⊢[Erased] A ⊆ A' }} ->
     {{ ⊢ Γ, A⊠ρ ⊆ Γ', A'⊠ρ }} )
where "⊢ Γ ⊆ Γ'" := (wf_ctx_subtyp Γ Γ') (in custom judg) : type_scope

(** Well-formedness for expressions (i.e. typing) *)
with wf_exp {P : PtsSig} : ctx P -> fragment -> typ P -> exp P -> Prop :=
(** Sorts *)
| wf_exp_st :
  `( Ax_typ P s1 s2 ->
     {{ ⊢ Γ }} ->
     {{ Γ ⊢[ϕ] Sort@s1 : Sort@s2 }} )

(** Functions *)
| wf_exp_pi :
  `( forall (r : Ru_pi P s1 s2 s3),
      {{ Γ ⊢[ϕ] A : Sort@s1 }} ->
      {{ Γ, A⊠π ⊢[ϕ] B : Sort@s2 }} ->
      {{ Γ ⊢[ϕ] Π r π A B : Sort@s3 }} )
| wf_exp_fn :
  `( forall (r : Ru_pi P s1 s2 s3),
        {{ Γ ⊢[Erased] A : Sort@s1 }} ->
        {{ Γ, A⊠sr_zero ⊢[Erased] B : Sort@s2 }} ->
        {{ Γ, A⊠π ⊢[ϕ] M : B }} ->
        {{ Γ ⊢[ϕ] λ r π A B M : Π r π A B }} )
| wf_exp_app :
  `( forall  (r : Ru_pi P s1 s2 s3),
        {{ Γ ⊢[Erased] A : Sort@s1 }} ->
        {{ Γ, A⊠sr_zero ⊢[Erased] B : Sort@s2 }} ->
        {{ Γ1 ⊢[ϕ] M : Π r π A B }} ->
        {{ Γ2 ⊢[ϕ'] N : A }} ->
        (frag_grade P ϕ' = sr_zero <-> frag_grade P ϕ = sr_zero \/ π = sr_zero) ->
        (Γ1 ⋈ π • Γ2 ≡ Γ) ->
        {{ Γ ⊢[ϕ] M N : B[Id,,N] }} )

(** Variables *)
| wf_exp_vlookup_erased :
  `( {{ ⊢ Γ }} ->
     {{ #x : A ∈ Γ }} ->
     {{ Γ ⊢[Erased] #x : A }} )

| wf_exp_vlookup_present :
  `( {{ ⊢ Γ }} ->
     {{ #x : A ∈ Γ }} ->
     ctx_is_singleton Γ x (frag_grade P Present) -> 
     {{ Γ ⊢[Present] #x : A }} )

   
(** Naturals **)
(* | wf_exp_nat : *)
(*   `( forall (r : Ru_nat P s), *)
(*         {{ ⊢ Γ }} -> *)
(*         {{ Γ ⊢ ℕ: Sort@s }} ) *)
(* | wf_exp_zero : *)
(*   `(forall (r : Ru_nat P s), *)
(*         {{ ⊢ Γ }} -> *)
(*         {{ Γ ⊢ zero : ℕ}} ) *)
(* | wf_exp_succ : *)
(*   `( forall (r : Ru_nat P s), *)
(*         {{ Γ ⊢ M : ℕ}} -> *)
(*         {{ Γ ⊢ succ M : ℕ}} ) *)
(* | wf_exp_natrec : *)
(*   `( forall (r : Ru_nat P s), *)
(*         {{ Γ, ℕ ⊢ A }} -> *)
(*         {{ Γ ⊢ MZ : A[Id,,zero] }} -> *)
(*         {{ Γ, ℕ, A ⊢ MS : A[Wk∘Wk,,succ #1] }} -> *)
(*         {{ Γ ⊢ M : ℕ}} -> *)
(*         {{ Γ ⊢ rec M return A | zero -> MZ | succ -> MS end : A[Id,,M] }} ) *)

| wf_exp_sub :
  `( {{ Γ ⊢s σ : Γ' }} ->
     {{ Γ' ⊢[ϕ] M : A }} ->
     {{ Γ' ⊢[Erased] A }} ->
     {{ Γ ⊢[ϕ] M[σ] : A[σ] }} )

| wf_exp_conv :
  `( {{ Γ ⊢[ϕ] M : A }} ->
     (* We have these extra argument for soundness. *)
     {{ Γ ⊢[Erased] A }} ->
     {{ Γ ⊢[Erased] A' }} ->
     {{ Γ ⊢[Erased] A ⊆ A' }} ->
     {{ Γ ⊢[ϕ] M : A' }} )
where "Γ ⊢[ ϕ ] M : A" := (wf_exp Γ ϕ A M) (in custom judg) : type_scope

(** Equality for expressions *)
with wf_exp_eq {P : PtsSig} : ctx P -> fragment -> typ P -> exp P -> exp P -> Prop :=
| wf_exp_eq_typ_sub :
  `( {{ Γ ⊢[ϕ] Sort@s1 : Sort@s2 }} ->
     {{ Γ' ⊢[ϕ] Sort@s1 : Sort@s2 }} ->
     {{ Γ ⊢s σ : Γ' }} ->
     {{ Γ ⊢[ϕ] Sort@s1[σ] ≈ Sort@s1 : Sort@s2 }} )

| wf_exp_eq_pi_sub :
  `( forall (r : Ru_pi P s1 s2 s3),
        {{ Γ ⊢s σ : Γ' }} ->
        {{ Γ' ⊢[ϕ] A : Sort@s1 }} ->
        {{ Γ', A⊠π ⊢[ϕ] B : Sort@s2 }} ->
        {{ Γ ⊢[ϕ] (Π r π A B)[σ] ≈ Π r π A[σ] B[q σ] : Sort@s3 }} )
| wf_exp_eq_pi_cong :
  `( forall (r : Ru_pi P s1 s2 s3),
        {{ Γ ⊢[ϕ] A : Sort@s1 }} ->
        {{ Γ ⊢[ϕ] A ≈ A' : Sort@s1 }} ->
        {{ Γ, A⊠π ⊢[ϕ] B ≈ B' : Sort@s2 }} ->
        {{ Γ ⊢[ϕ] Π r π A B ≈ Π r π A' B' : Sort@s3 }} )
| wf_exp_eq_fn_cong :
  `( forall (r : Ru_pi P s1 s2 s3),
        {{ Γ ⊢[Erased] A : Sort@s1 }} ->
        {{ Γ ⊢[Erased] A ≈ A' : Sort@s1 }} ->
        {{ Γ, A⊠sr_zero ⊢[Erased] B : Sort@s2 }} ->
        {{ Γ, A⊠sr_zero ⊢[Erased] B ≈ B' : Sort@s2 }} ->
        {{ Γ, A⊠π ⊢[ϕ] M ≈ M' : B }} ->
        {{ Γ ⊢[ϕ] λ r π A B M ≈ λ r π A' B' M' : Π r π A B }} )
| wf_exp_eq_fn_sub :
  `( forall (r : Ru_pi P s1 s2 s3),
        {{ Γ ⊢s σ : Γ' }} ->
        {{ Γ' ⊢[Erased] A : Sort@s1 }} ->
        {{ Γ', A⊠sr_zero ⊢[Erased] B : Sort@s2 }} ->
        {{ Γ', A⊠π ⊢[ϕ] M : B }} ->
        {{ Γ ⊢[ϕ] (λ r π A B M)[σ] ≈ λ r π A[σ] B[q σ] M[q σ] : (Π r π A B)[σ] }} )
| wf_exp_eq_app_cong :
  `( forall (r : Ru_pi P s1 s2 s3),
        {{ Γ ⊢[Erased] A : Sort@s1 }} ->
        {{ Γ, A⊠sr_zero ⊢[Erased] B : Sort@s2 }} ->
        {{ Γ1 ⊢[ϕ] M ≈ M' : Π r π A B }} ->
        {{ Γ2 ⊢[ϕ'] N ≈ N' : A }} ->
        (frag_grade P ϕ' = sr_zero <-> frag_grade P ϕ = sr_zero \/ π = sr_zero) ->
        (Γ1 ⋈ π • Γ2 ≡ Γ) ->
        {{ Γ ⊢[ϕ] M N ≈ M' N' : B[Id,,N] }} )
| wf_exp_eq_app_sub :
  `( forall (r : Ru_pi P s1 s2 s3),
        {{ Γ ⊢s σ : Γ' }} ->
        {{ Γ' ⊢[Erased] A : Sort@s1 }} ->
        {{ Γ', A⊠sr_zero ⊢[Erased] B : Sort@s2 }} ->
        {{ Γ'1 ⊢[ϕ] M : Π r π A B }} ->
        {{ Γ'2 ⊢[ϕ'] N : A }} ->
        ((frag_grade P ϕ' = sr_zero) <-> (frag_grade P ϕ = sr_zero \/ π = sr_zero)) ->
        (Γ'1 ⋈ π • Γ'2 ≡ Γ') ->
        {{ Γ ⊢[ϕ] (M N)[σ] ≈ M[σ] N[σ] : B[σ,,N[σ]] }} )
| wf_exp_eq_pi_beta :
  `( forall (r : Ru_pi P s1 s2 s3),
        {{ Γ ⊢[Erased] A : Sort@s1 }} ->
        {{ Γ, A⊠sr_zero ⊢[Erased] B : Sort@s2 }} ->
        {{ Γ1, A⊠π ⊢[ϕ] M : B }} ->
        {{ Γ2 ⊢[ϕ'] N : A }} ->
        ((frag_grade P ϕ' = sr_zero) <-> (frag_grade P ϕ = sr_zero \/ π = sr_zero)) ->
        (Γ1 ⋈ π • Γ2 ≡ Γ) ->
        {{ Γ ⊢[ϕ] (λ r π A B M) N ≈ M[Id,,N] : B[Id,,N] }} )
| wf_exp_eq_pi_eta :
  `( forall (r : Ru_pi P s1 s2 s3),
        {{ Γ ⊢[Erased] A : Sort@s1 }} ->
        {{ Γ, A⊠sr_zero ⊢[Erased] B : Sort@s2 }} ->
        {{ Γ ⊢[ϕ] M : Π r π A B }} ->
        {{ Γ ⊢[ϕ] M ≈ λ r π A B (M[Wk] #0) : Π r π A B }} )

(** Naturals **)
(* | wf_exp_eq_nat_sub : *)
(*   `( forall (r : Ru_nat P s), *)
(*         {{ Γ ⊢s σ : Γ' }} -> *)
(*         {{ Γ ⊢ (ℕ)[σ] ≈ ℕ : Sort@s }} ) *)
(* | wf_exp_eq_zero_sub : *)
(*   `( forall (r : Ru_nat P s), *)
(*         {{ Γ ⊢s σ : Γ' }} -> *)
(*         {{ Γ ⊢ zero[σ] ≈ zero : ℕ}} ) *)
(* | wf_exp_eq_succ_sub : *)
(*   `( forall (r : Ru_nat P s), *)
(*         {{ Γ ⊢s σ : Γ' }} -> *)
(*         {{ Γ' ⊢ M : ℕ}} -> *)
(*         {{ Γ ⊢ (succ M)[σ] ≈ succ (M[σ]) : ℕ}} ) *)
(* | wf_exp_eq_succ_cong : *)
(*   `( forall (r : Ru_nat P s), *)
(*         {{ Γ ⊢ M ≈ M' : ℕ}} -> *)
(*         {{ Γ ⊢ succ M ≈ succ M' : ℕ}} ) *)
(* | wf_exp_eq_natrec_cong : *)
(*   `( forall (r : Ru_nat P s), *)
(*         {{ Γ, ℕ ⊢ A }} -> *)
(*         {{ Γ, ℕ ⊢ A' }} -> *)
(*         {{ Γ, ℕ ⊢ A ≈ A' }} -> *)
(*         {{ Γ ⊢ MZ ≈ MZ' : A[Id,,zero] }} -> *)
(*         {{ Γ, ℕ, A ⊢ MS ≈ MS' : A[Wk∘Wk,,succ #1] }} -> *)
(*         {{ Γ ⊢ M ≈ M' : ℕ}} -> *)
(*         {{ Γ ⊢ rec M return A | zero -> MZ | succ -> MS end ≈ rec M' return A' | zero -> MZ' | succ -> MS' end : A[Id,,M] }} ) *)
(* | wf_exp_eq_natrec_sub : *)
(*   `( forall (r : Ru_nat P s), *)
(*         {{ Γ ⊢s σ : Γ' }} -> *)
(*         {{ Γ', ℕ ⊢ A }} -> *)
(*         {{ Γ' ⊢ MZ : A[Id,,zero] }} -> *)
(*         {{ Γ', ℕ, A ⊢ MS : A[Wk∘Wk,,succ #1] }} -> *)
(*         {{ Γ' ⊢ M : ℕ}} -> *)
(*         {{ Γ ⊢ rec M return A | zero -> MZ | succ -> MS end[σ] ≈ rec M[σ] return A[q σ] | zero -> MZ[σ] | succ -> MS[q (q σ)] end : A[σ,,M[σ]] }} ) *)
(* | wf_exp_eq_nat_beta_zero : *)
(*   `( forall (r : Ru_nat P s), *)
(*         {{ Γ, ℕ ⊢ A }} -> *)
(*         {{ Γ ⊢ MZ : A[Id,,zero] }} -> *)
(*         {{ Γ, ℕ, A ⊢ MS : A[Wk∘Wk,,succ #1] }} -> *)
(*         {{ Γ ⊢ rec zero return A | zero -> MZ | succ -> MS end ≈ MZ : A[Id,,zero] }} ) *)
(* | wf_exp_eq_nat_beta_succ : *)
(*   `( forall (r : Ru_nat P s), *)
(*         {{ Γ, ℕ ⊢ A }} -> *)
(*         {{ Γ ⊢ MZ : A[Id,,zero] }} -> *)
(*         {{ Γ, ℕ, A ⊢ MS : A[Wk∘Wk,,succ #1] }} -> *)
(*         {{ Γ ⊢ M : ℕ}} -> *)
(*         {{ Γ ⊢ rec succ M return A | zero -> MZ | succ -> MS end ≈ MS[Id,,M,,rec M return A | zero -> MZ | succ -> MS end] : A[Id,,succ M] }} ) *)

(** Local variables *)
| wf_exp_eq_var_erased :
  `( {{ ⊢ Γ }} ->
     {{ #x : A ∈ Γ }} ->
     {{ Γ ⊢[Erased] #x ≈ #x : A }} )
| wf_exp_eq_var_present :
  `( {{ ⊢ Γ }} ->
     {{ #x : A ∈ Γ }} ->
     ctx_is_singleton Γ x (frag_grade P Present) -> 
     {{ Γ ⊢[Present] #x ≈ #x : A }} )

| wf_exp_eq_var_0_sub :
  `( {{ Γ1 ⊢s σ : Γ' }} ->
     {{ Γ' ⊢[Erased] A }} ->
     {{ Γ2 ⊢[ϕ] M : A[σ] }} ->
     (Γ1 ⋈ ρ • Γ2 ≡ Γ) ->
     {{ Γ ⊢[ϕ] #0[σ,,M] ≈ M : A[σ] }} )
| wf_exp_eq_var_S_sub_erased :
  `( {{ Γ1 ⊢s σ : Γ' }} ->
     {{ Γ' ⊢[Erased] A }} ->
     {{ Γ2 ⊢[Erased] M : A[σ] }} ->
     {{ #x : B ∈ Γ' }} ->
     (Γ1 ⋈ ρ • Γ2 ≡ Γ) ->
     {{ Γ ⊢[Erased] #(S x)[σ,,M] ≈ #x[σ] : B[σ] }} )
| wf_exp_eq_var_S_sub_present :
  `( {{ Γ1 ⊢s σ : Γ' }} ->
     {{ Γ' ⊢[Erased] A }} ->
     {{ Γ2 ⊢[Present] M : A[σ] }} ->
     {{ #x : B ∈ Γ' }} ->
     (Γ1 ⋈ ρ • Γ2 ≡ Γ) ->
     ctx_is_singleton Γ' x (frag_grade P Present) ->
     {{ Γ ⊢[Present] #(S x)[σ,,M] ≈ #x[σ] : B[σ] }} )
| wf_exp_eq_var_weaken_erased :
  `( {{ ⊢ Γ, B⊠sr_zero }} ->
     {{ #x : A ∈ Γ }} ->
     {{ Γ, B⊠sr_zero ⊢[Erased] #x[Wk] ≈ #(S x) : A[Wk] }} )
| wf_exp_eq_var_weaken_present :
  `( {{ ⊢ Γ, B⊠sr_zero }} ->
     {{ #x : A ∈ Γ }} ->
     ctx_is_singleton Γ x (frag_grade P Present) ->
     {{ Γ, B⊠sr_zero ⊢[Present] #x[Wk] ≈ #(S x) : A[Wk] }} )

(** Substitution propagation *)
| wf_exp_eq_sub_cong :
  `( {{ Γ' ⊢[Erased] A }} ->
     {{ Γ' ⊢[ϕ] M ≈ M' : A }} ->
     {{ Γ ⊢s σ ≈ σ' : Γ' }} ->
     {{ Γ ⊢[ϕ] M[σ] ≈ M'[σ'] : A[σ] }} )
| wf_exp_eq_sub_id :
  `( {{ Γ ⊢[ϕ] M : A }} ->
     {{ Γ ⊢[ϕ] M[Id] ≈ M : A }} )
| wf_exp_eq_sub_compose :
  `( {{ Γ ⊢s τ : Γ' }} ->
     {{ Γ' ⊢s σ : Γ'' }} ->
     {{ Γ'' ⊢[ϕ] M : A }} ->
     {{ Γ'' ⊢[Erased] A }} ->
     {{ Γ ⊢[ϕ] M[σ∘τ] ≈ M[σ][τ] : A[σ∘τ] }} )
   
(** Rules not related to specific term constructors *) 
| wf_exp_eq_conv :
  `( {{ Γ ⊢[ϕ] M ≈ M' : A }} ->
     {{ Γ ⊢[Erased] A' }} ->
     {{ Γ ⊢[Erased] A ⊆ A' }} ->
     {{ Γ ⊢[ϕ] M ≈ M' : A' }} )
| wf_exp_eq_sym :
  `( {{ Γ ⊢[ϕ] M ≈ M' : A }} ->
     {{ Γ ⊢[ϕ] M' ≈ M : A }} )
| wf_exp_eq_trans :
  `( {{ Γ ⊢[ϕ] M ≈ M' : A }} ->
     {{ Γ ⊢[ϕ] M' ≈ M'' : A }} ->
     {{ Γ ⊢[ϕ] M ≈ M'' : A }} )
where "Γ ⊢[ ϕ ] M ≈ M' : A" := (wf_exp_eq Γ ϕ A M M') (in custom judg) : type_scope

(** Well-formedness for types *)
with wf_typ {P : PtsSig} : ctx P -> fragment -> typ P -> Prop :=
| wf_typ_st :
  `( {{ ⊢ Γ }} ->
     {{ Γ ⊢[ϕ] Sort@s }})
| wf_typ_exp :
  `( {{ Γ ⊢[ϕ] A : Sort@s }} ->
     {{ Γ ⊢[ϕ] A }})
| wf_typ_sub :
  `( {{ Γ ⊢s σ : Γ' }} ->
     {{ Γ' ⊢[ϕ] A }} ->
     {{ Γ ⊢[ϕ] A[σ] }} )
where "Γ ⊢[ ϕ ] A" := (wf_typ Γ ϕ A) (in custom judg) : type_scope

(** Equality for types *)
with wf_typ_eq {P : PtsSig} : ctx P -> fragment -> typ P -> typ P -> Prop :=
| wf_typ_eq_sorted :
  `( {{ Γ ⊢[ϕ] A ≈ B : Sort@s }} ->
     {{ Γ ⊢[ϕ] A ≈ B }} )
| wf_typ_eq_sub_sort :
  `( {{ Γ ⊢s σ : Γ' }} ->
     {{ Γ ⊢[ϕ] Sort@s1[σ] ≈ Sort@s1 }} )
| wf_typ_eq_sub_cong :
  `( {{ Γ' ⊢[ϕ] A ≈ A' }} ->
     {{ Γ ⊢s σ ≈ σ' : Γ' }} ->
     {{ Γ ⊢[ϕ] A[σ] ≈ A'[σ'] }} )
| wf_typ_eq_sub_compose :
  `( {{ Γ ⊢s τ : Γ' }} ->
     {{ Γ' ⊢s σ : Γ'' }} ->
     {{ Γ'' ⊢[ϕ] A  }} ->
     {{ Γ ⊢[ϕ] A[σ∘τ] ≈ A[σ][τ] }} )   
| wf_typ_eq_sym :
  `( {{ Γ ⊢[ϕ] A ≈ B }} ->
     {{ Γ ⊢[ϕ] B ≈ A }} )
| wf_typ_eq_trans :
  `( {{ Γ ⊢[ϕ] A ≈ B }} ->
     {{ Γ ⊢[ϕ] B ≈ D }} ->
     {{ Γ ⊢[ϕ] A ≈ D }} )
where "Γ ⊢[ ϕ ] A ≈ A'" := (wf_typ_eq Γ ϕ A A') (in custom judg) : type_scope

(** Subtyping for types *)
with wf_typ_subtyp {P : PtsSig} : ctx P -> fragment -> typ P -> typ P -> Prop :=
| wf_typ_subtyp_refl :
  `( {{ Γ ⊢[ϕ] A ≈ B }} ->
     {{ Γ ⊢[ϕ] B }} ->
     {{ Γ ⊢[ϕ] A ⊆ B }} )
| wf_typ_subtyp_trans :
  `( {{ Γ ⊢[ϕ] A ⊆ B }} ->
     {{ Γ ⊢[ϕ] B ⊆ D }} ->
     {{ Γ ⊢[ϕ] A ⊆ D }} )
| wf_typ_subtyp_sort_ax_sub :
  `( Ax_sub P s1 s2 ->
     {{ ⊢ Γ }} ->
     {{ Γ ⊢[ϕ] Sort@s1 ⊆ Sort@s2 }} )   
| wf_typ_subtyp_pi :
  `( forall {r : Ru_pi P s1 s2 s3},
        {{ Γ ⊢[ϕ] A : Sort@s1 }} ->
        {{ Γ ⊢[ϕ] A' : Sort@s1 }} ->
        {{ Γ ⊢[ϕ] A ≈ A' : Sort@s1 }} ->
        {{ Γ, A⊠π ⊢[ϕ] B : Sort@s2 }} ->
        {{ Γ, A'⊠π ⊢[ϕ] B' : Sort@s2 }} ->
        {{ Γ, A'⊠π ⊢[ϕ] B ⊆ B' }} ->
        {{ Γ ⊢[ϕ] Π r π A B ⊆ Π r π A' B' }} )
where "Γ ⊢[ ϕ ] A ⊆ A'" := (wf_typ_subtyp Γ ϕ A A') (in custom judg) : type_scope

(** Well-formedness for substitutions *)                                                              
with wf_sub {P : PtsSig} : ctx P -> ctx P -> sub P -> Prop :=
| wf_sub_id :
  `( {{ ⊢ Γ }} ->
     {{ Γ ⊢s Id : Γ }} )
| wf_sub_weaken :
  `( {{ ⊢ Γ, A⊠sr_zero }} ->
     {{ Γ, A⊠sr_zero ⊢s Wk : Γ }} )
| wf_sub_compose :
  `( {{ Γ1 ⊢s σ2 : Γ2 }} ->
     {{ Γ2 ⊢s σ1 : Γ3 }} ->
     {{ Γ1 ⊢s σ1∘σ2 : Γ3 }} )
| wf_sub_extend :
  `( (Γ1 ⋈ ρ • Γ2 ≡ Γ) ->
     {{ Γ1 ⊢s σ : Γ' }} ->
     {{ Γ' ⊢[Erased] A }} ->
     {{ Γ2 ⊢[ϕ] M : A[σ] }} ->
     {{ Γ ⊢s σ,,M : Γ', A⊠ρ }} )
| wf_sub_conv :
  `( {{ Γ ⊢s σ : Γ' }} ->
     (** As in [wf_exp_conv], we need this extra argument for soundness *)
     {{ ⊢ Γ'' }} ->
     {{ ⊢ Γ' ⊆ Γ'' }} ->
     {{ Γ ⊢s σ : Γ'' }} )
where "Γ ⊢s σ : Γ'" := (wf_sub Γ Γ' σ) (in custom judg) : type_scope

(** Equality of substitutions *)
with wf_sub_eq {P : PtsSig} : ctx P -> ctx P -> sub P -> sub P -> Prop :=
| wf_sub_eq_id :
  `( {{ ⊢ Γ }} ->
     {{ Γ ⊢s Id ≈ Id : Γ }} )
| wf_sub_eq_weaken :
  `( {{ ⊢ Γ, A⊠sr_zero }} ->
     {{ Γ, A⊠sr_zero ⊢s Wk ≈ Wk : Γ }} )
| wf_sub_eq_compose_cong :
  `( {{ Γ ⊢s τ ≈ τ' : Γ' }} ->
     {{ Γ' ⊢s σ ≈ σ' : Γ'' }} ->
     {{ Γ ⊢s σ∘τ ≈ σ'∘τ' : Γ'' }} )
| wf_sub_eq_extend_cong :
  `( (Γ1 ⋈ ρ • Γ2 ≡ Γ) ->
     {{ Γ1 ⊢s σ ≈ σ' : Γ' }} ->
     {{ Γ' ⊢[Erased] A }} ->
     {{ Γ2 ⊢[ϕ] M ≈ M' : A[σ] }} ->
     {{ Γ ⊢s σ,,M ≈ σ',,M' : Γ', A⊠ρ }} )
| wf_sub_eq_id_compose_right :
  `( {{ Γ ⊢s σ : Γ' }} ->
     {{ Γ ⊢s Id∘σ ≈ σ : Γ' }} )
| wf_sub_eq_id_compose_left :
  `( {{ Γ ⊢s σ : Γ' }} ->
     {{ Γ ⊢s σ∘Id ≈ σ : Γ' }} )
| wf_sub_eq_compose_assoc :
  `( {{ Γ' ⊢s σ : Γ }} ->
     {{ Γ'' ⊢s σ' : Γ' }} ->
     {{ Γ''' ⊢s σ'' : Γ'' }} ->
     {{ Γ''' ⊢s (σ∘σ')∘σ'' ≈ σ∘(σ'∘σ'') : Γ }} )
| wf_sub_eq_extend_compose :
  `( {{ Γ'1 ⊢s σ : Γ'' }} ->
     {{ Γ'' ⊢[Erased] A }} ->
     {{ Γ'2 ⊢[ϕ] M : A[σ] }} ->
     {{ Γ ⊢s τ : Γ' }} ->
     (Γ'1 ⋈ ρ • Γ'2 ≡ Γ') ->
     {{ Γ ⊢s (σ,,M)∘τ ≈ (σ∘τ),,M[τ] : Γ'', A⊠ρ }} )
| wf_sub_eq_p_extend :
  `( {{ Γ' ⊢s σ : Γ }} ->
     {{ Γ ⊢[Erased] A }} ->
     {{ Γ' ⊢[Erased] M : A[σ] }} ->
     {{ Γ' ⊢s Wk∘(σ,,M) ≈ σ : Γ }} )
| wf_sub_eq_extend :
  `( {{ Γ' ⊢s σ : Γ, A⊠ρ }} ->
     {{ Γ' ⊢s σ ≈ (Wk∘σ),,#0[σ] : Γ, A⊠ρ }} )
| wf_sub_eq_sym :
  `( {{ Γ ⊢s σ ≈ σ' : Γ' }} ->
     {{ Γ ⊢s σ' ≈ σ : Γ' }} )
| wf_sub_eq_trans :
  `( {{ Γ ⊢s σ ≈ σ' : Γ' }} ->
     {{ Γ ⊢s σ' ≈ σ'' : Γ' }} ->
     {{ Γ ⊢s σ ≈ σ'' : Γ' }} )
| wf_sub_eq_conv :
  `( {{ Γ ⊢s σ ≈ σ' : Γ' }} ->
     {{ ⊢ Γ'' }} ->
     {{ ⊢ Γ' ⊆ Γ'' }} ->
     {{ Γ ⊢s σ ≈ σ' : Γ'' }} )
where "Γ ⊢s σ ≈ σ' : Γ'" := (wf_sub_eq Γ Γ' σ σ') (in custom judg) : type_scope.

#[export]
Hint Constructors wf_ctx wf_ctx_subtyp wf_exp wf_exp_eq wf_typ wf_typ_eq wf_typ_subtyp wf_sub wf_sub_eq : mcpts.

Scheme wf_ctx_mut_ind := Induction for wf_ctx Sort Prop
with wf_ctx_subtyp_mut_ind := Induction for wf_ctx_subtyp Sort Prop
with wf_exp_mut_ind := Induction for wf_exp Sort Prop
with wf_exp_eq_mut_ind := Induction for wf_exp_eq Sort Prop
with wf_typ_mut_ind := Induction for wf_typ Sort Prop
with wf_typ_eq_mut_ind := Induction for wf_typ_eq Sort Prop
with wf_typ_subtyp_mut_ind := Induction for wf_typ_subtyp Sort Prop     
with wf_sub_mut_ind := Induction for wf_sub Sort Prop
with wf_sub_eq_mut_ind := Induction for wf_sub_eq Sort Prop.
Combined Scheme syntactic_wf_mut_ind from
  wf_ctx_mut_ind,
  wf_ctx_subtyp_mut_ind,
  wf_exp_mut_ind,
  wf_exp_eq_mut_ind,
  wf_typ_mut_ind,
  wf_typ_eq_mut_ind,
  wf_typ_subtyp_mut_ind,
  wf_sub_mut_ind,
  wf_sub_eq_mut_ind.  

Scheme wf_exp_no_ctx_mut_ind := Induction for wf_exp Sort Prop
with wf_exp_eq_no_ctx_mut_ind := Induction for wf_exp_eq Sort Prop
with wf_typ_no_ctx_mut_ind := Induction for wf_typ Sort Prop
with wf_typ_eq_no_ctx_mut_ind := Induction for wf_typ_eq Sort Prop
with wf_typ_subtyp_no_ctx_mut_ind := Induction for wf_typ_subtyp Sort Prop     
with wf_sub_no_ctx_mut_ind := Induction for wf_sub Sort Prop
with wf_sub_eq_no_ctx_mut_ind := Induction for wf_sub_eq Sort Prop.
Combined Scheme syntactic_wf_no_ctx_mut_ind from
  wf_exp_no_ctx_mut_ind,
  wf_exp_eq_no_ctx_mut_ind,
  wf_typ_no_ctx_mut_ind,
  wf_typ_eq_no_ctx_mut_ind,
  wf_typ_subtyp_no_ctx_mut_ind,
  wf_sub_no_ctx_mut_ind,
  wf_sub_eq_no_ctx_mut_ind.  

Scheme wf_ctx_mut_ind' := Induction for wf_ctx Sort Prop
with wf_exp_mut_ind' := Induction for wf_exp Sort Prop
with wf_typ_mut_ind' := Induction for wf_typ Sort Prop
with wf_sub_mut_ind' := Induction for wf_sub Sort Prop.
Combined Scheme syntactic_wf_mut_ind' from
  wf_ctx_mut_ind',
  wf_exp_mut_ind',
  wf_typ_mut_ind',
  wf_sub_mut_ind'.


(** Equality for local contexts *)
Inductive wf_ctx_eq {P : PtsSig} : ctx P -> ctx P -> Prop :=
| wf_ctx_eq_empty :
  {{ ⊢ ⋅ ≈ ⋅ }}
| wf_ctx_eq_extend :
  `( {{ ⊢ Γ ≈ Γ' }} ->
     {{ Γ ⊢[Erased] A }} ->
     {{ Γ ⊢[Erased] A' }} ->
     {{ Γ' ⊢[Erased] A }} ->
     {{ Γ' ⊢[Erased] A' }} ->
     {{ Γ ⊢[Erased] A ≈ A' }} ->
     {{ Γ' ⊢[Erased] A ≈ A' }} ->
     {{ ⊢ Γ, A⊠ρ ≈ Γ', A'⊠ρ }} )
where "⊢ Γ ≈ Γ'" := (wf_ctx_eq Γ Γ') (in custom judg) : type_scope.

#[export]
Hint Constructors wf_ctx_eq : mcpts.
