From McPTS Require Import PtsSignature LibTactics Base.
From McPTS.Core.Syntactic.System Require Import Definitions.
From Sumatra Require Import Modes Multiplicity Semiring Tactics.
From LContext Require Import Base Predicates Join Scaling JoinPredicates SemiringSingleton.

Import Syntax_Notations.
Import SigTNotations.

Lemma wf_implies_wf_in_erased {P : PtsSig} :
  (forall (Γ : ctx P) ϕ A M, {{ Γ ⊢[ϕ] M : A }} -> {{ Γ ⊢[Erased] M : A }}) /\
    (forall (Γ : ctx P) ϕ A M M', {{ Γ ⊢[ϕ] M ≈ M' : A }} -> {{ Γ ⊢[Erased] M ≈ M' : A }}) /\
    (forall (Γ : ctx P) ϕ A, {{ Γ ⊢[ϕ] A }} -> {{ Γ ⊢[Erased] A }}) /\
    (forall (Γ : ctx P) ϕ A A', {{ Γ ⊢[ϕ] A ≈ A' }} -> {{ Γ ⊢[Erased] A ≈ A' }}) /\
    (forall (Γ : ctx P) ϕ A A', {{ Γ ⊢[ϕ] A ⊆ A' }} -> {{ Γ ⊢[Erased] A ⊆ A' }}) /\
    (forall (Γ : ctx P) (Δ : ctx P) σ, {{ Γ ⊢s σ : Δ }} -> {{ Γ ⊢s σ : Δ }}) /\
    (forall (Γ : ctx P) (Δ : ctx P) σ σ', {{ Γ ⊢s σ ≈ σ' : Δ }} -> {{ Γ ⊢s σ ≈ σ' : Δ }}).
Proof.
  apply syntactic_wf_no_ctx_mut_ind; intros; mauto 4; try solve [econstructor; intuition].
Qed.

Corollary wf_exp_implies_wf_in_erased {P : PtsSig} : forall (Γ : ctx P) ϕ A M, {{ Γ ⊢[ϕ] M : A }} -> {{ Γ ⊢[Erased] M : A }}.
Proof. apply wf_implies_wf_in_erased. Qed.

Corollary wf_exp_eq_implies_wf_in_erased {P : PtsSig} : forall (Γ : ctx P) ϕ A M M', {{ Γ ⊢[ϕ] M ≈ M' : A }} -> {{ Γ ⊢[Erased] M ≈ M' : A }}.
Proof. apply wf_implies_wf_in_erased. Qed.

Corollary wf_typ_implies_wf_in_erased {P : PtsSig} : forall (Γ : ctx P) ϕ A, {{ Γ ⊢[ϕ] A }} -> {{ Γ ⊢[Erased] A }}.
Proof. apply wf_implies_wf_in_erased. Qed.

Corollary wf_typ_eq_implies_wf_in_erased {P : PtsSig} : forall (Γ : ctx P) ϕ A A', {{ Γ ⊢[ϕ] A ≈ A' }} -> {{ Γ ⊢[Erased] A ≈ A' }}.
Proof. apply wf_implies_wf_in_erased. Qed.

Corollary wf_typ_subtyp_implies_wf_in_erased {P : PtsSig} : forall (Γ : ctx P) ϕ A A', {{ Γ ⊢[ϕ] A ⊆ A' }} -> {{ Γ ⊢[Erased] A ⊆ A' }}.
Proof. apply wf_implies_wf_in_erased. Qed.

#[export]
 Hint Resolve wf_exp_implies_wf_in_erased wf_exp_eq_implies_wf_in_erased
 wf_typ_implies_wf_in_erased wf_typ_eq_implies_wf_in_erased
 wf_typ_subtyp_implies_wf_in_erased : mcpts.
