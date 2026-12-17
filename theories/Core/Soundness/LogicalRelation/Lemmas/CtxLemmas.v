From Stdlib Require Import Equivalence Morphisms Morphisms_Prop Morphisms_Relations Relation_Definitions RelationClasses.

From McPTS Require Import PtsSignature LibTactics Base.
From McPTS.Core.Completeness Require Import FundamentalTheorem.
From McPTS.Core.Semantic Require Import Realizability.
From McPTS.Core.Soundness Require Export Realizability.
From McPTS.Core.Soundness.LogicalRelation.Lemmas Require Import Uniqueness Subtyping.
Import Domain_Notations.

(** ** Stability for [glu_ctx_env] *)
Lemma glu_ctx_env_sub_resp_ctx_eq {P} (pred_P : PredicativeSig P) : forall {so Γ Sb},
    {{ EG Γ ∈ glu_ctx_env pred_P so ↘ Sb }} ->
    forall {Γ' Γ'' σ ρ},
      {{ Γ' ⊢s σ ® ρ ∈ Sb }} ->
      {{ ⊢ Γ' ≈ Γ'' }} ->
      {{ Γ'' ⊢s σ ® ρ ∈ Sb }}.
Proof.
  induction 1; intros * HSb Hctxeq;
    apply_predicate_equivalence;
    simpl in *;
    mauto 4; destruct_by_head (@cons_glu_sub_pred P);
    econstructor; mauto 5;
    rewrite <- Hctxeq; eassumption.
Qed.

Add Parametric Morphism {P} (pred_P : PredicativeSig P) anns Sb Γ (H : glu_ctx_env pred_P anns Sb Γ) : Sb
    with signature wf_ctx_eq ==> eq ==> eq ==> iff as glu_ctx_env_sub_morphism_iff1.
Proof.
  intros.
  split; intros; eapply glu_ctx_env_sub_resp_ctx_eq; mauto.
Qed.

Lemma glu_ctx_env_sub_resp_sub_eq {P} (pred_P : PredicativeSig P) : forall {anns Γ Sb},
    {{ EG Γ ∈ glu_ctx_env pred_P anns ↘ Sb }} ->
    forall {Γ' σ σ' ρ},
      {{ Γ' ⊢s σ ® ρ ∈ Sb }} ->
      {{ Γ' ⊢s σ ≈ σ' : Γ }} ->
      {{ Γ' ⊢s σ' ® ρ ∈ Sb }}.
Proof.
  induction 1; intros * HSb Hsubeq;
    apply_predicate_equivalence;
    simpl in *;
    gen_presup Hsubeq;
    try eassumption.

  destruct_by_head (@cons_glu_sub_pred P).
  econstructor; mauto 4.
  inversion H4; subst.
  - simpl_glu_rel.
    split.
    + transitivity {{{ A[Wk][σ] }}}; mauto 2.
      symmetry.
      mauto 3.
    + repeat eexists; mauto 3.
      assert {{ Γ, A ⊢ #0 ≈ #0 : A[Wk] }} by mauto 3.
      assert {{ Γ' ⊢ #0[σ] ≈ #0[σ'] : A[Wk][σ] }} by mauto 3.
      assert {{ Γ' ⊢ #0[σ] ≈ #0[σ'] : Sort@s }} as <- by mauto 3.
      eassumption.

  - assert {{ Γ, A ⊢s Wk : Γ }} by mauto 3.
    assert {{ Γ' ⊢s Wk∘σ ≈ Wk∘σ' : Γ }} by mauto 3.
    pose proof (IHglu_ctx_env _ _ _ _ H7 H10).
    
    pose proof (H1 _ _ _ H7) as [].
    pose proof (H1 _ _ _ H11) as [].
    simplify_evals.
    assert {{ Γ' ⊢ A[Wk∘σ] ≈ A[Wk∘σ'] : Sort@s }} by mauto 3.
    gen_presup H2.
    assert {{ Γ' ⊢ A[Wk∘σ] ≈ A[Wk][σ] : Sort@s }} by mauto 3.
    assert {{ Γ' ⊢ A[Wk∘σ'] ≈ A[Wk][σ'] : Sort@s }} as <- by mauto 3.
    assert {{ Γ' ⊢ A[Wk][σ] ≈ A[Wk∘σ'] : Sort@s }} as <- by (etransitivity; mauto 2).
    assert {{ Γ' ⊢ #0[σ] ≈ #0[σ'] : A[Wk][σ] }} as <- by mauto 4.
    eassumption.
Qed.    

Add Parametric Morphism {P} (pred_P : PredicativeSig P) anns Sb Γ (H : glu_ctx_env pred_P anns Sb Γ) Γ' : (Sb Γ')
    with signature wf_sub_eq Γ' Γ ==> eq ==> iff as glu_ctx_env_sub_morphism_iff2.
Proof.
  split; intros; eapply glu_ctx_env_sub_resp_sub_eq; mauto.
Qed.

(** ** Specialized stability lemmas for cons_glu_sub *)
Lemma cons_glu_sub_pred_resp_wf_sub_eq {P} (pred_P : PredicativeSig P) : forall {anns Γ A Sb Γ' σ σ' ρ},
    {{ EG Γ ∈ glu_ctx_env pred_P anns ↘ Sb }} ->
    {{ Γ ⊢ A }} ->
    {{ Γ' ⊢s σ ≈ σ' : Γ, A }} ->
    {{ Γ' ⊢s σ ® ρ ∈ cons_glu_sub_pred pred_P so_None Γ A Sb }} ->
    {{ Γ' ⊢s σ' ® ρ ∈ cons_glu_sub_pred pred_P so_None Γ A Sb }}.
Proof.
  simpl.
  intros * Hglu HA Heq Hσ.
  dependent destruction Hσ.
  gen_presup Heq.
  assert {{ Γ' ⊢s Wk∘σ : Γ }} by mauto 3.
  assert {{ Γ' ⊢s Wk∘σ' : Γ }} by mauto 3.
  assert {{ Γ' ⊢s Wk∘σ ≈ Wk∘σ' : Γ }} as HWkσσ' by mauto 3.
  econstructor; mauto 3.
  - assert {{ Γ, A ⊢s Wk : Γ }} by mauto 3.
    assert {{ Γ' ⊢ A[Wk][σ] ≈ A[Wk][σ'] }} as <- by mauto 5.
    assert {{ Γ' ⊢ #0[σ] ≈ #0[σ'] : A[Wk][σ] }} as <- by mauto 4.
    eassumption.
  - rewrite <- HWkσσ'.
    eassumption.
Qed.

Add Parametric Morphism {P} (pred_P : PredicativeSig P) anns Γ A Sb Γ' (Hglu : {{ EG Γ ∈ glu_ctx_env pred_P anns ↘ Sb }}) (HA : {{ Γ ⊢ A }}) : (cons_glu_sub_pred pred_P so_None Γ A Sb Γ')
    with signature wf_sub_eq Γ' {{{ Γ, A }}} ==> eq ==> iff as cons_glu_sub_pred_morphism_iff.
Proof.
  split; mauto using cons_glu_sub_pred_resp_wf_sub_eq.
Qed.

Lemma cons_glu_sub_pred_resp_wf_sub_eq_sorted {P} (pred_P : PredicativeSig P) : forall {s anns Γ A Sb Γ' σ σ' ρ},
    {{ EG Γ ∈ glu_ctx_env pred_P anns ↘ Sb }} ->
    {{ Γ ⊢ A : Sort@s }} ->
    {{ Γ' ⊢s σ ≈ σ' : Γ, A }} ->
    {{ Γ' ⊢s σ ® ρ ∈ cons_glu_sub_pred pred_P (so_Some s) Γ A Sb }} ->
    {{ Γ' ⊢s σ' ® ρ ∈ cons_glu_sub_pred pred_P (so_Some s) Γ A Sb }}.
Proof.
  simpl.
  intros * Hglu HA Heq Hσ.
  dependent destruction Hσ.
  gen_presup Heq.
  assert {{ Γ' ⊢s Wk∘σ : Γ }} by mauto 3.
  assert {{ Γ' ⊢s Wk∘σ' : Γ }} by mauto 3.
  assert {{ Γ' ⊢s Wk∘σ ≈ Wk∘σ' : Γ }} as HWkσσ' by mauto 3.
  econstructor; mauto 3.
  - inversion_clear H1.
    assert {{ Γ, A ⊢s Wk : Γ }} by mauto 3.
    assert {{ Γ' ⊢ A[Wk][σ] ≈ A[Wk][σ'] : Sort@s }} as <- by mauto 5.
    assert {{ Γ' ⊢ #0[σ] ≈ #0[σ'] : A[Wk][σ] }} as <- by mauto 4.
    eassumption.
  - rewrite <- HWkσσ'.
    eassumption.
Qed.


Add Parametric Morphism {P} (pred_P : PredicativeSig P) s anns Γ A Sb Γ' (Hglu : {{ EG Γ ∈ glu_ctx_env pred_P anns ↘ Sb }}) (HA : {{ Γ ⊢ A : Sort@s }}) : (cons_glu_sub_pred pred_P (so_Some s) Γ A Sb Γ')
    with signature wf_sub_eq Γ' {{{ Γ, A }}} ==> eq ==> iff as cons_glu_sub_pred_unsorted_morphism_iff.
Proof.
  split; mauto using cons_glu_sub_pred_resp_wf_sub_eq_sorted.
Qed.


(** ** Functionality of [glu_ctx_env] *)
Lemma glu_ctx_env_resp_ctx_subtyp {P} (pred_P : PredicativeSig P) : forall {anns anns' Γ Γ' Sb Sb'},
    {{ EG Γ ∈ glu_ctx_env pred_P anns ↘ Sb }} ->
    {{ EG Γ' ∈ glu_ctx_env pred_P anns' ↘ Sb' }} ->
    {{ ⊢ Γ ⊆ Γ' }} ->
    (Sb -∙> Sb').
Proof.
  intros * Hglu Hglu' HΓΓ'.
  gen anns' Sb' Γ'.
  dependent induction Hglu; intros;
    epose proof completeness_fundamental_ctx_sub _ pred_P _ _ HΓΓ' as Hsub;
    dependent destruction Hsub;
    apply_predicate_equivalence;
    handle_per_sort_elem_irrel;
    handle_per_typ_elem_irrel;
    dependent destruction Hglu';
    apply_predicate_equivalence;
    try firstorder.

  - invert_per_ctx_envs.
    handle_per_ctx_env_irrel.
    
    rename Γ'0 into Γ'.
    rename TSb0 into TSb'.
    rename tail_rel0 into tail_rel'.
    
    inversion HΓΓ' as [|? ? l ? l']; subst.

    assert (TSb -∙> TSb') by intuition.
    intros Γ'' σ ρ [].
    saturate_refl_for (@per_ctx_env P).
    assert {{ Dom ρ0 ↯ ≈ ρ0 ↯ ∈ tail_rel }} by (eapply glu_ctx_env_per_env; revgoals; eassumption).
    assert {{ Dom ρ0 ↯ ≈ ρ0 ↯ ∈ tail_rel' }} by (eapply glu_ctx_env_per_env; [| | eapply H11]; eassumption).
    assert {{ Γ'0 ⊢s Wk∘σ0 ® ρ0 ↯ ∈ TSb' }} by intuition.
    
    assert (glu_rel_typ_with_sub pred_P so0 Γ'0 A' {{{ Wk∘σ0 }}} d{{{ ρ0 ↯ }}}) as [] by mautosolve 3.
    assert {{ SubT a <: a0 ∈ per_subtyp pred_P }} by mauto 3.
    
    destruct_rel_typ.
    handle_functional_glu_sort_elem P.
    handle_functional_glu_typ_elem P.
    simplify_evals.
    rename a0 into a'.
    rename exp_rel0 into exp_rel'.
    rename typ_rel0 into typ_rel'.

    econstructor; mauto 4.
    assert {{ Γ, A ⊢ A[Wk] ⊆ A'[Wk] }} by mauto 4.
    eapply glu_typ_elem_per_subtyp_trm_if'; mauto 3.
    eapply glu_typ_elem_typ_rel_sub_compose_decompose; mauto 3.
Qed.


Corollary functional_glu_ctx_env {P} (pred_P : PredicativeSig P) : forall {anns Γ Sb Sb'},
    {{ EG Γ ∈ glu_ctx_env pred_P anns ↘ Sb }} ->
    {{ EG Γ ∈ glu_ctx_env pred_P anns ↘ Sb' }} ->
    (Sb <∙> Sb').
Proof.
  intros.
  assert {{ ⊢ Γ ≈ Γ }} by mauto using glu_ctx_env_wf_ctx.
  split; eapply glu_ctx_env_resp_ctx_subtyp; mauto 3. 
Qed.

Ltac apply_functional_glu_ctx_env1 :=
  let tactic_error o1 o2 := fail 2 "functional_glu_ctx_env biconditional between" o1 "and" o2 "cannot be solved" in
  match goal with
  | H1 : {{ EG ^?Γ ∈ glu_ctx_env ?pred_P ?anns ↘ ?Sb1 }},
      H2 : {{ EG ^?Γ ∈ glu_ctx_env ?pred_P ?anns ↘ ?Sb2 }} |- _ =>
      assert_fails (unify Sb1 Sb2);
      match goal with
      | H : Sb1 <∙> Sb2 |- _ => fail 1
      | _ => assert (Sb1 <∙> Sb2) by (eapply functional_glu_ctx_env; [apply H1 | apply H2]) || tactic_error Sb1 Sb2
      end
  end.

Ltac apply_functional_glu_ctx_env :=
  repeat apply_functional_glu_ctx_env1.

Ltac handle_functional_glu_ctx_env P :=
  functional_eval_rewrite_clear;
  fold (glu_typ_pred P) in *;
  fold (glu_exp_pred P) in *;
  apply_functional_glu_ctx_env;
  apply_predicate_equivalence;
  clear_dups.


(** ** Inversion principle for [glu_ctx_env] *)
Lemma glu_ctx_env_cons_clean_inversion {P} (pred_P : PredicativeSig P) : forall {anns so Γ TSb A Sb},
  {{ EG Γ ∈ glu_ctx_env pred_P anns ↘ TSb }} ->
  {{ EG Γ, A ∈ glu_ctx_env pred_P (so :: anns) ↘ Sb }} ->
  {{ Γ ⊢ A }} /\
    (forall Γ' σ ρ,
        {{ Γ' ⊢s σ ® ρ ∈ TSb }} ->
        glu_rel_typ_with_sub pred_P so Γ' A σ ρ) /\
    (Sb <∙> cons_glu_sub_pred pred_P so Γ A TSb).
Proof.
  simpl.
  intros.
  match_by_head (@glu_ctx_env P) progressive_invert.
  apply_functional_glu_ctx_env.
  repeat split; mauto 2.
  - intros.
    apply_predicate_equivalence.
    mauto 3.
  - intros.
    apply_predicate_equivalence.
    destruct_by_head (@cons_glu_sub_pred).
    apply_predicate_equivalence.
    econstructor; mauto 2.
  - intros.
    destruct_by_head (@cons_glu_sub_pred).
    apply_predicate_equivalence.
    econstructor; mauto 2.
Qed.

Ltac invert_glu_ctx_env H :=
  (unshelve eapply (glu_ctx_env_cons_clean_inversion _ _ _ _) in H; shelve_unifiable; [eassumption |];
   destruct H as [? [? []]])
  + dependent destruction H.


(** ** Stability of env relations under context equalities *)
Lemma glu_ctx_env_eqtyp_sub_if {P} (pred_P : PredicativeSig P) : forall anns Γ Γ' Sb Sb' Γ'' σ ρ,
    {{ ⊢ Γ ≈ Γ' }} ->
    {{ EG Γ ∈ glu_ctx_env pred_P anns ↘ Sb }} ->
    {{ EG Γ' ∈ glu_ctx_env pred_P anns ↘ Sb' }} ->
    {{ Γ'' ⊢s σ ® ρ ∈ Sb }} ->
    {{ Γ'' ⊢s σ ® ρ ∈ Sb' }}.
Proof.
  intros * HΓΓ' HgluΓ HgluΓ'.
  assert (Sb -∙> Sb') by (eapply glu_ctx_env_resp_ctx_subtyp; mauto 2).
  intros.
  eapply H.
  eassumption.
Qed.


(** ** Monotonicity for [glu_ctx_env] *)
Lemma glu_ctx_env_sub_monotone {P} (pred_P : PredicativeSig P) : forall anns Γ Sb,
    {{ EG Γ ∈ glu_ctx_env pred_P anns ↘ Sb }} ->
    forall Γ'' σ Γ' τ ρ,
      {{ Γ' ⊢s τ ® ρ ∈ Sb }} ->
      {{ Γ'' ⊢w σ : Γ' }} ->
      {{ Γ'' ⊢s τ ∘ σ ® ρ ∈ Sb }}.
Proof.
  induction 1; intros * HSb Hσ;
    apply_predicate_equivalence;
    simpl in *;
    mauto 3;
    destruct_by_head (@cons_glu_sub_pred P).

  econstructor; mauto 3.
  - assert {{ Γ'' ⊢ #0[σ0][σ] : A[Wk][σ0][σ] ® m ∈ exp_rel }} by (eapply glu_typ_elem_exp_monotone; mauto 3).
    assert {{ Γ, A ⊢ #0 : A[Wk] }} by mauto 3.
    assert {{ Γ, A ⊢s Wk : Γ }} by mauto 3.
    assert {{ Γ'' ⊢ #0[σ0∘σ] ≈ #0[σ0][σ] : A[Wk][σ0∘σ] }} as -> by mauto 4.
    assert {{ Γ'' ⊢s σ : Γ' }} by mauto 3.
    match_by_head (@glu_typ_elem) ltac:(fun H => inversion H; subst).
    + assert {{ Γ'' ⊢ A[Wk][σ0][σ] ≈ A[Wk][σ0∘σ] }} as <- by mauto 4.
      eassumption.
    + assert (typ_rel Γ'' {{{ A[Wk][σ0][σ] }}}) by (eapply glu_sort_elem_trm_typ; mauto 2).
      assert (typ_rel Γ'' {{{ A[Wk][σ0∘σ] }}}) by (eapply glu_typ_elem_typ_rel_sub_sub_compose; mauto 3).
      assert {{ Γ'' ⊢ A[Wk][σ0][σ] ≈ A[Wk][σ0∘σ] : Sort@s }} as <- by mauto 4.
      eassumption.

  - assert {{ Γ'' ⊢s σ : Γ' }} by mauto 3.
    assert {{ Γ, A ⊢s Wk : Γ }} by mauto 3.
    assert {{ Γ'' ⊢s (Wk ∘ σ0) ∘ σ ≈ Wk ∘ (σ0 ∘ σ) : Γ }} as <- by mauto 3.
    mauto 3.
Qed.

(** ** Improved constructors for [cons_glu_sub_pred] *)
Lemma cons_glu_sub_pred_helper_sorted {P} (pred_P : PredicativeSig P) : forall {anns Γ Sb Γ' σ ρ A a s typ_rel exp_rel M c},
    {{ EG Γ ∈ glu_ctx_env pred_P anns ↘ Sb }} ->
    {{ Γ' ⊢s σ ® ρ ∈ Sb }} ->
    {{ Γ ⊢ A : Sort@s }} ->
    {{ ⟦ A ⟧ ρ ↘ a }} ->
    {{ DG a ∈ glu_typ_elem pred_P (so_Some s) ↘ typ_rel ↘ exp_rel }} ->
    {{ Γ' ⊢ M : A[σ] ® c ∈ exp_rel }} ->
    {{ Γ' ⊢s σ,,M ® ρ ↦ c ∈ cons_glu_sub_pred pred_P (so_Some s) Γ A Sb }}.
Proof.
  intros.
  inversion H3; subst.
  assert {{ Γ' ⊢s σ : Γ }} by mauto 2.
  assert {{ Γ' ⊢ M : A[σ] }} by mauto 2 using glu_sort_elem_trm_escape.
  assert {{ Γ' ⊢s σ,,M : Γ, A }} by mauto 3.
  econstructor; mauto 4;
    autorewrite with mcpts; mauto 4.


  assert {{ Γ' ⊢ #0[σ,,M] ≈ M : A[σ] }}; mauto 3.
  assert {{ Γ' ⊢ A[Wk][σ,,M] ≈ A[σ] : Sort@s }} by mauto 4.
  enough (exp_rel Γ' {{{ A[σ] }}} {{{ #0[σ,,M] }}} c) by (eapply glu_sort_elem_trm_resp_typ_exp_eq; mauto ).
  enough (exp_rel Γ' {{{ A[σ] }}} M c) by (eapply glu_sort_elem_trm_resp_exp_eq; mauto 4).
  mauto.
Qed.

#[export]
Hint Resolve cons_glu_sub_pred_helper_sorted : mcpts.

Lemma cons_glu_sub_pred_helper_unsorted {P} (pred_P : PredicativeSig P) : forall {anns Γ Sb Γ' σ ρ A a typ_rel exp_rel M c},
    {{ EG Γ ∈ glu_ctx_env pred_P anns ↘ Sb }} ->
    {{ Γ' ⊢s σ ® ρ ∈ Sb }} ->
    {{ Γ ⊢ A }} ->
    {{ ⟦ A ⟧ ρ ↘ a }} ->
    {{ DG a ∈ glu_typ_elem pred_P so_None ↘ typ_rel ↘ exp_rel }} ->
    {{ Γ' ⊢ M : A[σ] ® c ∈ exp_rel }} ->
    {{ Γ' ⊢s σ,,M ® ρ ↦ c ∈ cons_glu_sub_pred pred_P so_None Γ A Sb }}.
Proof.
  intros.
  assert {{ Γ' ⊢s σ : Γ }} by mauto 2.
  assert {{ Γ' ⊢ M : A[σ] }} by mauto 2 using glu_typ_elem_trm_escape.
  assert {{ Γ' ⊢s σ,,M : Γ, A }} by mauto 3.
  econstructor; mauto 4;
    autorewrite with mcpts; mauto 4.

  assert {{ Γ' ⊢ #0[σ,,M] ≈ M : A[σ] }}; mauto 3.
  assert {{ Γ' ⊢ A[Wk][σ,,M] ≈ A[σ] }} by mauto 4.
  enough (exp_rel Γ' {{{ A[σ] }}} {{{ #0[σ,,M] }}} c) by (eapply glu_typ_elem_none_trm_resp_typ_eq; mauto ).
  enough (exp_rel Γ' {{{ A[σ] }}} M c) by (eapply glu_typ_elem_trm_resp_exp_eq; mauto 4).
  mauto.
Qed.

#[export]
Hint Resolve cons_glu_sub_pred_helper_unsorted : mcpts.

(** ** Identity is related to initial environment *)
Lemma initial_env_glu_rel_exp {P} (pred_P : PredicativeSig P) : forall {anns Γ ρ Sb},
    initial_env Γ ρ ->
    {{ EG Γ ∈ glu_ctx_env pred_P anns ↘ Sb }} ->
    {{ Γ ⊢s Id ® ρ ∈ Sb }}.
Proof.
  intros * Hinit HΓ.
  gen ρ.
  induction HΓ; intros * Hinit;
    dependent destruction Hinit;
    apply_predicate_equivalence;
    try solve [econstructor; mauto].
  - rename ρ0 into ρ.
    assert (glu_rel_typ_with_sub pred_P so Γ A {{{ Id }}} ρ) by mauto.
    inversion H1; subst.
    functional_eval_rewrite_clear.
    
    econstructor; mauto.
    + match goal with
      | H: typ_rel Γ {{{ A[Id] }}} |- _ =>
          bulky_rewrite_in H
      end.
      eapply realize_glu_typ_elem_bot; mauto.
      assert {{ ⊢ Γ }} by mauto 3.
      assert {{ Γ, A ⊢s Wk : Γ }} by mauto 4.
      inversion H4; subst.
      * assert {{ Γ, A ⊢ A[Wk] }} by mauto 4.
        assert {{ Γ, A ⊢ A[Wk] ≈ A[Wk][Id] }} as <- by mauto 3.
        assert {{ Γ, A ⊢ #0 ≈ #0[Id] : A[Wk] }} as <- by mauto.
        eapply var_glu_typ_elem_bot; mauto.
        assert {{ Γ ⊢ A[Id] ≈ A }} as <- by mauto 3.
        eassumption.
        
      * assert {{ Γ ⊢ A[Id] : Sort@s }} by (eapply glu_sort_elem_sort_lvl; mauto 2).
        assert {{ Γ ⊢ A : Sort@s }} by mauto 3.
        assert {{ Γ, A ⊢ A[Wk] : Sort@s }} by mauto 4.
        assert {{ Γ, A ⊢ A[Wk] ≈ A[Wk][Id] : Sort@s }} as <- by mauto 3.
        assert {{ Γ, A ⊢ #0 ≈ #0[Id] : A[Wk] }} as <- by mauto.
        eapply var_glu_elem_bot; mauto.
        assert {{ Γ ⊢ A[Id] ≈ A : Sort@s }} as <- by mauto 3.
        eassumption.
        
    + gen_presup H.
      assert {{ Γ, A ⊢s Wk : Γ }} by mauto 4.
      assert {{ Γ, A ⊢s Wk∘Id : Γ }} by mauto 4.
      assert {{ Γ, A ⊢s Id∘Wk ≈ Wk∘Id : Γ }} as <- by (transitivity (@a_weaken P); mauto 3).
      eapply glu_ctx_env_sub_monotone; mauto 4.
Qed.
