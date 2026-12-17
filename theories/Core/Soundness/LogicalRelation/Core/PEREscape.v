From Stdlib Require Import Equivalence Morphisms Morphisms_Prop Morphisms_Relations Relation_Definitions RelationClasses.

From McPTS Require Import PtsSignature LibTactics Base.
From McPTS.Core Require Import Completeness.
From McPTS.Core.Syntactic Require Import Corollaries.
From McPTS.Core.Soundness.LogicalRelation Require Import Definitions.
From McPTS.Core.Soundness.LogicalRelation.Core Require Import Tactics NatLemmas SyntacticEscape Functionality.
From McPTS.Core.Syntactic.Weakening Require Export Lemmas.
Import Domain_Notations.

(** * Escape lemmas to the PER model *)
(** These escape lemmas allow recovering PER relations from gluing relations *)

(** ** For gluing of types *)
Lemma glu_sort_elem_per_sort {P} (pred_P : PredicativeSig P) : forall s typ_rel exp_rel a,
    {{ DG a ∈ glu_sort_elem pred_P s ↘ typ_rel ↘ exp_rel }} ->
    {{ Dom a ≈ a ∈ per_sort pred_P s }}.
Proof.
  simpl.
  induction 1 using glu_sort_elem_ind; intros; eexists;    
    only 1: (eapply per_sort_elem_core_sort'; mauto 2; reflexivity);
    try solve [per_sort_elem_econstructor; mauto 3; try reflexivity; econstructor]; try eassumption.  
Qed.

#[export]
Hint Resolve glu_sort_elem_per_sort : mcpts.

Lemma glu_sort_elem_per_typ {P} (pred_P : PredicativeSig P) : forall s typ_rel exp_rel a,
    {{ DG a ∈ glu_sort_elem pred_P s ↘ typ_rel ↘ exp_rel }} ->
    {{ Dom a ≈ a ∈ per_typ pred_P }}.
Proof.
  intros.
  assert {{ Dom a ≈ a ∈ per_sort pred_P s }} as [R ?] by mauto 2.
  eexists; mauto 2.
Qed.

#[export]
Hint Resolve glu_sort_elem_per_typ : mcpts.

Lemma glu_typ_elem_some_per_sort {P} (pred_P : PredicativeSig P) : forall s typ_rel exp_rel a,
    {{ DG a ∈ glu_typ_elem pred_P (so_Some s) ↘ typ_rel ↘ exp_rel }} ->
    {{ Dom a ≈ a ∈ per_sort pred_P s }}.
Proof.
  inversion_clear 1; mauto 2.
Qed.

#[export]
Hint Resolve glu_typ_elem_some_per_sort : mcpts.

Lemma glu_typ_elem_per_typ {P} (pred_P : PredicativeSig P) : forall so typ_rel exp_rel a,
    {{ DG a ∈ glu_typ_elem pred_P so ↘ typ_rel ↘ exp_rel }} ->
    {{ Dom a ≈ a ∈ per_typ pred_P }}.
Proof.
  inversion_clear 1.
  - eexists; econstructor; reflexivity.
  - enough (per_sort pred_P s a a); mauto 3.
Qed.

#[export]
Hint Resolve glu_sort_elem_per_sort : mcpts.


(** ** For gluing of expressions *)
Lemma glu_sort_elem_per_elem {P} (pred_P : PredicativeSig P) : forall s typ_rel exp_rel a,
    {{ DG a ∈ glu_sort_elem pred_P s ↘ typ_rel ↘ exp_rel }} ->
    forall Γ M A m R,
      {{ Γ ⊢ M : A ® m ∈ exp_rel }} ->
      {{ DF a ≈ a ∈ per_sort_elem pred_P s ↘ R }} ->
      {{ Dom m ≈ m ∈ R }}.
Proof.
  simpl.
  induction 1 using glu_sort_elem_ind; intros.
  2-4: match_by_head (@per_sort_elem P) ltac:(fun H => directed invert_per_sort_elem H);
    simpl_glu_rel;
    try fold (per_sort pred_P s' m m);
    mauto 4.
  - assert (per_sort_elem pred_P s (per_sort pred_P s'') d{{{ Sort@s'' }}} d{{{ Sort@s'' }}}) by (eapply per_sort_elem_core_sort'; mauto; reflexivity).
    handle_per_sort_elem_irrel.
    simpl_glu_rel.
    mauto 4.

  - intros.
    clear_pi_sort_eq_and_pred_rel.
    handle_per_sort_elem_irrel.
    assert (in_rel0 n n') as equiv0_n_n' by intuition.
    destruct_rel_mod_app.
    destruct_rel_mod_eval.
    functional_eval_rewrite_clear.
    clear_pi_sort_eq_and_pred_rel.
    handle_per_sort_elem_irrel.
    econstructor; mauto 2.
    intuition.
Qed.

Lemma glu_sort_elem_per_typ_elem {P} (pred_P : PredicativeSig P) : forall s typ_rel exp_rel a,
    {{ DG a ∈ glu_sort_elem pred_P s ↘ typ_rel ↘ exp_rel }} ->
    forall Γ M A m R,
      {{ Γ ⊢ M : A ® m ∈ exp_rel }} ->
      {{ DF a ≈ a ∈ per_typ_elem pred_P ↘ R }} ->
      {{ Dom m ≈ m ∈ R }}.
Proof.
  simpl.
  intros * Hglu.
  assert {{ Dom a ≈ a ∈ per_sort pred_P s }} as [] by mauto.
  intros.
  eapply glu_sort_elem_per_elem; mauto.
Qed.

Lemma glu_typ_elem_some_per_elem {P} (pred_P : PredicativeSig P) : forall s typ_rel exp_rel a,
    {{ DG a ∈ glu_typ_elem pred_P (so_Some s) ↘ typ_rel ↘ exp_rel }} ->
    forall Γ M A m R,
      {{ Γ ⊢ M : A ® m ∈ exp_rel }} ->
      {{ DF a ≈ a ∈ per_sort_elem pred_P s ↘ R }} ->
      {{ Dom m ≈ m ∈ R }}.
Proof.
  intros * Hglu **.
  inversion_clear Hglu.
  eapply glu_sort_elem_per_elem; mauto 2.
Qed.

Lemma glu_typ_elem_per_elem {P} (pred_P : PredicativeSig P) : forall so typ_rel exp_rel a,
    {{ DG a ∈ glu_typ_elem pred_P so ↘ typ_rel ↘ exp_rel }} ->
    forall Γ M A m R,
      {{ Γ ⊢ M : A ® m ∈ exp_rel }} ->
      {{ DF a ≈ a ∈ per_typ_elem pred_P ↘ R }} ->
      {{ Dom m ≈ m ∈ R }}.
Proof.
  inversion_clear 1.
  - intros.
    assert (per_typ_elem pred_P (per_sort pred_P s) d{{{ Sort@s }}} d{{{ Sort@s }}}) by (econstructor; reflexivity).
    handle_per_typ_elem_irrel.
    simpl_glu_rel.
    eapply glu_sort_elem_per_sort; mauto 3.
  - intros.
    eapply glu_sort_elem_per_typ_elem; mauto 3.
Qed.

(** ** Escape results for contexts *)
Lemma glu_ctx_env_per_ctx_env {P} (pred_P : PredicativeSig P) : forall {anns Γ Sb},
    {{ EG Γ ∈ glu_ctx_env pred_P anns ↘ Sb }} ->
    exists env_rel, {{ EF Γ ≈ Γ ∈ per_ctx_env pred_P ↘ env_rel }}.
Proof.
  intros.
  enough {{ ⟪ pred_P ⟫ ⊨ Γ }} by eassumption.
  mauto 3 using completeness_fundamental_ctx.
Qed.

#[export]
Hint Resolve glu_ctx_env_per_ctx_env : mcpts.

Lemma glu_ctx_env_per_env {P} (pred_P : PredicativeSig P) : forall {anns Γ Sb env_rel Γ' σ ρ},
    {{ EG Γ ∈ glu_ctx_env pred_P anns ↘ Sb }} ->
    {{ EF Γ ≈ Γ ∈ per_ctx_env pred_P ↘ env_rel }} ->
    {{ Γ' ⊢s σ ® ρ ∈ Sb }} ->
    {{ Dom ρ ≈ ρ ∈ env_rel }}.
Proof.
  intros * Hglu Hper.
  gen ρ σ Γ' env_rel.
  induction Hglu; intros;
    invert_per_ctx_env Hper;
    apply_predicate_equivalence;
    handle_per_ctx_env_irrel;
    mauto 3.

  - inversion_clear_by_head (@cons_glu_sub_pred P).
    assert {{ Dom ρ ↯ ≈ ρ ↯ ∈ tail_rel }} by intuition.
    destruct_rel_typ.
    handle_per_typ_elem_irrel.
    assert (exists typ_rel' exp_rel', {{ DG a ∈ glu_typ_elem pred_P so ↘ typ_rel' ↘ exp_rel' }}) as [? []] by mauto 3.

    eexists; eauto.
    handle_functional_glu_typ_elem P.
    eapply glu_typ_elem_per_elem; mauto.
Qed.
