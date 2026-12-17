From Stdlib Require Import Equivalence Morphisms Morphisms_Prop Morphisms_Relations Relation_Definitions RelationClasses.

From McPTS Require Import PtsSignature LibTactics Base.
From McPTS.Core.Syntactic Require Import Corollaries.
From McPTS.Core.Soundness.LogicalRelation Require Import Definitions.
From McPTS.Core.Soundness.LogicalRelation.Core Require Import Tactics NatLemmas.
From McPTS.Core.Syntactic.Weakening Require Export Lemmas.
Import Domain_Notations.

(** * Escape Lemmas *)
(** Escape lemmas allow recovering syntactic judgments from gluing relations *)

(** ** For gluing of types with glu_sort_elem *)
Lemma glu_sort_elem_sort_lvl {P} (pred_P : PredicativeSig P) : forall s typ_rel exp_rel a,
    {{ DG a ∈ glu_sort_elem pred_P s ↘ typ_rel ↘ exp_rel }} ->
    forall Γ A,
      {{ Γ ⊢ A ® typ_rel }} ->
      {{ Γ ⊢ A : Sort@s }}.
Proof.
  simpl.
  induction 1 using glu_sort_elem_ind;
    intros; simpl_glu_rel; mauto 3.  
Qed.

Corollary glu_sort_elem_typ_escape {P} (pred_P : PredicativeSig P) : forall s typ_rel exp_rel a,
    {{ DG a ∈ glu_sort_elem pred_P s ↘ typ_rel ↘ exp_rel }} ->
    forall Γ A,
      {{ Γ ⊢ A ® typ_rel }} ->
      {{ Γ ⊢ A }}.
Proof.
  simpl.
  intros.
  assert {{ Γ ⊢ A : Sort@s }} by (eapply glu_sort_elem_sort_lvl; mauto 2).
  mauto 2.
Qed.

(** ** For gluing of types with glu_typ_elem *)
Lemma glu_typ_elem_sort_lvl {P} (pred_P : PredicativeSig P) : forall s typ_rel exp_rel a,
    {{ DG a ∈ glu_typ_elem pred_P (so_Some s) ↘ typ_rel ↘ exp_rel }} ->
    forall Γ A,
      {{ Γ ⊢ A ® typ_rel }} ->
      {{ Γ ⊢ A : Sort@s }}.
Proof.
  simpl.
  intros.
  inversion H; subst.
  eapply glu_sort_elem_sort_lvl; mauto 2.
Qed.

Lemma glu_typ_elem_typ_escape {P} (pred_P : PredicativeSig P) : forall so typ_rel exp_rel a,
    {{ DG a ∈ glu_typ_elem pred_P so ↘ typ_rel ↘ exp_rel }} ->
    forall Γ A,
      {{ Γ ⊢ A ® typ_rel }} ->
      {{ Γ ⊢ A }}.
Proof.
  intros * Hglu **;
  inversion Hglu; subst; simpl_glu_rel;
    gen_presups; mauto 3 using glu_sort_elem_sort_lvl.
Qed.


(** ** For gluing of expressions with glu_sort_elem *)
Lemma glu_sort_elem_trm_escape {P} (pred_P : PredicativeSig P) : forall s typ_rel exp_rel a,
    {{ DG a ∈ glu_sort_elem pred_P s ↘ typ_rel ↘ exp_rel }} ->
    forall Γ M A m,
      {{ Γ ⊢ M : A ® m ∈ exp_rel }} ->
      {{ Γ ⊢ M : A }}.
Proof.
  simpl.
  induction 1 using glu_sort_elem_ind; intros;
    simpl_glu_rel; mauto 3.
  enough {{ Γ ⊢ M : ℕ }}; mauto 3.
Qed.

(** We prove that expression gluing implies type gluing to get further escape lemmas *)
Lemma glu_sort_elem_trm_typ {P} (pred_P : PredicativeSig P) : forall s typ_rel exp_rel a,
    {{ DG a ∈ glu_sort_elem pred_P s ↘ typ_rel ↘ exp_rel }} ->
    forall Γ M A m,
      {{ Γ ⊢ M : A ® m ∈ exp_rel }} ->
      {{ Γ ⊢ A ® typ_rel }}.
Proof.
  simpl.
  induction 1 using glu_sort_elem_ind; intros;
    simpl_glu_rel;
    mauto 3.

  econstructor; eauto.
  match_by_head (@per_sort_elem P) ltac:(fun H => directed invert_per_sort_elem H).
  intros ? ? N n ? ? equiv_n.
  clear_pi_sort_eq_and_pred_rel.
  handle_per_sort_elem_irrel.
  assert (in_rel0 n n) by intuition.
  destruct_rel_mod_eval.
  enough (exists mn : domain P, {{ $| m & n |↘ mn }} /\  {{ Γ' ⊢ M[σ] N : OT[σ,,N] ® mn ∈ OEL n equiv_n }}) as [? []]; eauto 3.
Qed.

Corollary glu_sort_elem_trm_sort_lvl {P} (pred_P : PredicativeSig P) : forall s typ_rel exp_rel a,
    {{ DG a ∈ glu_sort_elem pred_P s ↘ typ_rel ↘ exp_rel }} ->
    forall Γ M A m,
      {{ Γ ⊢ M : A ® m ∈ exp_rel }} ->
      {{ Γ ⊢ A : Sort@s }}.
Proof.
  intros. eapply glu_sort_elem_sort_lvl; [| eapply glu_sort_elem_trm_typ]; eassumption.
Qed.

Corollary glu_sort_elem_trm_escape_typ {P} (pred_P : PredicativeSig P) : forall s typ_rel exp_rel a,
    {{ DG a ∈ glu_sort_elem pred_P s ↘ typ_rel ↘ exp_rel }} ->
    forall Γ M A m,
      {{ Γ ⊢ M : A ® m ∈ exp_rel }} ->
      {{ Γ ⊢ A }}.
Proof.
  intros.
  enough {{ Γ ⊢ A : Sort@s }} by mauto 2.
  eapply glu_sort_elem_trm_sort_lvl; mauto 2.
Qed.

(** ** For gluing of expressions with glu_typ_elem *)
Lemma glu_typ_elem_trm_escape {P} (pred_P : PredicativeSig P) : forall so typ_rel exp_rel a,
    {{ DG a ∈ glu_typ_elem pred_P so ↘ typ_rel ↘ exp_rel }} ->
    forall Γ M A m,
      {{ Γ ⊢ M : A ® m ∈ exp_rel }} ->
      {{ Γ ⊢ M : A }}.
Proof.
  intros * Hglu **;
             inversion Hglu; subst;
    simpl_glu_rel; mauto 3 using glu_sort_elem_trm_escape.
  enough {{ Γ ⊢ M : Sort@s }} by mauto 3.
  eapply glu_sort_elem_sort_lvl; mauto 2.
Qed.

(** We prove that expression gluing implies type gluing to get further escape lemmas *)
Lemma glu_typ_elem_trm_typ {P} (pred_P : PredicativeSig P) : forall so typ_rel exp_rel a,
    {{ DG a ∈ glu_typ_elem pred_P so ↘ typ_rel ↘ exp_rel }} ->
    forall Γ M A m,
      {{ Γ ⊢ M : A ® m ∈ exp_rel }} ->
      {{ Γ ⊢ A ® typ_rel }}.
Proof.
  intros * Hglu **;
             inversion Hglu; subst;
    simpl_glu_rel;
    try eassumption.
  eapply glu_sort_elem_trm_typ; mauto 2.
Qed.

Corollary glu_typ_elem_trm_sort_lvl {P} (pred_P : PredicativeSig P) : forall s typ_rel exp_rel a,
    {{ DG a ∈ glu_typ_elem pred_P (so_Some s) ↘ typ_rel ↘ exp_rel }} ->
    forall Γ M A m,
      {{ Γ ⊢ M : A ® m ∈ exp_rel }} ->
      {{ Γ ⊢ A : Sort@s }}.
Proof.
  intros * Hglu **.
  inversion_clear Hglu.
  eapply glu_sort_elem_trm_sort_lvl; mauto 2.
Qed.

Corollary glu_typ_elem_trm_escape_typ {P} (pred_P : PredicativeSig P) : forall so typ_rel exp_rel a,
    {{ DG a ∈ glu_typ_elem pred_P so ↘ typ_rel ↘ exp_rel }} ->
    forall Γ M A m,
      {{ Γ ⊢ M : A ® m ∈ exp_rel }} ->
      {{ Γ ⊢ A }}.
Proof.
  intros * Hglu **.
  inversion Hglu; subst;
    simpl_glu_rel; try eassumption.
  eapply glu_sort_elem_trm_escape_typ; mauto 2.
Qed.

(** ** Escape lemmas for context and environment relations *)
Lemma glu_ctx_env_wf_ctx {P} (pred_P : PredicativeSig P) : forall anns Γ Sb,
    {{ EG Γ ∈ glu_ctx_env pred_P anns ↘ Sb }} ->
    {{ ⊢ Γ }}.
Proof.
  induction 1; intros; mauto 3.
Qed.

Lemma glu_ctx_env_sub_escape {P} (pred_P : PredicativeSig P) : forall anns Γ Sb,
    {{ EG Γ ∈ glu_ctx_env pred_P anns ↘ Sb }} ->
    forall Γ' σ ρ,
      {{ Γ' ⊢s σ ® ρ ∈ Sb }} ->
      {{ Γ' ⊢s σ : Γ }}.
Proof.
  induction 1; intros;
    simpl_glu_rel;
    destruct_by_head (@cons_glu_sub_pred P);
    eassumption.
Qed.

#[export]
Hint Resolve glu_ctx_env_wf_ctx glu_ctx_env_sub_escape : mcpts.


Ltac saturate_glu_trm_typ1 :=
  match goal with
  | H : glu_sort_elem _ _ _ ?exp_rel _ _,
      H1 : ?exp_rel _ _ _ _ |- _ =>
      pose proof (glu_sort_elem_trm_typ _ _ _ _ _ H _ _ _ _ H1);
      fail_if_dup
  | H : glu_typ_elem _ _ _ ?exp_rel _ _,
      H1 : ?exp_rel _ _ _ _ |- _ =>
      pose proof (glu_typ_elem_trm_typ _ _ _ _ _ H _ _ _ _ H1);
      fail_if_dup
  end.

Ltac saturate_glu_info1 :=
  match goal with
  | H : glu_sort_elem _ _ ?typ_rel _ _,
      H1 : ?typ_rel _ _ |- _ =>
      pose proof (glu_sort_elem_sort_lvl _ _ _ _ _ H _ _ H1);
      fail_if_dup
  | H : glu_sort_elem _ _ _ ?exp_rel _,
      H1 : ?exp_rel _ _ _ _ |- _ =>
      pose proof (glu_sort_elem_trm_escape _ _ _ _ _ H _ _ _ _ H1);
      fail_if_dup
  | H : glu_typ_elem _ (so_Some ?s) ?typ_rel _ _,
      H1 : ?typ_rel _ _ |- _ =>
      pose proof (glu_typ_elem_sort_lvl _ _ _ _ _ H _ _ H1);
      fail_if_dup
  | H : glu_typ_elem _ ?so ?typ_rel _ _,
      H1 : ?typ_rel _ _ |- _ =>
      pose proof (glu_typ_elem_typ_escape _ _ _ _ _ H _ _ H1);
      fail_if_dup
  | H : glu_typ_elem _ ?so _ ?exp_rel _ _,
      H1 : ?exp_rel _ _ _ _ |- _ =>
      pose proof (glu_typ_elem_trm_escape _ _ _ _ _ H _ _ _ _ H1);
      fail_if_dup
  | H : glu_ctx_env _ _ ?Sb _,
      H1 : ?Sb _ _ _ |- _ =>
      pose proof (glu_ctx_env_sub_escape _ _ _ _ H _ _ _ H1);
      pose proof (glu_ctx_env_wf_ctx _ _ _ _ H);
      fail_if_dup
  | H : glu_ctx_env _ _ ?Sb _ |- _ =>
      pose proof (glu_ctx_env_wf_ctx _ _ _ _ H);
      fail_if_dup
  end.

Ltac saturate_glu_info :=
  clear_dups;
  repeat saturate_glu_trm_typ1;
  repeat saturate_glu_info1.
