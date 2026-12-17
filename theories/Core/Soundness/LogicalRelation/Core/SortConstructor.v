From Stdlib Require Import Equivalence Morphisms Morphisms_Prop Morphisms_Relations Relation_Definitions RelationClasses.

From McPTS Require Import PtsSignature LibTactics Base.
From McPTS.Core.Syntactic Require Import Corollaries.
From McPTS.Core.Soundness.LogicalRelation Require Import Definitions.
From McPTS.Core.Soundness.LogicalRelation.Core Require Import Tactics.
From McPTS.Core.Syntactic.Weakening Require Export Lemmas.
Import Domain_Notations.

(** Optimized constructor for gluing of sorts *)
Lemma glu_sort_elem_core_sort' {P} (pred_P : PredicativeSig P) : forall s'' s' s typ_rel exp_rel,
    Ax_typ P s'' s' ->
    st_subtyp s' s ->
    (typ_rel <∙> sort_glu_typ_pred pred_P s'' s) ->
    (exp_rel <∙> sort_glu_exp_pred pred_P s'' s) ->
    {{ DG Sort@s'' ∈ glu_sort_elem pred_P s ↘ typ_rel ↘ exp_rel }}.
Proof.
  intros.
  unshelve basic_glu_sort_elem_econstructor; [| eassumption | | |]; mautosolve.
Qed.

#[export]
Hint Resolve glu_sort_elem_core_sort' : mcpts.

Ltac glu_sort_elem_econstructor :=
  eapply glu_sort_elem_core_sort' + basic_glu_sort_elem_econstructor.

Lemma glu_sort_elem_sort_simple_constructor {P} (pred_P : PredicativeSig P) : forall {s'' s' s},
    Ax_typ P s'' s' ->
    st_subtyp s' s ->
    glu_sort_elem pred_P s (sort_glu_typ_pred pred_P s'' s) (sort_glu_exp_pred pred_P s'' s) d{{{ Sort@s'' }}}.
Proof.
  intros.
  glu_sort_elem_econstructor; mauto; reflexivity.
Qed.

#[export]
Hint Resolve glu_sort_elem_sort_simple_constructor : mcpts.

(** *** Simple Morphism instance for [glu_sort_elem] *)
Add Parametric Morphism {P} (pred_P : PredicativeSig P) s : (glu_sort_elem pred_P s)
    with signature glu_typ_pred_equivalence P ==> glu_exp_pred_equivalence P ==> eq ==> iff as simple_glu_sort_elem_morphism_iff.
Proof with mautosolve.
  intros typ_rel typ_rel' ? exp_rel exp_rel'.
  split; intro Horig; [gen exp_rel' typ_rel' | gen exp_rel typ_rel];
    induction Horig using glu_sort_elem_ind.
  1,5:
    intros;
    eapply glu_sort_elem_core_sort'; mauto 3;
    etransitivity; try eassumption; symmetry; eassumption.
  
  all:
    unshelve glu_sort_elem_econstructor;
    try (etransitivity; [symmetry + idtac|]; eassumption); eauto;
    split; intros; subst; mauto.
Qed.
