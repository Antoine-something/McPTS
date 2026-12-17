From Stdlib Require Import Equivalence Morphisms Morphisms_Prop Morphisms_Relations Relation_Definitions RelationClasses.

From McPTS Require Import PtsSignature LibTactics Base.
From McPTS.Core.Syntactic Require Import Corollaries.
From McPTS.Core.Soundness.LogicalRelation Require Import Definitions.
From McPTS.Core.Soundness.LogicalRelation.Core Require Import Tactics.
From McPTS.Core.Syntactic.Weakening Require Export Lemmas.
Import Domain_Notations.

(** *** Simple Morphism instances for [neut_glu_*_pred]s *)
Add Parametric Morphism {P : PtsSig} (s : P) : (neut_glu_typ_pred s)
    with signature per_bot ==> eq ==> eq ==> iff as neut_glu_typ_pred_morphism_iff.
Proof with mautosolve.
  split; intros []; econstructor; intuition;
    match_by_head (@per_bot P) ltac:(fun H => specialize (H (length Γ')) as [? []]);
    functional_read_rewrite_clear; intuition.
Qed.

Add Parametric Morphism {P : PtsSig} (s : P) : (neut_glu_typ_pred s)
    with signature per_bot ==> glu_typ_pred_equivalence P as neut_glu_typ_pred_morphism_glu_typ_pred_equivalence.
Proof with mautosolve.
  split; apply neut_glu_typ_pred_morphism_iff; mauto.
Qed.

Add Parametric Morphism {P : PtsSig} (s : P) : (neut_glu_exp_pred s)
    with signature per_bot ==> eq ==> eq ==> eq ==> eq ==> iff as neut_glu_exp_pred_morphism_iff.
Proof with mautosolve.
  split; intros []; econstructor; intuition;
    match_by_head (@per_bot P) ltac:(fun H => specialize (H (length Γ')) as [? []]);
    functional_read_rewrite_clear; intuition;
    match_by_head (@per_bot P) ltac:(fun H => rewrite H in *); eassumption.
Qed.

Add Parametric Morphism {P : PtsSig} (s : P) : (neut_glu_exp_pred s)
    with signature per_bot ==> glu_exp_pred_equivalence P as neut_glu_exp_pred_morphism_glu_exp_pred_equivalence.
Proof with mautosolve.
  split; apply neut_glu_exp_pred_morphism_iff; mauto.
Qed.

(** *** Simple Morphism instances for [pi_glu_*_pred]s *)
Add Parametric Morphism {P : PtsSig} {s1 s2 s3 s} (r : Ru_pi P s1 s2 s3) (sub_s3_s : st_subtyp s3 s) IR : (pi_glu_typ_pred r sub_s3_s IR)
    with signature glu_typ_pred_equivalence P ==> glu_exp_pred_equivalence P ==> eq ==> eq ==> eq ==> iff as pi_glu_typ_pred_morphism_iff.
Proof with mautosolve.
  split; intros []; econstructor; intuition.
Qed.

Add Parametric Morphism {P : PtsSig} {s1 s2 s3 s} (r : Ru_pi P s1 s2 s3) (sub_s3_s : st_subtyp s3 s) IR : (pi_glu_typ_pred r sub_s3_s IR)
    with signature glu_typ_pred_equivalence P ==> glu_exp_pred_equivalence P ==> eq ==> glu_typ_pred_equivalence P as pi_glu_typ_pred_morphism_glu_typ_pred_equivalence.
Proof with mautosolve.
  split; intros []; econstructor; intuition.
Qed.

Add Parametric Morphism {P : PtsSig} {s1 s2 s3 s} (r : Ru_pi P s1 s2 s3) (sub_s3_s : st_subtyp s3 s) IR : (pi_glu_exp_pred r sub_s3_s IR)
    with signature glu_typ_pred_equivalence P ==> glu_exp_pred_equivalence P ==> relation_equivalence ==> eq ==> eq ==> eq ==> eq ==> eq ==> iff as pi_glu_exp_pred_morphism_iff.
Proof with mautosolve.
  split; intros []; econstructor; intuition.
Qed.

Add Parametric Morphism {P : PtsSig} {s1 s2 s3 s} (r : Ru_pi P s1 s2 s3) (sub_s3_s : st_subtyp s3 s) IR : (pi_glu_exp_pred r sub_s3_s IR)
    with signature glu_typ_pred_equivalence P ==> glu_exp_pred_equivalence P ==> relation_equivalence ==> eq ==> glu_exp_pred_equivalence P as pi_glu_exp_pred_morphism_glu_exp_pred_equivalence.
Proof with mautosolve.
  split; intros []; econstructor; intuition.
Qed.

(** *** Simple Morphism instance for [glu_ctx_env] *)
Add Parametric Morphism {P} (pred_P : PredicativeSig P) (anns : list (SortOption P)) : (glu_ctx_env pred_P anns)
    with signature glu_sub_pred_equivalence P ==> eq ==> iff as simple_glu_ctx_env_morphism_iff.
Proof.
  intros Sb Sb' HSbSb' a.
  split; intro Horig; [gen Sb' | gen Sb];
    induction Horig; econstructor;
    try (etransitivity; [symmetry + idtac|]; eassumption); eauto.
Qed.
