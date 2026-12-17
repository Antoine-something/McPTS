From Stdlib Require Import Equivalence Morphisms Morphisms_Prop Morphisms_Relations Relation_Definitions RelationClasses.

From McPTS Require Import PtsSignature LibTactics Base.
From McPTS.Core.Syntactic Require Import Corollaries.
From McPTS.Core.Semantic Require Import Realizability.
From McPTS.Core.Soundness.LogicalRelation Require Import Definitions.
From McPTS.Core.Soundness.LogicalRelation.Core Require Import Tactics NatLemmas SyntacticEscape SyntacticStability.
From McPTS.Core.Syntactic.Weakening Require Export Lemmas.
Import Domain_Notations.

(** * Extrema lemmas *)
(** Consists mostly of rewrite rules for the extrema relations, and one simple lemma about them *)
Lemma glu_typ_top_of_sort_implies_glu_typ_top {P} (pred_P : PredicativeSig P) : forall {Γ : ctx P} {s a A},
    {{ Γ ⊢ A ® glu_typ_top_of_sort pred_P s a }} ->
    {{ Γ ⊢ A ® glu_typ_top pred_P a }}.
Proof.
  intros * [].
  econstructor; mauto 3.
Qed.

(** ** Rewrite rules for glu_elem_bot *)
(** Rewrite under syntactic equalities *)
Add Parametric Morphism {P} (pred_P : PredicativeSig P) so a : (glu_elem_bot pred_P so a)
    with signature wf_ctx_eq ==> eq ==> eq ==> eq ==> iff as glu_elem_bot_morphism_iff1.
Proof.
  intros Γ Γ' HΓΓ' *.
  split; intros []; econstructor; mauto 4; [rewrite <- HΓΓ' | | rewrite -> HΓΓ']; try eassumption.

  intros.
  assert {{ Γ'0 ⊢w σ : Γ }} by mauto 4.
  mauto 2.
Qed.

Add Parametric Morphism {P} (pred_P : PredicativeSig P) s a Γ : (glu_elem_bot pred_P (so_Some s) a Γ)
    with signature wf_exp_eq Γ {{{ Sort@s }}} ==> eq ==> eq ==> iff as glu_elem_bot_morphism_iff2_sorted.
Proof.
  intros A A' HAA' *.
  split; intros []; econstructor; mauto 3;
    [rewrite <- HAA' | | rewrite -> HAA' |];
    try eassumption;
    try split; intros;
    try assert {{ Γ' ⊢ A[σ] ≈ A'[σ] : Sort@s }} as HAσA'σ by mauto 4;
    try eapply wf_exp_eq_conv';
    mauto 4.
Qed.

Add Parametric Morphism {P} (pred_P : PredicativeSig P) a Γ : (glu_elem_bot pred_P so_None a Γ)
    with signature wf_typ_eq Γ ==> eq ==> eq ==> iff as glu_elem_bot_morphism_iff2_unsorted.
Proof.
  intros A A' HAA' *.
  split; intros []; econstructor; mauto 3;
    [rewrite <- HAA' | | rewrite -> HAA' |];
    try eassumption;
    try split; intros;
    try assert {{ Γ' ⊢ A[σ] ≈ A'[σ] }} as HAσA'σ by mauto 4;
    try eapply wf_exp_eq_conv';
    mauto 4.
Qed.

Add Parametric Morphism {P} (pred_P : PredicativeSig P) so a Γ A : (glu_elem_bot pred_P so a Γ A)
    with signature wf_exp_eq Γ A ==> eq ==> iff as glu_elem_bot_morphism_iff3.
Proof.
  intros M M' HMM' *.

  split; intros []; econstructor; mauto 3; try (gen_presup HMM'; eassumption);
    intros;
    assert {{ Γ ⊢ A }} by (eapply glu_typ_elem_typ_escape; mauto 2);
    saturate_weakening_escape;
    assert {{ Γ' ⊢ M[σ] ≈ M'[σ] : A[σ] }} as HMσM'σ by mauto 4;
    [rewrite <- HMσM'σ | rewrite -> HMσM'σ ];
    mauto 3.
Qed.

(** Rewrite under per_bot *)
Add Parametric Morphism {P} (pred_P : PredicativeSig P) s a Γ A M : (glu_elem_bot pred_P s a Γ A M)
    with signature per_bot ==> iff as glu_elem_bot_morphism_iff4.
Proof.
  intros m m' Hmm' *.
  split; intros []; econstructor; mauto 3;
    try (etransitivity; mauto 4);
    intros;
    specialize (Hmm' (length Γ')) as [? []];
    functional_read_rewrite_clear;
    mauto.
Qed.


(** ** Rewrite rules for glu_elem_top *)
(** Rewrite under syntactic equalities *)
Add Parametric Morphism {P} (pred_P : PredicativeSig P) so a : (glu_elem_top pred_P so a)
    with signature wf_ctx_eq ==> eq ==> eq ==> eq ==> iff as glu_elem_top_morphism_iff1.
Proof.
  intros Γ Γ' HΓΓ' *.
  split; intros []; econstructor; mauto 4; [rewrite <- HΓΓ' | | rewrite -> HΓΓ']; try eassumption.

  intros.
  eapply H3; mauto 2.
  eapply weakening_conv; mauto 3.  
Qed.

Add Parametric Morphism {P} (pred_P : PredicativeSig P) s a Γ : (glu_elem_top pred_P (so_Some s) a Γ)
    with signature wf_exp_eq Γ {{{ Sort@s }}} ==> eq ==> eq ==> iff as glu_elem_top_morphism_iff2_sorted.
Proof.
  intros A A' HAA' *.
  split; intros []; econstructor; mauto 3;
    [rewrite <- HAA' | | rewrite -> HAA' | ];
    try eassumption;
    intros;
    assert {{ Γ' ⊢ A[σ] ≈ A'[σ] : Sort@s }} as HAσA'σ by mauto 5;
    eapply wf_exp_eq_conv';
    mauto 4.
Qed.

Add Parametric Morphism {P} (pred_P : PredicativeSig P) a Γ : (glu_elem_top pred_P so_None a Γ)
    with signature wf_typ_eq Γ ==> eq ==> eq ==> iff as glu_elem_top_morphism_iff2_unsorted.
Proof.
  intros A A' HAA' *.
  split; intros []; econstructor; mauto 3;
    [rewrite <- HAA' | | rewrite -> HAA' | ];
    try eassumption;
    intros;
    assert {{ Γ' ⊢ A[σ] ≈ A'[σ] }} as HAσA'σ by mauto 5;
    eapply wf_exp_eq_conv';
    mauto 4.
Qed.

Add Parametric Morphism {P} (pred_P : PredicativeSig P) so a Γ A : (glu_elem_top pred_P so a Γ A)
    with signature wf_exp_eq Γ A ==> eq ==> iff as glu_elem_top_morphism_iff3.
Proof.
  intros M M' HMM' *.
  split; intros []; econstructor; mauto 3; try (gen_presup HMM'; eassumption);
    intros;
    assert {{ Γ ⊢ A }} by (eapply glu_typ_elem_typ_escape; mauto 2);
    saturate_weakening_escape;
    assert {{ Γ' ⊢ M[σ] ≈ M'[σ] : A[σ] }} as HMσM'σ by mauto 4;
    [rewrite <- HMσM'σ | rewrite -> HMσM'σ];
    mauto.
Qed.

(** Rewrite under PERs *)
Add Parametric Morphism {P} (pred_P : PredicativeSig P) s a Γ A M R (H : per_sort_elem pred_P s R a a) : (glu_elem_top pred_P (so_Some s) a Γ A M)
    with signature R ==> iff as glu_elem_top_morphism_iff4.
Proof.
  intros m m' Hmm' *.
  split; intros []; econstructor; mauto 3;
    pose proof (per_elem_then_per_top H Hmm') as Hmm'';
    try (etransitivity; mauto 4);
    intros;
    specialize (Hmm'' (length Γ')) as [? []];
    functional_read_rewrite_clear;
    mauto.
Qed.


(** ** Rewrite rules for glu_typ_top_of_sort under syntactic equalities *)
Add Parametric Morphism {P} (pred_P : PredicativeSig P) s a : (glu_typ_top_of_sort pred_P s a)
    with signature wf_ctx_eq ==> eq ==> iff as glu_typ_top_of_sort_morphism_iff1.
Proof.
  intros Γ Γ' HΓΓ' *.
  split; intros []; econstructor; mauto 4.

  intros.
  eapply H1; mauto 3.
  eapply weakening_conv; mauto 3.
Qed.

Add Parametric Morphism {P} (pred_P : PredicativeSig P) s a Γ : (glu_typ_top_of_sort pred_P s a Γ)
    with signature wf_exp_eq Γ {{{ Sort@s }}} ==> iff as glu_typ_top_of_sort_morphism_iff2.
Proof.
  intros A A' HAA' *.
  split; intros []; econstructor; mauto 3;
    try (gen_presup HAA'; eassumption);
    intros;
    assert {{ Γ' ⊢ A[σ] ≈ A'[σ] : Sort@s }} as HAσA'σ by mauto 4;
    [rewrite <- HAσA'σ | rewrite -> HAσA'σ];
    mauto.
Qed.

(** ** Rewrite rules for glu_typ_top under syntactic equalities *)
Add Parametric Morphism {P} (pred_P : PredicativeSig P) a : (glu_typ_top pred_P a)
    with signature wf_ctx_eq ==> eq ==> iff as glu_typ_top_morphism_iff1.
Proof.
  intros Γ Γ' HΓΓ' *.
  split; intros []; econstructor; mauto 4.

  intros.
  eapply H1; mauto 3.
  eapply weakening_conv; mauto 3.
Qed.

Add Parametric Morphism {P} (pred_P : PredicativeSig P) a Γ : (glu_typ_top pred_P a Γ)
    with signature wf_typ_eq Γ ==> iff as glu_typ_top_morphism_iff2.
Proof.
  intros A A' HAA' *.
  split; intros []; econstructor; mauto 3;
    try (gen_presup HAA'; eassumption);
    intros;
    assert {{ Γ' ⊢ A[σ] ≈ A'[σ] }} as HAσA'σ by mauto 4;
    [rewrite <- HAσA'σ | rewrite -> HAσA'σ];
    mauto.
Qed.
