From Stdlib Require Import Equivalence Morphisms Morphisms_Prop Morphisms_Relations Relation_Definitions RelationClasses.

From McPTS Require Import PtsSignature LibTactics Base.
From McPTS.Core.Syntactic Require Import Corollaries.
From McPTS.Core.Soundness.LogicalRelation Require Import Definitions.
From McPTS.Core.Soundness.LogicalRelation.Core Require Import Tactics NatLemmas SyntacticEscape.
From McPTS.Core.Syntactic.Weakening Require Export Lemmas.
Import Domain_Notations.

(** * Syntactic stability lemmas *)
(** Stability lemmas show that gluing relations are preserved under syntactic equalities 
 *  Each lemma is associated to a rewrite rule *)

(** ** Stability under type equalities for gluing of types *)
Lemma glu_sort_elem_typ_resp_exp_eq {P} (pred_P : PredicativeSig P) : forall s typ_rel exp_rel a,
    {{ DG a ∈ glu_sort_elem pred_P s ↘ typ_rel ↘ exp_rel }} ->
    forall Γ A A',
      {{ Γ ⊢ A ® typ_rel }} ->
      {{ Γ ⊢ A ≈ A' : Sort@s }} ->
      {{ Γ ⊢ A' ® typ_rel }}.
Proof.
  simpl.
  induction 1 using glu_sort_elem_ind; intros;
    simpl_glu_rel; mauto 4.
    
  split; [eassumption | ].
  intros.
  transitivity {{{ A[σ] }}}; mauto 4.
Qed.

Add Parametric Morphism {P} (pred_P : PredicativeSig P) s typ_rel exp_rel a (H : glu_sort_elem pred_P s typ_rel exp_rel a) Γ : (typ_rel Γ)
    with signature wf_exp_eq Γ {{{ Sort@s }}}  ==> iff as glu_sort_elem_typ_morphism_iff1.
Proof.
  split; intros; eapply glu_sort_elem_typ_resp_exp_eq; mauto 2.
Qed.

Lemma glu_typ_elem_none_typ_resp_typ_eq {P} (pred_P : PredicativeSig P) : forall typ_rel exp_rel a,
    {{ DG a ∈ glu_typ_elem pred_P so_None ↘ typ_rel ↘ exp_rel }} ->
    forall Γ A A',
      {{ Γ ⊢ A ® typ_rel }} ->
      {{ Γ ⊢ A ≈ A' }} ->
      {{ Γ ⊢ A' ® typ_rel }}.
Proof.
  simpl.
  inversion_clear 1.
  intros.
  simpl_glu_rel.
  transitivity A; mauto 3.
Qed.

Add Parametric Morphism {P} (pred_P : PredicativeSig P) typ_rel exp_rel a (H : glu_typ_elem pred_P so_None typ_rel exp_rel a) Γ : (typ_rel Γ)
    with signature wf_typ_eq Γ  ==> iff as glu_typ_elem_typ_morphism_iff1.
Proof.
  split; intros;
    eapply glu_typ_elem_none_typ_resp_typ_eq;
    mauto 2.
Qed.

Lemma glu_typ_elem_some_typ_resp_exp_eq {P} (pred_P : PredicativeSig P) : forall s typ_rel exp_rel a,
    {{ DG a ∈ glu_typ_elem pred_P (so_Some s) ↘ typ_rel ↘ exp_rel }} ->
    forall Γ A A',
      {{ Γ ⊢ A ® typ_rel }} ->
      {{ Γ ⊢ A ≈ A' : Sort@s }} ->
      {{ Γ ⊢ A' ® typ_rel }}.
Proof.
  simpl.
  intros.
  inversion_clear H.
  eapply glu_sort_elem_typ_resp_exp_eq; mauto 2.
Qed.

Add Parametric Morphism {P} (pred_P : PredicativeSig P) s typ_rel exp_rel a (H : glu_typ_elem pred_P (so_Some s) typ_rel exp_rel a) Γ : (typ_rel Γ)
    with signature wf_exp_eq Γ {{{ Sort@s }}}  ==> iff as glu_typ_elem_some_typ_morphism_iff1.
Proof.
  split; intros; eapply glu_typ_elem_some_typ_resp_exp_eq; mauto 2.
Qed.

(** ** Stability under type equalities for gluing of term *)
Lemma glu_sort_elem_trm_resp_typ_exp_eq {P} (pred_P : PredicativeSig P) : forall s typ_rel exp_rel a,
    {{ DG a ∈ glu_sort_elem pred_P s ↘ typ_rel ↘ exp_rel }} ->
    forall Γ M A m A',
      {{ Γ ⊢ M : A ® m ∈ exp_rel }} ->
      {{ Γ ⊢ A ≈ A' : Sort@s }} ->
      {{ Γ ⊢ M : A' ® m ∈ exp_rel }}.
Proof.
  simpl.
  induction 1 using glu_sort_elem_ind; intros;
    simpl_glu_rel; repeat split; intros; mauto 3.

  - firstorder.
  - econstructor; mauto 3.
  - transitivity {{{ A[σ] }}}; mauto 4.
  - assert {{ Γ' ⊢ M[σ] ≈ M' : A[σ] }} by mauto 2.
    eapply wf_exp_eq_conv_exp_eq'; mauto 3.
Qed.

Add Parametric Morphism {P} (pred_P : PredicativeSig P) s typ_rel exp_rel a (H : glu_sort_elem pred_P s typ_rel exp_rel a) Γ : (exp_rel Γ)
    with signature wf_exp_eq Γ {{{ Sort@s }}}  ==> eq ==> eq ==> iff as glu_sort_elem_trm_morphism_iff1.
Proof.
  split; intros;
    eapply glu_sort_elem_trm_resp_typ_exp_eq;
    mauto 2.
Qed.

Lemma glu_typ_elem_none_trm_resp_typ_eq {P} (pred_P : PredicativeSig P) : forall typ_rel exp_rel a,
    {{ DG a ∈ glu_typ_elem pred_P so_None ↘ typ_rel ↘ exp_rel }} ->
    forall Γ M A m A',
      {{ Γ ⊢ M : A ® m ∈ exp_rel }} ->
      {{ Γ ⊢ A ≈ A' }} ->
      {{ Γ ⊢ M : A' ® m ∈ exp_rel }}.
Proof.
  simpl.
  intros.
  inversion_clear H.
  apply_predicate_equivalence.
  unfold top_sort_glu_exp_pred in *.
  destruct_conjs.
  split; mauto.
Qed.

Add Parametric Morphism {P} (pred_P : PredicativeSig P) typ_rel exp_rel a (H : glu_typ_elem pred_P so_None typ_rel exp_rel a) Γ : (exp_rel Γ)
    with signature wf_typ_eq Γ  ==> eq ==> eq ==> iff as glu_typ_elem_none_trm_morphism_iff1.
Proof.
  split; intros;
    eapply glu_typ_elem_none_trm_resp_typ_eq;
    mauto 2.
Qed.

Lemma glu_typ_elem_some_trm_resp_typ_exp_eq {P} (pred_P : PredicativeSig P) : forall s typ_rel exp_rel a,
    {{ DG a ∈ glu_typ_elem pred_P (so_Some s) ↘ typ_rel ↘ exp_rel }} ->
    forall Γ M A m A',
      {{ Γ ⊢ M : A ® m ∈ exp_rel }} ->
      {{ Γ ⊢ A ≈ A' : Sort@s }} ->
      {{ Γ ⊢ M : A' ® m ∈ exp_rel }}.
Proof.
  simpl.
  intros.
  inversion_clear H.
  eapply glu_sort_elem_trm_resp_typ_exp_eq; mauto 2.
Qed.

Add Parametric Morphism {P} (pred_P : PredicativeSig P) s typ_rel exp_rel a (H : glu_typ_elem pred_P (so_Some s) typ_rel exp_rel a) Γ : (exp_rel Γ)
    with signature wf_exp_eq Γ {{{ Sort@s }}}  ==> eq ==> eq ==> iff as glu_typ_elem_some_trm_morphism_iff1.
Proof.
  split; intros;
    eapply glu_typ_elem_some_trm_resp_typ_exp_eq;
    mauto 2.
Qed.

(** ** Stability under term equalities for gluing of term *)
Lemma glu_sort_elem_trm_resp_exp_eq {P} (pred_P : PredicativeSig P) : forall s typ_rel exp_rel a,
    {{ DG a ∈ glu_sort_elem pred_P s ↘ typ_rel ↘ exp_rel }} ->
    forall Γ A M m M',
      {{ Γ ⊢ M : A ® m ∈ exp_rel }} ->
      {{ Γ ⊢ M ≈ M' : A }} ->
      {{ Γ ⊢ M' : A ® m ∈ exp_rel }}.
Proof.
  simpl.
  induction 1 using glu_sort_elem_ind; intros;
    simpl_glu_rel;
    repeat split; mauto 3.

  - repeat eexists; try split; eauto.
    eapply glu_sort_elem_typ_resp_exp_eq; mauto.

  - econstructor; eauto.
    destruct_conjs.
    match_by_head (@per_sort_elem P) ltac:(fun H => directed invert_per_sort_elem H).
    intros.
    clear_pi_sort_eq_and_pred_rel.
    handle_per_sort_elem_irrel.
    assert (in_rel0 n n) by intuition.
    destruct_rel_mod_eval.
    assert {{ Γ' ⊢ N : IT[σ]}} by eauto using glu_sort_elem_trm_escape.
    assert (exists mn : domain P, {{ $| m & n |↘ mn }} /\  {{ Γ' ⊢ M[σ] N : OT[σ,,N] ® mn ∈ OEL n equiv_n }}) as [? []] by intuition.
    eexists; split; eauto.
    enough {{ Γ' ⊢ M[σ] N ≈ M'[σ] N : OT[σ,,N] }} by eauto.
    assert {{ Γ ⊢ M ≈ M' : Π r IT OT }} as Hty by mauto.
    assert {{ Γ' ⊢ IT[σ] : Sort@s1 }} by mauto 3.
    assert {{ Γ', IT[σ] ⊢ OT[q σ] : Sort@s2 }} by mauto 4.
    eapply wf_exp_eq_sub_cong with (Γ := Γ') in Hty; mauto 3.
    autorewrite with mcpts in Hty.
    eapply wf_exp_eq_app_cong with (N := N) (N' := N) in Hty; mauto 2.
    assert ({{ Γ' ⊢ OT[q σ][Id,,N] ≈ OT[σ,,N] }}) by mauto 4.
    mauto.

  - intros.
    enough {{ Γ' ⊢ M[σ] ≈ M'[σ] : A[σ] }}; mauto 4.
Qed.

Add Parametric Morphism {P} (pred_P : PredicativeSig P) s typ_rel exp_rel a (H : glu_sort_elem pred_P s typ_rel exp_rel a) Γ T : (exp_rel Γ T)
    with signature wf_exp_eq Γ T ==> eq ==> iff as glu_sort_elem_trm_morphism_iff3.
Proof.
  split; intros;
    eapply glu_sort_elem_trm_resp_exp_eq;
    mauto 2.
Qed.

Lemma glu_typ_elem_trm_resp_exp_eq {P} (pred_P : PredicativeSig P) : forall so typ_rel exp_rel a,
    {{ DG a ∈ glu_typ_elem pred_P so ↘ typ_rel ↘ exp_rel }} ->
    forall Γ A M m M',
      {{ Γ ⊢ M : A ® m ∈ exp_rel }} ->
      {{ Γ ⊢ M ≈ M' : A }} ->
      {{ Γ ⊢ M' : A ® m ∈ exp_rel }}.
Proof.
  simpl.
  inversion_clear 1; intros; [| eapply glu_sort_elem_trm_resp_exp_eq; mauto 2];
    simpl_glu_rel;
    repeat split; mauto 3.
  repeat eexists; mauto 2.
  eapply glu_sort_elem_typ_resp_exp_eq; mauto 2.
Qed.

Add Parametric Morphism {P} (pred_P : PredicativeSig P) so typ_rel exp_rel a (H : glu_typ_elem pred_P so typ_rel exp_rel a) Γ T : (exp_rel Γ T)
    with signature wf_exp_eq Γ T ==> eq ==> iff as glu_typ_elem_trm_morphism_iff3.
Proof.
  split; intros;
    eapply glu_typ_elem_trm_resp_exp_eq;
    mauto 2.
Qed.

(** ** Stability under context equality for gluing of types *)
Lemma glu_sort_elem_typ_resp_ctx_eq {P} (pred_P : PredicativeSig P) : forall s typ_rel exp_rel a,
    {{ DG a ∈ glu_sort_elem pred_P s ↘ typ_rel ↘ exp_rel }} ->
    forall Γ A Γ',
      {{ Γ ⊢ A ® typ_rel }} ->
      {{ ⊢ Γ ≈ Γ' }} ->
      {{ Γ' ⊢ A ® typ_rel }}.
Proof.
  simpl.
  induction 1 using glu_sort_elem_ind; intros;
    assert {{ ⊢ Γ' ⊆ Γ }} by mauto 3;
    simpl_glu_rel; mauto 3;
    econstructor; mauto 4.
Qed.

Add Parametric Morphism {P} (pred_P : PredicativeSig P) s typ_rel exp_rel a (H : glu_sort_elem pred_P s typ_rel exp_rel a) : typ_rel
    with signature wf_ctx_eq ==> eq ==> iff as glu_sort_elem_typ_morphism_iff2.
Proof.
  intros. split; intros;
    eapply glu_sort_elem_typ_resp_ctx_eq;
    mauto 2.
Qed.

Lemma glu_typ_elem_typ_resp_ctx_eq {P} (pred_P : PredicativeSig P) : forall so typ_rel exp_rel a,
    {{ DG a ∈ glu_typ_elem pred_P so ↘ typ_rel ↘ exp_rel }} ->
    forall Γ A Γ',
      {{ Γ ⊢ A ® typ_rel }} ->
      {{ ⊢ Γ ≈ Γ' }} ->
      {{ Γ' ⊢ A ® typ_rel }}.
Proof.
  simpl.
  induction 1 using glu_typ_elem_ind; intros;
    assert {{ ⊢ Γ' ⊆ Γ }} by mauto 3;
    simpl_glu_rel; mauto 2;
    eapply glu_sort_elem_typ_resp_ctx_eq; mauto 2.
Qed.

Add Parametric Morphism {P} (pred_P : PredicativeSig P) so typ_rel exp_rel a (H : glu_typ_elem pred_P so typ_rel exp_rel a) : typ_rel
    with signature wf_ctx_eq ==> eq ==> iff as glu_typ_elem_typ_morphism_iff2.
Proof.
  intros. split; intros;
    eapply glu_typ_elem_typ_resp_ctx_eq;
    mauto 2.
Qed.

(** ** Stability under context equality for gluing of expressions *)
Lemma glu_sort_elem_trm_resp_ctx_eq_pi_helper {P} (pred_P : PredicativeSig P) : forall {s1 s2 s3 s} (r : Ru_pi P s1 s2 s3) (sub_s3_s : st_subtyp s3 s) IR IP IEL elem_rel OEL Γ M A m Γ',
  {{ Γ ⊢ M : A ® m ∈ pi_glu_exp_pred r sub_s3_s IR IP IEL elem_rel OEL }} ->
  {{ ⊢ Γ ≈ Γ' }} ->
  {{ Γ' ⊢ M : A ® m ∈ pi_glu_exp_pred r sub_s3_s IR IP IEL elem_rel OEL }}.
Proof.
  intros.
  assert {{ ⊢ Γ' ⊆ Γ }} by mauto 3.  
  inversion_clear H.
  econstructor; mauto 4.
Qed.

Lemma glu_sort_elem_trm_resp_ctx_eq {P} (pred_P : PredicativeSig P) : forall s typ_rel exp_rel a,
    {{ DG a ∈ glu_sort_elem pred_P s ↘ typ_rel ↘ exp_rel }} ->
    forall Γ A M m Γ',
      {{ Γ ⊢ M : A ® m ∈ exp_rel }} ->
      {{ ⊢ Γ ≈ Γ' }} ->
      {{ Γ' ⊢ M : A ® m ∈ exp_rel }}.
Proof.
  simpl.
  induction 1 using glu_sort_elem_ind; intros;
    assert {{ ⊢ Γ' ⊆ Γ }} by mauto 3;
    simpl_glu_rel; mauto 2.
  - repeat split; mauto 3.
    do 2 eexists; split; mauto 4.
    eapply glu_sort_elem_typ_resp_ctx_eq; mauto 2.

  - eapply glu_sort_elem_trm_resp_ctx_eq_pi_helper; mauto.
  - econstructor; mauto 2 using glu_nat_resp_ctx_eq.
  - econstructor; mauto 4.
    repeat split; mauto 2; intros.
    mauto 4.
Qed.

Add Parametric Morphism {P} (pred_P : PredicativeSig P) s typ_rel exp_rel a (H : glu_sort_elem pred_P s typ_rel exp_rel a) : exp_rel
    with signature wf_ctx_eq ==> eq ==> eq ==> eq ==> iff as glu_sort_elem_trm_morphism_iff2.
Proof.
  intros. split; intros;
    eapply glu_sort_elem_trm_resp_ctx_eq;
    mauto 2.
Qed.

Lemma glu_typ_elem_trm_resp_ctx_eq {P} (pred_P : PredicativeSig P) : forall so typ_rel exp_rel a,
    {{ DG a ∈ glu_typ_elem pred_P so ↘ typ_rel ↘ exp_rel }} ->
    forall Γ A M m Γ',
      {{ Γ ⊢ M : A ® m ∈ exp_rel }} ->
      {{ ⊢ Γ ≈ Γ' }} ->
      {{ Γ' ⊢ M : A ® m ∈ exp_rel }}.
Proof.
  simpl.
  induction 1 using glu_typ_elem_ind; intros;
    assert {{ ⊢ Γ' ⊆ Γ }} by mauto 3;
    simpl_glu_rel; mauto 2.
  - repeat split; mauto 3.
    do 2 eexists; split; mauto 4.
    eapply glu_sort_elem_typ_resp_ctx_eq; mauto 2.
  - eapply glu_sort_elem_trm_resp_ctx_eq; mauto 2.
Qed.

Add Parametric Morphism {P} (pred_P : PredicativeSig P) so typ_rel exp_rel a (H : glu_typ_elem pred_P so typ_rel exp_rel a) : exp_rel
    with signature wf_ctx_eq ==> eq ==> eq ==> eq ==> iff as glu_typ_elem_trm_morphism_iff2.
Proof.
  intros. split; intros;
    eapply glu_typ_elem_trm_resp_ctx_eq;
    mauto 2.
Qed.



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

(** ** Corollaries to quickly compose/decompose substitutions in gluing relations *)
Lemma glu_typ_elem_typ_rel_sub_compose_decompose {P} (pred_P : PredicativeSig P) : forall {so a typ_rel exp_rel Γ A σ σ'},
    {{ DG a ∈ glu_typ_elem pred_P so ↘ typ_rel ↘ exp_rel }} ->
    {{ Γ ⊢ A[σ∘σ'] ® typ_rel }} ->
    {{ Γ ⊢ A[σ][σ'] ® typ_rel }}.
Proof.
  intros.
  inversion H; subst.
  - assert {{ Γ ⊢ A[σ∘σ'] }} by (eapply glu_typ_elem_typ_escape; mauto 3).
    assert {{ Γ ⊢ A[σ∘σ'] ≈ A[σ][σ'] }} as <- by mauto 3.
    eapply glu_typ_elem_none_typ_resp_typ_eq; mauto 2.
  - assert {{ Γ ⊢ A[σ∘σ'] : Sort@s }} by (eapply glu_sort_elem_sort_lvl; mauto 3).
    assert {{ Γ ⊢ A[σ∘σ'] ≈ A[σ][σ'] : Sort@s }} as <- by mauto 3.
    mauto 3.
Qed.

Lemma glu_typ_elem_typ_rel_sub_sub_compose {P} (pred_P : PredicativeSig P) : forall {so a typ_rel exp_rel Γ A σ σ'},
    {{ DG a ∈ glu_typ_elem pred_P so ↘ typ_rel ↘ exp_rel }} ->
    {{ Γ ⊢ A[σ][σ'] ® typ_rel }} ->    
    {{ Γ ⊢ A[σ∘σ'] ® typ_rel }}.
Proof.
  intros.
  inversion H; subst.
  - assert {{ Γ ⊢ A[σ][σ'] }} by (eapply glu_typ_elem_typ_escape; mauto 3).
    assert {{ Γ ⊢ A[σ∘σ'] ≈ A[σ][σ'] }} as -> by mauto 4.
    eapply glu_typ_elem_none_typ_resp_typ_eq; mauto 2.
  - assert {{ Γ ⊢ A[σ][σ'] : Sort@s }} by (eapply glu_sort_elem_sort_lvl; mauto 3).
    assert {{ Γ ⊢ A[σ∘σ'] ≈ A[σ][σ'] : Sort@s }} as -> by mauto 3.
    mauto 3.
Qed.

Lemma glu_typ_elem_exp_rel_trm_sub_sub_compose {P} (pred_P : PredicativeSig P) : forall {so a typ_rel exp_rel Γ A M σ σ' m},
    {{ DG a ∈ glu_typ_elem pred_P so ↘ typ_rel ↘ exp_rel }} ->
    {{ Γ ⊢ M[σ][σ'] : A ® m ∈ exp_rel }} ->
    {{ Γ ⊢ M[σ∘σ'] : A ® m ∈ exp_rel }}.
Proof.
  intros.
  assert {{ Γ ⊢ M[σ][σ'] : A }} by (eapply glu_typ_elem_trm_escape; mauto 2).
  assert {{ Γ ⊢ M[σ][σ'] ≈ M[σ∘σ'] : A }} by mauto 3.
  eapply glu_typ_elem_trm_resp_exp_eq; mauto 2.
Qed.

Lemma glu_typ_elem_exp_rel_trm_compose_decompose {P} (pred_P : PredicativeSig P) : forall {so a typ_rel exp_rel Γ A M σ σ' m},
    {{ DG a ∈ glu_typ_elem pred_P so ↘ typ_rel ↘ exp_rel }} ->
    {{ Γ ⊢ M[σ∘σ'] : A ® m ∈ exp_rel }} ->
    {{ Γ ⊢ M[σ][σ'] : A ® m ∈ exp_rel }}.
Proof.
  intros.
  assert {{ Γ ⊢ M[σ∘σ'] : A }} by (eapply glu_typ_elem_trm_escape; mauto 2).
  assert {{ Γ ⊢ M[σ][σ'] ≈ M[σ∘σ'] : A }} by mauto 3.
  eapply glu_typ_elem_trm_resp_exp_eq; mauto 2.
Qed.

Lemma glu_typ_elem_exp_rel_typ_sub_sub_compose {P} (pred_P : PredicativeSig P) : forall {so a typ_rel exp_rel Γ A M σ σ' m},
    {{ DG a ∈ glu_typ_elem pred_P so ↘ typ_rel ↘ exp_rel }} ->
    {{ Γ ⊢ M : A[σ][σ'] ® m ∈ exp_rel }} ->
    {{ Γ ⊢ M : A[σ∘σ'] ® m ∈ exp_rel }}.
Proof.
  intros * [] HM.
  - simpl_glu_rel.
    split; mauto 3.
    eauto.
  - assert {{ Γ ⊢ A[σ][σ'] : Sort@s }} by (eapply glu_sort_elem_trm_sort_lvl; mauto 2).
    assert {{ Γ ⊢ A[σ][σ'] ≈ A[σ∘σ'] : Sort@s }} by mauto 3.
    eapply glu_sort_elem_trm_resp_typ_exp_eq; mauto 2.
Qed.

Lemma glu_typ_elem_exp_rel_typ_compose_decompose {P} (pred_P : PredicativeSig P) : forall {so a typ_rel exp_rel Γ A M σ σ' m},
    {{ DG a ∈ glu_typ_elem pred_P so ↘ typ_rel ↘ exp_rel }} ->
    {{ Γ ⊢ M : A[σ∘σ'] ® m ∈ exp_rel }} ->
    {{ Γ ⊢ M : A[σ][σ'] ® m ∈ exp_rel }}.
Proof.
  intros * [] HM.
  - simpl_glu_rel.
    split; mauto 4.
  - assert {{ Γ ⊢ A[σ∘σ'] : Sort@s }} by (eapply glu_sort_elem_trm_sort_lvl; mauto 2).
    assert {{ Γ ⊢ A[σ][σ'] ≈ A[σ∘σ'] : Sort@s }} by mauto 3.
    eapply glu_sort_elem_trm_resp_typ_exp_eq; mauto 2.
Qed.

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

