From Stdlib Require Import Equivalence Morphisms Morphisms_Prop Morphisms_Relations Relation_Definitions RelationClasses.

From McPTS Require Import PtsSignature LibTactics Base.
From McPTS.Core.Completeness Require Import FundamentalTheorem.
From McPTS.Core.Semantic Require Import Realizability.
From McPTS.Core.Soundness Require Export Realizability.
From McPTS.Core.Soundness.LogicalRelation.Lemmas Require Import Uniqueness.
Import Domain_Notations.

Corollary glu_sort_elem_cumu {P} (pred_P : PredicativeSig P) : forall {s1 s2 a typ_rel exp_rel},
    st_subtyp s1 s2 ->
    {{ DG a ∈ glu_sort_elem pred_P s1 ↘ typ_rel ↘ exp_rel }} ->
    exists typ_rel' exp_rel', {{ DG a ∈ glu_sort_elem pred_P s2 ↘ typ_rel' ↘ exp_rel' }}.
Proof.
  intros.
  assert {{ Dom a ≈ a ∈ per_sort pred_P s1 }} as [R] by mauto.
  assert {{ DF a ≈ a ∈ per_sort_elem pred_P s2 ↘ R }} by mauto.
  mauto.
Qed.

Lemma glu_sort_elem_pi_sub_irrel {P} (pred_P : PredicativeSig P) : forall {s1 s2 s3 s} {r : Ru_pi P s1 s2 s3} {sub_s3_s sub_s3_s' : st_subtyp s3 s} {in_rel elem_rel IP IEL OP OEL},
    (pi_glu_typ_pred r sub_s3_s in_rel IP IEL OP <∙> pi_glu_typ_pred r sub_s3_s' in_rel IP IEL OP) /\
      (pi_glu_exp_pred r sub_s3_s in_rel IP IEL elem_rel OEL <∙> pi_glu_exp_pred r sub_s3_s' in_rel IP IEL elem_rel OEL).
Proof.
  intros.
  repeat split; intros []; econstructor; mauto 3.
Qed.

Lemma glu_sort_elem_pi_lowering_main {P} (pred_P : PredicativeSig P) : forall {s1 s2 s3 s} {r : Ru_pi P s1 s2 s3} {a ρ B typ_rel exp_rel},
    {{ DG Π r a ρ B ∈ glu_sort_elem pred_P s ↘ typ_rel ↘ exp_rel }} ->
    st_subtyp s3 s /\
      exists typ_rel' exp_rel',
        {{ DG Π r a ρ B ∈ glu_sort_elem pred_P s3 ↘ typ_rel' ↘ exp_rel' }}.
Proof.
  simpl.
  intros.
  assert (per_sort pred_P s d{{{ Π r a ρ B }}} d{{{ Π r a ρ B }}}) as [elem_rel ?] by mauto 3.
  eapply per_sort_elem_pi_lowering in H0.
  invert_glu_sort_elem H.
  clear_pi_sort_eq_and_pred_rel.
  split; [eassumption|].
  repeat eexists.
  
  unshelve glu_sort_elem_econstructor; try reflexivity; shelve_unifiable; mauto 2.
  - destruct_conjs.
    split; intros; subst; mauto 2.
  - intros.
    specialize (H0 _ equiv_c _ H5) as [].
    clear_pi_sort_eq_and_pred_rel.
    split; intros; subst; mauto 2.
Qed.

Lemma glu_sort_elem_pi_lowering_sub {P} (pred_P : PredicativeSig P) : forall {s1 s2 s3 s} {r : Ru_pi P s1 s2 s3} {a ρ B typ_rel exp_rel},
    {{ DG Π r a ρ B ∈ glu_sort_elem pred_P s ↘ typ_rel ↘ exp_rel }} ->
    st_subtyp s3 s.
Proof. eapply glu_sort_elem_pi_lowering_main; eauto. Qed.


Lemma glu_sort_elem_pi_lowering {P} (pred_P : PredicativeSig P) : forall {s1 s2 s3 s} {r : Ru_pi P s1 s2 s3} {a ρ B typ_rel exp_rel},
    {{ DG Π r a ρ B ∈ glu_sort_elem pred_P s ↘ typ_rel ↘ exp_rel }} ->
    exists typ_rel' exp_rel',
      {{ DG Π r a ρ B ∈ glu_sort_elem pred_P s3 ↘ typ_rel' ↘ exp_rel' }}.        
Proof. eapply glu_sort_elem_pi_lowering_main; eauto. Qed.

#[local]
Lemma glu_sort_elem_cumulativity {P} (pred_P : PredicativeSig P) : forall {s s' a typ_rel typ_rel' exp_rel exp_rel'},
    st_subtyp s s' ->
    {{ DG a ∈ glu_sort_elem pred_P s ↘ typ_rel ↘ exp_rel }} ->
    {{ DG a ∈ glu_sort_elem pred_P s' ↘ typ_rel' ↘ exp_rel' }} ->
    (forall Γ A, {{ Γ ⊢ A ® typ_rel }} -> {{ Γ ⊢ A ® typ_rel' }}) /\
      (forall Γ A M m, {{ Γ ⊢ M : A ® m ∈ exp_rel }} -> {{ Γ ⊢ M : A ® m ∈ exp_rel' }}) /\
      (forall Γ A M m, {{ Γ ⊢ A ® typ_rel }} -> {{ Γ ⊢ M : A ® m ∈ exp_rel' }} -> {{ Γ ⊢ M : A ® m ∈ exp_rel }}).
Proof with mautosolve 4.
  simpl.
  intros * Hsub Hglu Hglu'. gen exp_rel' typ_rel' s'.
  induction Hglu using glu_sort_elem_ind; repeat split; intros;
    try assert {{ DF a ≈ a ∈ per_sort_elem pred_P s' ↘ in_rel }} by mauto 2;
    try assert {{ DF a ≈ a ∈ per_sort_elem pred_P s' ↘ fst_rel }} by mauto 2;
    unshelve invert_glu_sort_elem Hglu'; try (etransitivity; eassumption); shelve_unifiable;
    handle_functional_glu_sort_elem P;
    simpl in *;
    try solve [repeat split; intros; destruct_conjs; mauto 2 | intuition mauto 3 using glu_bot_typ_cumu_ge].
  
  - eapply wf_exp_eq_conv; mauto 3.
  - destruct_conjs.
    repeat split; mauto 3.
    + eapply wf_exp_eq_conv; mauto 3.
    + repeat eexists; mauto 2.

  - destruct_by_head (@pi_glu_typ_pred P).
    econstructor; intros; mauto 4.
    (* + eapply wf_exp_eq_conv; mauto 3. *)
    + match_by_head (per_sort_elem pred_P) ltac:(fun H => directed invert_per_sort_elem H).
      clear_pi_sort_eq_and_pred_rel.
      handle_per_sort_elem_irrel.
      assert (in_rel0 m m) by intuition.
      assert (in_rel1 m m) by intuition.
      destruct_rel_mod_eval.
      simplify_evals. rename a0 into b.

      clear_pi_sort_eq_and_pred_rel.
      handle_per_sort_elem_irrel.
      assert (glu_sort_elem pred_P s2 (x m equiv_m) (x0 m equiv_m) b) by mauto 2.
      assert (glu_sort_elem pred_P s2 (OP m equiv_m) (OEL m equiv_m) b) by mauto 2.
      handle_functional_glu_sort_elem P.
      eapply H21. (* H21 : x m equiv_m <∙> OP m equiv_m *)
      mauto 3.

  - handle_per_sort_elem_irrel.
    destruct_by_head (pi_glu_exp_pred r sub_s3_s).
    econstructor; intros; mauto 4.
    + match_by_head (per_sort_elem pred_P) ltac:(fun H => directed invert_per_sort_elem H).
      clear_pi_sort_eq_and_pred_rel.
      handle_per_sort_elem_irrel.        
      assert (in_rel0 n n) by intuition.
      assert (in_rel1 n n) by intuition.
      destruct_rel_mod_eval.
      simplify_evals. rename a0 into b.
      clear_pi_sort_eq_and_pred_rel.
      handle_per_sort_elem_irrel.

      assert (glu_sort_elem pred_P s2 (x n equiv_n) (x0 n equiv_n) b) by mauto 2.
      assert (glu_sort_elem pred_P s2 (OP n equiv_n) (OEL n equiv_n) b) by mauto 2.
      handle_functional_glu_sort_elem P.
      assert (exists mn : domain P, {{ $| m & n |↘ mn }} /\ OEL n equiv_n Γ' {{{ OT[σ,,N] }}} {{{ M[σ] N }}} mn) as [mn []] by mauto 2.
      eexists; split; mauto 2.
      eapply H27; eassumption. (* H27 : x0 n equiv_n <∙> OEL n equiv_n *)

  - handle_per_sort_elem_irrel.
    simpl_glu_rel.

    assert (sub_s3_s3 : st_subtyp s3 s3) by reflexivity.
    assert (glu_sort_elem pred_P s3 (pi_glu_typ_pred r sub_s3_s3 in_rel IP IEL OP) (pi_glu_exp_pred r sub_s3_s3 in_rel IP IEL elem_rel OEL) d{{{ Π r a ρ B }}}).
    {
      glu_sort_elem_econstructor; mauto 2; try reflexivity.
      - split; intros; subst; mauto 2.
      - intros.
        specialize (H1 _ equiv_c _ H18).
        split; intros; subst; mauto 2.
      - eapply per_sort_elem_pi_lowering; mauto 2.
    }

    invert_per_sort_elem H17. (* H17 : per_sort_elem pred_P s' elem_rel d{{{ Π r a ρ B }}} d{{{ Π r a ρ B }}} *)
    assert (per_sort_elem pred_P s1 in_rel0 a a) by (destruct_conjs; pose proof ord_ru_pi_sub pred_P r sub as [[] ?]; subst; mauto 2).
    handle_per_sort_elem_irrel.      
    
    econstructor; intros; mauto 3.
    assert (in_rel0 n n) by intuition.
    destruct_rel_mod_eval.
    simplify_evals.
    rename a0 into b.
    assert (glu_sort_elem pred_P s2 (x n equiv_n) (x0 n equiv_n) b) by mauto 2.
    assert (glu_sort_elem pred_P s2 (OP n equiv_n) (OEL n equiv_n) b) by mauto 2.
    handle_functional_glu_sort_elem P.

    assert (IP Γ' {{{ IT0[σ] }}}) by mauto 2.
    assert (IP Γ' {{{ IT[σ] }}}) by mauto 2.
    assert {{ Γ' ⊢ IT[σ] ≈ IT0[σ] : Sort@s1 }} by mauto 2.
    assert (IEL Γ' {{{ IT0[σ] }}} N n) by (eapply glu_sort_elem_trm_resp_typ_exp_eq; mauto 3).
    
    assert (OP n equiv_n Γ' {{{ OT[σ,,N] }}}) by mauto 2.
    assert (exists mn, {{ $| m & n |↘ mn }} /\ x0 n equiv_n Γ' {{{ OT0[σ,,N] }}} {{{ M[σ] N }}} mn) as [mn []] by mauto 2.
    assert (OP n equiv_n Γ' {{{ OT0[σ,,N] }}}).
    {
      eapply H31. (* H31 : x n equiv_n <∙> OP n equiv_n *)
      eapply glu_sort_elem_trm_typ; mauto 2.
    }
    
    eexists; split; mauto 2.
    assert {{ Γ' ⊢ OT[σ,,N] ≈ OT0[σ,,N] : Sort@s2 }} as -> by mauto 2.
    eapply H32. (* H32 : x0 n equiv_n <∙> OEL n equiv_n *)
    eassumption.
    
  - eapply wf_exp_eq_conv; mauto 3.
  - destruct_conjs; split.
    + eapply wf_exp_eq_conv; mauto 3.
    + eapply glu_nat_rule_irrelevance; mauto 2.

  - destruct_conjs.
    assert {{ Γ ⊢ Sort@s ⊆ Sort@s' }} by mauto 3.
    split; mauto 3.
    intros.
    eapply wf_exp_eq_conv'; mauto 4.
    
  - simpl_glu_rel.
    econstructor; mauto 3.
    econstructor; mauto 3.
    intros.
    eapply wf_exp_eq_conv'; mauto 4.
  - simpl_glu_rel.
    econstructor; mauto 3.
    econstructor; mauto 3.
Qed.


Corollary glu_sort_elem_typ_cumu {P} (pred_P : PredicativeSig P) : forall {s s' a typ_rel typ_rel' exp_rel exp_rel' Γ A},
    st_subtyp s s' ->
    {{ DG a ∈ glu_sort_elem pred_P s ↘ typ_rel ↘ exp_rel }} ->
    {{ DG a ∈ glu_sort_elem pred_P s' ↘ typ_rel' ↘ exp_rel' }} ->
    {{ Γ ⊢ A ® typ_rel }} ->
    {{ Γ ⊢ A ® typ_rel' }}.
Proof.
  intros * sub_s_s' Hglu Hglu' ?.
  pose proof glu_sort_elem_cumulativity pred_P sub_s_s' Hglu Hglu' as [? []].
  mauto 2.
Qed.

Corollary glu_sort_elem_exp_cumu {P} (pred_P : PredicativeSig P) : forall {s s' a typ_rel typ_rel' exp_rel exp_rel' Γ M A m},
    st_subtyp s s' ->
    {{ DG a ∈ glu_sort_elem pred_P s ↘ typ_rel ↘ exp_rel }} ->
    {{ DG a ∈ glu_sort_elem pred_P s' ↘ typ_rel' ↘ exp_rel' }} ->
    {{ Γ ⊢ M : A ® m ∈ exp_rel }} ->
    {{ Γ ⊢ M : A ® m ∈ exp_rel' }}.
Proof.
  intros * sub_s_s' Hglu Hglu' ?.
  pose proof glu_sort_elem_cumulativity pred_P sub_s_s' Hglu Hglu' as [? []].
  mauto 2.
Qed.

Corollary glu_sort_elem_exp_lower {P} (pred_P : PredicativeSig P) : forall {s s' a typ_rel typ_rel' exp_rel exp_rel' Γ A M m},
    st_subtyp s s' ->
    {{ DG a ∈ glu_sort_elem pred_P s ↘ typ_rel ↘ exp_rel }} ->
    {{ DG a ∈ glu_sort_elem pred_P s' ↘ typ_rel' ↘ exp_rel' }} ->
    {{ Γ ⊢ A ® typ_rel }} ->
    {{ Γ ⊢ M : A ® m ∈ exp_rel' }} ->
    {{ Γ ⊢ M : A ® m ∈ exp_rel }}.
Proof.
  intros * sub_s_s' Hglu Hglu' ? ?.
  pose proof glu_sort_elem_cumulativity pred_P sub_s_s' Hglu Hglu' as [? []].
  mauto 2.
Qed.


Corollary glu_sort_elem_exp_conv {P} (pred_P : PredicativeSig P) : forall {saa' sa sa' a a' typ_rel typ_rel' exp_rel exp_rel' Γ A M m},
    {{ Dom a ≈ a' ∈ per_sort pred_P saa' }} ->
    {{ DG a ∈ glu_sort_elem pred_P sa ↘ typ_rel ↘ exp_rel }} ->
    {{ DG a' ∈ glu_sort_elem pred_P sa' ↘ typ_rel' ↘ exp_rel' }} ->
    {{ Γ ⊢ M : A ® m ∈ exp_rel }} ->
    {{ Γ ⊢ A ® typ_rel' }} ->
    {{ Γ ⊢ M : A ® m ∈ exp_rel' }}.
Proof.
  intros * [] ? ? ? ?.

  assert (per_typ_elem pred_P x a a') by mauto 2.
  assert (per_sort_elem pred_P sa x a a') by (assert (per_sort pred_P sa a a) as [R2 ?]; mauto 3).
  assert (per_sort_elem pred_P sa' x a' a) by (assert (per_sort pred_P sa' a' a') as [R3 ?]; symmetry in H4; mauto 3).
  assert (glu_sort_elem pred_P sa typ_rel exp_rel a') by (eapply glu_sort_elem_resp_per_sort; mauto 3).
  assert (glu_sort_elem pred_P sa' typ_rel' exp_rel' a) by (eapply glu_sort_elem_resp_per_sort; mauto 3).

  pose proof H0.
  invert_glu_sort_elem H0.
  - invert_glu_sort_elem H9.
    unfold sort_glu_exp_pred' in *.
    unfold glu_sort_typ_rec in *.
    apply_predicate_equivalence.
    destruct_conjs.
    repeat eexists; mauto 2.

  - pose proof H12.
    assert (st_subtyp s3 sa').
    {
      match_by_head (per_sort_elem pred_P sa') ltac:(fun H => directed invert_per_sort_elem H).
      eassumption.
    }
    unshelve invert_glu_sort_elem H12; try eassumption; shelve_unifiable.
    
    assert (glu_sort_elem pred_P s1 IP IEL a) by (destruct_conjs; pose proof ord_ru_pi_sub pred_P r sub_s3_s as [[] ?]; subst; mauto 2).
    handle_functional_glu_sort_elem P.
    rename x0 into IP, x1 into IEL.
        
    assert (exists typ_rel exp_rel, glu_sort_elem pred_P s3 typ_rel exp_rel d{{{ Π r a ρ B }}}) as [typ_rel [exp_rel ?]] by (eapply glu_sort_elem_pi_lowering; mauto 2).
    pose proof H3.
    unshelve invert_glu_sort_elem H3; try reflexivity; shelve_unifiable.
    
    simpl_glu_rel.
    handle_per_sort_elem_irrel.
    econstructor; mauto 2.

    intros.
    invert_per_sort_elem H28.
    assert (per_sort_elem pred_P s1 in_rel0 a a) by (destruct_conjs; pose proof ord_ru_pi_sub pred_P r ltac:(reflexivity) as [[] ?]; subst; mauto 2).
    handle_per_sort_elem_irrel.
    assert (in_rel0 n n) by intuition.
    destruct_rel_mod_eval.
    simplify_evals.
    rename a0 into b.
    assert (glu_sort_elem pred_P s2 (x2 n equiv_n) (x3 n equiv_n) b) by mauto 2.
    assert (glu_sort_elem pred_P s2 (x0 n equiv_n) (x1 n equiv_n) b) by mauto 2.
    specialize (H1 n equiv_n b ltac:(eassumption)) as [].
    assert (glu_sort_elem pred_P s2 (OP n equiv_n) (OEL n equiv_n) b) by (pose proof ord_ru_pi_sub pred_P r sub_s3_s as [? []]; subst; mauto 2).
    handle_functional_glu_sort_elem P.

    assert (x2 n equiv_n Γ' {{{ OT0[σ,,N] }}}) by mauto 2.
    assert (IP Γ' {{{ IT[σ] }}}) by mauto 2.
    assert (IP Γ' {{{ IT0[σ] }}}) by mauto 2.
    assert {{ Γ' ⊢ IT[σ] ≈ IT0[σ] : Sort@s1 }} by mauto 2.
    assert (IEL Γ' {{{ IT[σ] }}} N n) by (eapply glu_sort_elem_trm_resp_typ_exp_eq; mauto 2).
    assert (exists mn : domain P, {{ $| m & n |↘ mn }} /\ OEL n equiv_n Γ' {{{ OT[σ,,N] }}} {{{ M[σ] N }}} mn) as [mn []] by mauto 2.
    eexists; split; mauto 2.
    eapply H52.
    eapply H51 in H33.
    assert (OP n equiv_n Γ' {{{ OT[σ,,N] }}}) by (eapply glu_sort_elem_trm_typ; mauto 2).
    assert {{ Γ' ⊢ OT[σ,,N] ≈ OT0[σ,,N] : Sort@s2 }} as <- by mauto 2.
    eassumption.

  - invert_glu_sort_elem H9.
    simpl_glu_rel.
    split; mauto 2.

  - invert_glu_sort_elem H10.
    simpl_glu_rel.
    econstructor; mauto 2.
    econstructor; mauto 2.
Qed.

Lemma glu_typ_elem_exp_conv {P} (pred_P : PredicativeSig P) : forall {so so' a a' typ_rel typ_rel' exp_rel exp_rel' Γ A M m},
    {{ Dom a ≈ a' ∈ per_typ pred_P }} ->
    {{ DG a ∈ glu_typ_elem pred_P so ↘ typ_rel ↘ exp_rel }} ->
    {{ DG a' ∈ glu_typ_elem pred_P so' ↘ typ_rel' ↘ exp_rel' }} ->
    {{ Γ ⊢ M : A ® m ∈ exp_rel }} ->
    {{ Γ ⊢ A ® typ_rel' }} ->
    {{ Γ ⊢ M : A ® m ∈ exp_rel' }}.
Proof.
  intros * [R Hper] Hglu Hglu' ? ?.
  inversion Hglu; subst;
    dependent destruction Hglu'.
  - invert_per_typ_elem_sort Hper.
    inversion H5; subst.
    apply_predicate_equivalence.
    eassumption.
  - invert_per_typ_elem_sort Hper; subst.
    invert_glu_sort_elem H.
    simpl_glu_rel.
    assert {{ Γ ⊢ M : Sort@s }} by (eapply glu_sort_elem_sort_lvl; mauto 2).
    split; mauto 3.
    split; mauto 2.
    unfold glu_sort_typ_rec.
    eauto.
  - symmetry in Hper.
    invert_per_typ_elem_sort Hper; subst.
    invert_glu_sort_elem H3.
    simpl_glu_rel.
    split; mauto 2.
  - assert (per_sort pred_P s a a) as [R'] by mauto 2.
    assert (per_sort pred_P s a a0) by (eexists; mauto 2).
    eapply (glu_sort_elem_exp_conv pred_P H4 H2 H); eassumption.
Qed.
