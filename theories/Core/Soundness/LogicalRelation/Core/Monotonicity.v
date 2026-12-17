From Stdlib Require Import Equivalence Morphisms Morphisms_Prop Morphisms_Relations Relation_Definitions RelationClasses.

From McPTS Require Import PtsSignature LibTactics Base.
From McPTS.Core.Syntactic Require Import Corollaries.
From McPTS.Core.Soundness.LogicalRelation Require Import Definitions.
From McPTS.Core.Soundness.LogicalRelation.Core Require Import Tactics BasicRewrite NatLemmas SortConstructor SyntacticEscape SyntacticStability Functionality Inversion PERStability.
From McPTS.Core.Syntactic.Weakening Require Export Lemmas.
Import Domain_Notations.


Lemma glu_sort_elem_mut_monotone {P} (pred_P : PredicativeSig P) : forall s a typ_rel exp_rel,
    {{ DG a ∈ glu_sort_elem pred_P s ↘ typ_rel ↘ exp_rel }} ->
    forall Γ' σ Γ,
      {{ Γ' ⊢w σ : Γ }} ->
      (forall A,
        {{ Γ ⊢ A ® typ_rel }} ->
        {{ Γ' ⊢ A[σ] ® typ_rel }}) /\
    (forall M A m,
      {{ Γ ⊢ M : A ® m ∈ exp_rel }} ->
      {{ Γ' ⊢ M[σ] : A[σ] ® m ∈ exp_rel }}).
Proof.
  simpl. induction 1 using glu_sort_elem_ind;
    split; intros;
    saturate_weakening_escape;
    handle_functional_glu_sort_elem P;
    simpl in *;
    destruct_all;
    try solve [bulky_rewrite].

  - assert {{ ⊢ Γ' }} by mauto 2.
    assert {{ Γ' ⊢ Sort@s' ⊆ Sort@s }} by mauto 2.
    assert {{ Γ' ⊢ Sort@s'' : Sort@s }} by mauto 3.
    assert {{ ⊢ Γ }} by mauto 2.
    assert {{ Γ ⊢ Sort@s' ⊆ Sort@s }} by mauto 2.
    assert {{ Γ ⊢ Sort@s'' : Sort@s }} by mauto 3.
    transitivity {{{ Sort@s''[σ] }}}; mauto 3.
    
  - gen_presups; repeat eexists; mauto 2; bulky_rewrite.
    + assert {{ ⊢ Γ' }} by mauto 2.
      assert {{ Γ' ⊢ Sort@s' ⊆ Sort@s }} by mauto 2.
      assert {{ Γ' ⊢ Sort@s'' : Sort@s }} by mauto 3.
      mauto 3.
    + assert {{ ⊢ Γ' }} by mauto 2.
      assert {{ Γ' ⊢ Sort@s' ⊆ Sort@s }} by mauto 2.
      mauto 3.
    + eapply H in H3; eauto; intuition.
  - (* destruct H7. *)
    simpl_glu_rel.
    econstructor; eauto; try solve [bulky_rewrite]; mauto 3.
    + transitivity {{{ (Π r IT OT)[σ] }}}; mauto 3.
      eapply wf_exp_eq_conv with (A := {{{ Sort@s3 }}}); mauto 3.
    + intros.
      eapply IHglu_sort_elem; eauto.
    + intros.
      saturate_weakening_escape.
      saturate_glu_info.
      invert_per_sort_elems.
      assert (per_sort_elem pred_P s1 in_rel0 a a) by (destruct_conjs; pose proof ord_ru_pi_sub pred_P r sub as [[] ?]; subst; mauto).
      handle_per_sort_elem_irrel.
      assert (in_rel0 m m) by intuition.
      destruct_rel_mod_eval.
      simplify_evals.
      deepexec H1 ltac:(fun H => pose proof H).
      assert {{ Γ'0 ⊢s (q σ)∘(σ0,,M) ≈ σ∘σ0,,M : Γ, IT }} by mauto.
      assert {{ Γ', IT[σ] ⊢s q σ : Γ, IT }} by mauto 3.
      assert {{ Γ'0 ⊢s σ0,,M : Γ', IT[σ] }} by mauto 4.
      assert {{ Γ'0 ⊢ OT[q σ][σ0,,M] ≈ OT[(q σ)∘(σ0,,M)] : Sort@s2 }} by mauto.
      assert {{ Γ'0 ⊢ OT[q σ][σ0,,M] ≈ OT[σ∘σ0,,M] : Sort@s2 }} by mauto.
      enough (OP m equiv_m Γ'0 {{{ OT[σ∘σ0,,M] }}}) by (eapply glu_sort_elem_typ_resp_exp_eq; mauto 2).
      eapply H11; mauto.
      assert {{ Γ'0 ⊢ IT[σ∘σ0] ≈ IT[σ][σ0] : Sort@s1 }} by mauto 4.
      enough (IEL Γ'0 {{{ IT[σ][σ0] }}} M m) by (eapply glu_sort_elem_trm_resp_typ_exp_eq; mauto).
      eassumption.

  - simpl_glu_rel.
    econstructor; mauto 3;
      intros;
      saturate_weakening_escape.
    + transitivity {{{ (Π r IT OT)[σ] }}}; mauto 3.
      eapply wf_exp_eq_conv with (A := {{{ Sort@s3 }}}); mauto 3.
    + eapply IHglu_sort_elem; eauto.
    + saturate_glu_info.
      match_by_head @per_sort_elem ltac:(fun H => directed invert_per_sort_elem H).
      apply_equiv_left.
      assert (per_sort_elem pred_P s1 in_rel0 a a) by (destruct_conjs; pose proof ord_ru_pi_sub pred_P r sub as [[] ?]; subst; mauto).
      handle_per_sort_elem_irrel.
      assert (in_rel0 n n) by intuition.
      destruct_rel_mod_eval.
      destruct_rel_mod_app.
      simplify_evals.
      deepexec H1 ltac:(fun H => pose proof H).
      autorewrite with mcpts in *.
      repeat eexists; eauto.
      assert {{ Γ'0 ⊢s σ0,,N : Γ', IT[σ] }} by mauto 4.
      assert {{ Γ ⊢ M : Π r IT OT }} by mauto.
      assert {{ Γ' ⊢ M[σ] : (Π r IT OT)[σ] }} by mauto 3.
      assert {{ Γ'0 ⊢ M[σ][σ0] : (Π r IT OT)[σ][σ0] }} by mauto 4.
      assert {{ Γ'0 ⊢ (Π r IT OT)[σ][σ0] ≈ (Π r IT OT)[σ∘σ0] }} by (symmetry; mauto 3).
      assert {{ Γ'0 ⊢ M[σ][σ0] ≈ M[σ∘σ0] : (Π r IT OT)[σ][σ0] }} by mauto.
      assert {{ Γ'0 ⊢ (Π r IT OT)[σ∘σ0] ≈ Π r IT[σ∘σ0] OT[q (σ∘σ0)] }} by mauto 4.
      assert {{ Γ'0 ⊢ M[σ][σ0] ≈ M[σ∘σ0] : Π r IT[σ∘σ0] OT[q (σ∘σ0)] }} by mauto.
      assert {{ Γ'0 ⊢ IT[σ∘σ0] : Sort@s1 }} by mauto 4.
      assert {{ Γ'0 ⊢ IT[σ∘σ0] ≈ IT[σ][σ0] : Sort@s1 }} by mauto.
      assert {{ Γ'0, IT[σ∘σ0] ⊢ #0 : IT[(σ∘σ0)][Wk] }} by (eapply wf_exp_vlookup; econstructor; mauto 2).
      assert {{ Γ'0, IT[σ∘σ0] ⊢ IT[(σ∘σ0)∘Wk] ≈ IT[σ∘σ0][Wk] : Sort@s1[(σ∘σ0)∘Wk] }} by (eapply wf_exp_eq_sub_compose; mauto 3).
      gen_presup H39. (* H39 is the last assertion *)
      assert {{ Γ'0, IT[σ∘σ0] ⊢s (σ∘σ0)∘Wk : Γ }} by mauto 4.
      assert {{ Γ'0, IT[σ∘σ0] ⊢ Sort@s1[(σ∘σ0)∘Wk] ≈ Sort@s1 }} by mauto 4.
      assert {{ Γ'0, IT[σ∘σ0] ⊢ IT[(σ∘σ0)∘Wk] ≈ IT[σ∘σ0][Wk] : Sort@s1 }} by mauto 3.  
      assert {{ Γ'0, IT[σ∘σ0] ⊢ #0 : IT[(σ∘σ0)∘Wk] }} by mauto 3.
      assert {{ Γ'0, IT[σ∘σ0] ⊢ OT[q (σ∘σ0)] : Sort@s2 }} by mauto 4.
      assert {{ Γ'0 ⊢ M[σ][σ0] N ≈ M[σ∘σ0] N : OT[q (σ∘σ0)][Id,,N] }} by (eapply wf_exp_eq_app_cong; mauto 4).
      assert {{ Γ'0 ⊢ OT[(q (σ∘σ0))∘(Id,,N)] ≈ OT[q (σ∘σ0)][Id,,N] : Sort@s2[(q (σ∘σ0))∘(Id,,N)] }} by (eapply wf_exp_eq_sub_compose; mauto 4).
      assert {{ Γ'0 ⊢s Id,,N : Γ'0, IT[σ∘σ0] }} by mauto 4.
      assert {{ Γ'0 ⊢ Sort@s2[(q (σ∘σ0))∘(Id,,N)] ≈ Sort@s2 }} by mauto 5.
      assert {{ Γ'0 ⊢ OT[(q (σ∘σ0))∘(Id,,N)] ≈ OT[q (σ∘σ0)][Id,,N] : Sort@s2 }} by mauto 3. 
      assert {{ Γ'0 ⊢s (q (σ∘σ0))∘(Id,,N) ≈ σ∘σ0,,N : Γ, IT }} by (eapply wf_sub_eq_q_sigma_id_extend; mauto 3).
      assert {{ Γ, IT ⊢ OT ≈ OT : Sort@s2 }} by mauto 3.
      assert {{ Γ'0 ⊢ OT[(q (σ∘σ0))∘(Id,,N)] ≈ OT[σ∘σ0,,N] : Sort@s2 }} by mauto 3.
      assert {{ Γ'0 ⊢ OT[q (σ∘σ0)][Id,,N] ≈ OT[σ∘σ0,,N] : Sort@s2 }} by mauto.
      assert {{ Γ'0 ⊢ M[σ][σ0] N ≈ M[σ∘σ0] N : OT[σ∘σ0,,N] }} by mauto.
      assert {{ Γ'0 ⊢s (q σ)∘(σ0,,N) ≈ (σ∘σ0),,N : Γ, IT }} by mauto 3.
      assert {{ Γ'0 ⊢ OT[(q σ)∘(σ0,,N)] ≈ OT[q σ][σ0,,N] : Sort@s2 }} by mauto.
      assert {{ Γ'0 ⊢ OT[(q σ)∘(σ0,,N)] ≈ OT[σ∘σ0,,N] : Sort@s2 }} by mauto 4.
      assert {{ Γ'0 ⊢ OT[q σ][σ0,,N] ≈ OT[σ∘σ0,,N] : Sort@s2 }} by mauto.
      enough (OEL n equiv_n Γ'0 {{{ OT[σ∘σ0,,N] }}} {{{ M[σ][σ0] N }}} fa) by (eapply glu_sort_elem_trm_resp_typ_exp_eq; mauto 3).
      enough (OEL n equiv_n Γ'0 {{{ OT[σ∘σ0,,N] }}} {{{ M[σ∘σ0] N }}} fa) by (eapply glu_sort_elem_trm_resp_exp_eq; mauto 3).
      assert (IEL Γ'0 {{{ IT[σ∘σ0] }}} N n) by (eapply glu_sort_elem_trm_resp_typ_exp_eq; mauto 3).
      assert (exists mn : domain P, {{ $| m & n |↘ mn }} /\ OEL n equiv_n Γ'0 {{{ OT[σ∘σ0,,N] }}} {{{ M[σ∘σ0] N }}} mn) by mauto 3.
      destruct_conjs.
      simplify_evals.
      eassumption.

  - transitivity {{{ ℕ[σ] }}}; mauto 3.
    eapply wf_exp_eq_conv; mauto 3.
  - split.
    + transitivity {{{ ℕ[σ] }}}; mauto 3.
      eapply wf_exp_eq_conv; mauto 3.
    + gen_presups.
      eapply glu_nat_monotone; mauto 2.

  - destruct_conjs.
    split; [mauto 3 |].
    intros.
    saturate_weakening_escape.
    transitivity {{{ A[σ∘σ0] }}}.
    + symmetry.
      mauto.
    + mauto 3.

  - simpl_glu_rel.
    econstructor; repeat split; mauto 3;
      intros;
      saturate_weakening_escape.
    + transitivity {{{ A[σ∘σ0] }}}.
      * symmetry.
        mauto.
      * mauto 3.
    + transitivity {{{ M[σ∘σ0] }}}.
      * symmetry; mauto 4.
      * enough {{ Γ'0 ⊢ M[σ∘σ0] ≈ M' : A[σ∘σ0] }} by mauto.
        mauto 3.
Qed.


Lemma glu_sort_elem_typ_monotone {P} (pred_P : PredicativeSig P) : forall s a typ_rel exp_rel Γ' σ Γ A,
    {{ DG a ∈ glu_sort_elem pred_P s ↘ typ_rel ↘ exp_rel }} ->
    {{ Γ ⊢ A ® typ_rel }} ->
    {{ Γ' ⊢w σ : Γ }} ->
    {{ Γ' ⊢ A[σ] ® typ_rel }}.
Proof.
  intros * H; intros.
  eapply glu_sort_elem_mut_monotone in H; eauto.
  intuition.
Qed.

Lemma glu_sort_elem_exp_monotone {P} (pred_P : PredicativeSig P) : forall s a typ_rel exp_rel Γ' σ Γ M A m,
    {{ DG a ∈ glu_sort_elem pred_P s ↘ typ_rel ↘ exp_rel }} ->
    {{ Γ ⊢ M : A ® m ∈ exp_rel }} ->
    {{ Γ' ⊢w σ : Γ }} ->
    {{ Γ' ⊢ M[σ] : A[σ] ® m ∈ exp_rel }}.
Proof.
  intros * H; intros.
  eapply glu_sort_elem_mut_monotone in H; eauto.
  intuition.
Qed.

Lemma glu_typ_elem_typ_monotone {P} (pred_P : PredicativeSig P) : forall so a typ_rel exp_rel Γ' σ Γ A,
    {{ DG a ∈ glu_typ_elem pred_P so ↘ typ_rel ↘ exp_rel }} ->
    {{ Γ ⊢ A ® typ_rel }} ->
    {{ Γ' ⊢w σ : Γ }} ->
    {{ Γ' ⊢ A[σ] ® typ_rel }}.
Proof.
  intros * H; intros.
  inversion H; subst.
  - apply_predicate_equivalence.
    unfold top_sort_glu_typ_pred in *.
    gen_presups.
    assert {{ Γ' ⊢ Sort@s[σ] ≈ Sort@s }} by mauto 3.
    assert {{ Γ' ⊢ A[σ] ≈ Sort@s[σ] }} by mauto 3.
    mautosolve 3.
  - eapply glu_sort_elem_typ_monotone; mauto 3.
Qed.

Lemma glu_typ_elem_exp_monotone {P} (pred_P : PredicativeSig P) : forall so a typ_rel exp_rel Γ' σ Γ M A m,
    {{ DG a ∈ glu_typ_elem pred_P so ↘ typ_rel ↘ exp_rel }} ->
    {{ Γ ⊢ M : A ® m ∈ exp_rel }} ->
    {{ Γ' ⊢w σ : Γ }} ->
    {{ Γ' ⊢ M[σ] : A[σ] ® m ∈ exp_rel }}.
Proof.
  intros * H; intros.
  inversion H; subst.
  - apply_predicate_equivalence.
    unfold top_sort_glu_exp_pred in *.
    destruct_conjs.
    assert {{ Γ' ⊢ Sort@s[σ] ≈ Sort@s }} by mauto 3.
    assert {{ Γ' ⊢ A[σ] ≈ Sort@s[σ] }} by mauto 3.
    split; mauto 3.
    repeat eexists; mauto 3.
    eapply glu_sort_elem_typ_monotone; mauto 3.
  - eapply glu_sort_elem_exp_monotone; mauto 3.
Qed.
