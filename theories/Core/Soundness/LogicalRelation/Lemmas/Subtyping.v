From Stdlib Require Import Equivalence Morphisms Morphisms_Prop Morphisms_Relations Relation_Definitions RelationClasses.

From McPTS Require Import PtsSignature LibTactics Base.
From McPTS.Core.Completeness Require Import FundamentalTheorem.
From McPTS.Core.Semantic Require Import Realizability.
From McPTS.Core.Soundness Require Export Realizability.
From McPTS.Core.Soundness.LogicalRelation.Lemmas Require Import Uniqueness Cumulativity.
Import Domain_Notations.

Lemma glu_sort_elem_per_subtyp_typ_sorted_escape {P} (pred_P : PredicativeSig P) : forall {s a a' typ_rel typ_rel' exp_rel exp_rel' Γ A A'},
    {{ SubT a <: a' ∈ per_subtyp pred_P }} ->
    {{ DG a ∈ glu_sort_elem pred_P s ↘ typ_rel ↘ exp_rel }} ->
    {{ DG a' ∈ glu_sort_elem pred_P s ↘ typ_rel' ↘ exp_rel' }} ->
    {{ Γ ⊢ A ® typ_rel }} ->
    {{ Γ ⊢ A' ® typ_rel' }} ->
    {{ Γ ⊢ A ⊆ A' }}.
Proof.
  handle_per_sort_elem_irrel.
  intros * Hsubtyp Hglu Hglu' HA HA'.
  gen A' A Γ. gen exp_rel' exp_rel typ_rel' typ_rel. gen s.
  induction Hsubtyp; intros; subst;
    saturate_refl_for (per_sort_elem pred_P);
    try solve [simpl in *; bulky_rewrite; mauto 3];
    unshelve invert_glu_sort_elem Hglu; try eauto using glu_sort_elem_pi_lowering_sub; shelve_unifiable;
    handle_functional_glu_sort_elem P;
    handle_per_sort_elem_irrel;
    destruct_by_head (@pi_glu_typ_pred P);
    saturate_glu_by_per;
    unshelve invert_glu_sort_elem Hglu'; try eassumption; only 1:(invert_per_sort_elems; eassumption); shelve_unifiable;
    handle_functional_glu_sort_elem P.
  
  - unfold sort_glu_typ_pred in *.
    assert {{ Γ ⊢ A ⊆ Sort@s1 }} by mauto 3.
    assert {{ Γ ⊢ Sort@s1 ⊆ Sort@s2 }} by mauto 3.
    assert {{ Γ ⊢ Sort@s2 ⊆ A' }} by mauto 4.
    bulky_rewrite.

  - unfold nat_glu_typ_pred in *.
    assert {{ Γ ⊢ A ⊆ ℕ }} by mauto 3.
    assert {{ Γ ⊢ ℕ ⊆ A' }} by mauto 4.
    etransitivity; mauto 2.
    
  - simpl_glu_rel.
    rename A0 into A', IT0 into IT', OT0 into OT'.
    rename x into IP', x0 into IEL', x1 into OP', x2 into OEL', x3 into OP, x4 into OEL.
    
    assert {{ Γ ⊢ A ⊆ Π r IT OT }} by mauto 3.
    transitivity {{{ Π r IT OT }}}; mauto 2.
    assert {{ Γ ⊢ Π r IT' OT' ⊆ A' }} by mauto 4.
    transitivity {{{ Π r IT' OT' }}}; mauto 2.
    
    assert {{ Γ ⊢w Id : Γ }} by mauto 3.
    assert (IP' Γ {{{ IT[Id] }}}) by mauto 2.
    assert (IP' Γ {{{ IT'[Id] }}}) by mauto 2.
    assert {{ Γ ⊢ IT[Id] ≈ IT : Sort@s1 }} by mauto 3.
    assert (IP' Γ IT) by (rewrite -> H27 in H25; eassumption).
    assert {{ Γ ⊢ IT'[Id] ≈ IT' : Sort@s1 }} by mauto 3.
    assert (IP' Γ IT') by (rewrite -> H29 in H26; eassumption).
    assert {{ Γ ⊢ IT ≈ IT' : Sort@s1 }} by mauto 2.
    
    assert {{ Dom ⇑! a (length Γ) ≈ ⇑! a' (length Γ) ∈ in_rel }} as equiv0_len_len' by (eapply per_bot_then_per_elem; mauto 4).
    assert {{ Dom ⇑! a (length Γ) ≈ ⇑! a (length Γ) ∈ in_rel }} as equiv0_len_len by (eapply per_bot_then_per_elem; mauto 4).
    assert {{ Dom ⇑! a' (length Γ) ≈ ⇑! a' (length Γ) ∈ in_rel }} as equiv0_len'_len' by (eapply per_bot_then_per_elem; mauto 4).
    handle_per_sort_elem_irrel.

    match_by_head (per_sort_elem pred_P) ltac:(fun H => directed invert_per_sort_elem H).
    destruct_conjs.

    clear_pi_sort_eq_and_pred_rel.
    handle_per_sort_elem_irrel.
    
    assert (in_rel d{{{ ⇑! a (length Γ) }}} d{{{ ⇑! a' (length Γ) }}}) as equiv_len_len' by intuition.
    assert (in_rel d{{{ ⇑! a (length Γ) }}} d{{{ ⇑! a (length Γ) }}}) as equiv_len_len by intuition.
    assert (in_rel d{{{ ⇑! a' (length Γ) }}} d{{{ ⇑! a' (length Γ) }}}) as equiv_len'_len' by intuition.
    assert (in_rel1 d{{{ ⇑! a (length Γ) }}} d{{{ ⇑! a' (length Γ) }}}) as equiv1_len_len' by intuition.
    assert (in_rel1 d{{{ ⇑! a (length Γ) }}} d{{{ ⇑! a (length Γ) }}}) as equiv1_len_len by intuition.
    assert (in_rel1 d{{{ ⇑! a' (length Γ) }}} d{{{ ⇑! a' (length Γ) }}}) as equiv1_len'_len' by intuition.
    destruct_rel_mod_eval.    
    functional_eval_rewrite_clear.
    rename a0 into b'ρ'a', a1 into b'ρ'a, a3 into bρa', a4 into bρa.
    clear_pi_sort_eq_and_pred_rel.
    handle_per_sort_elem_irrel.
    
    assert {{ SubT bρa <: b'ρ'a' ∈ per_subtyp pred_P }} by mauto 2.
    rename equiv_len_len into equiv2_len_len, equiv_len_len' into equiv2_len_len', equiv_len'_len' into equiv2_len'_len'.
    assert (in_rel d{{{ ⇑! a (length Γ) }}} d{{{ ⇑! a' (length Γ) }}}) as equiv_len_len' by intuition.
    assert (in_rel d{{{ ⇑! a (length Γ) }}} d{{{ ⇑! a (length Γ) }}}) as equiv_len_len by intuition.
    assert (in_rel d{{{ ⇑! a' (length Γ) }}} d{{{ ⇑! a' (length Γ) }}}) as equiv_len'_len' by intuition.    
    assert (glu_sort_elem pred_P s2 (OP' _ equiv_len_len) (OEL' _ equiv_len_len) bρa) by mauto 2.
    assert (glu_sort_elem pred_P s2 (OP' _ equiv_len'_len') (OEL' _ equiv_len'_len') bρa') by mauto 2.
    assert (glu_sort_elem pred_P s2 (OP _ equiv_len_len) (OEL _ equiv_len_len) b'ρ'a) by mauto 2.
    assert (glu_sort_elem pred_P s2 (OP _ equiv_len'_len') (OEL _ equiv_len'_len') b'ρ'a') by mauto 2.

    assert (per_sort pred_P s2 bρa bρa') by mauto 3.
    assert (per_sort pred_P s2 b'ρ'a b'ρ'a') by mauto 3.

    assert (glu_sort_elem pred_P s2 (OP' _ equiv_len_len) (OEL' _ equiv_len_len) bρa') by (eapply glu_sort_elem_resp_per_sort; mauto 3).
    assert (glu_sort_elem pred_P s2 (OP _ equiv_len_len) (OEL _ equiv_len_len) b'ρ'a') by (eapply glu_sort_elem_resp_per_sort; mauto 3).
    handle_functional_glu_sort_elem P.
    clear_dups.

    assert {{ Γ, IT ⊢ #0 : IT[Wk] ® ⇑! a' (length Γ) ∈ IEL' }} by (eapply realize_glu_sort_elem_bot; [| eapply var_glu_elem_bot]; mauto 3).
    assert {{ Γ, IT' ⊢ #0 : IT'[Wk] ® ⇑! a' (length Γ) ∈ IEL' }} by (eapply realize_glu_sort_elem_bot; [| eapply var_glu_elem_bot]; mauto 3).
    simpl in H48, H51.
    
    assert {{ Γ, IT ⊢w Wk : Γ }} by mauto 3.
    assert (OP' d{{{ ⇑! a' (length Γ) }}} equiv_len'_len' {{{ Γ, IT }}} {{{ OT[Wk,,#0] }}}) by mauto 2.
    assert {{ Γ, IT' ⊢w Wk : Γ }} by mauto 3.
    assert (OP d{{{ ⇑! a' (length Γ) }}} equiv_len'_len' {{{ Γ, IT' }}} {{{ OT'[Wk,,#0] }}}) by mauto 2.
    
    
    eapply wf_typ_subtyp_pi'; mauto 3.

    assert {{ ⊢ Γ, IT ≈ Γ, IT' }} by mauto 4.
    assert {{ Γ, IT' ⊢s Wk,,#0 ≈ Id : Γ, IT' }} by mauto 3.
    assert {{ Γ, IT' ⊢ OT[Wk,,#0] ≈ OT : Sort@s2 }} by (transitivity {{{ OT[Id] }}}; mauto 3).
    assert {{ Γ, IT' ⊢ OT'[Wk,,#0] ≈ OT' : Sort@s2 }} by (transitivity {{{ OT'[Id] }}}; mauto 3).
    
    assert (OP' d{{{ ⇑! a (length Γ) }}} equiv_len_len {{{ Γ, IT' }}} {{{ OT[Wk,,#0] }}}) by (eapply H64; eapply glu_sort_elem_typ_resp_ctx_eq; mauto 3).    
    assert (OP' d{{{ ⇑! a (length Γ) }}} equiv_len_len {{{ Γ, IT' }}} OT) by (eapply glu_sort_elem_typ_resp_exp_eq; mauto 2).

    assert (OP d{{{ ⇑! a (length Γ) }}} equiv_len_len {{{ Γ, IT' }}} OT').
    {
      eapply H62.
      eapply glu_sort_elem_typ_resp_exp_eq; mauto 2.
    }
    eapply H1; mauto 3.
    
  - match_by_head (per_bot e e') ltac:(fun H => specialize (H (length Γ)) as [V []]).
    simpl in *.
    destruct_conjs.
    assert {{ Γ ⊢ A[Id] ≈ A : Sort@s }} by mauto 4.
    assert {{ Γ ⊢ A'[Id] ≈ A' : Sort@s }} by mauto 3.
    assert {{ Γ ⊢w Id : Γ }} by mauto 3.
    assert {{ Γ ⊢ A[Id] ≈ V : Sort@s }} by mauto 3.
    assert {{ Γ ⊢ A'[Id] ≈ V : Sort@s }} by mauto 3.
    assert {{ Γ ⊢ A ≈ V : Sort@s }} by (etransitivity; mauto 3).
    assert {{ Γ ⊢ A' ≈ V : Sort@s }} by (etransitivity; mauto 3).
    assert {{ Γ ⊢ A ≈ A' : Sort@s }} by (etransitivity; mauto 3).
    mauto 3.
Qed.

Lemma glu_sort_elem_per_subtyp_trm_conv {P} (pred_P : PredicativeSig P) : forall {s s' a a' typ_rel typ_rel' exp_rel exp_rel' Γ A A' M m},
    {{ SubT a <: a' ∈ per_subtyp pred_P }} ->
    {{ Γ ⊢ A ⊆ A' }} ->
    {{ DG a ∈ glu_sort_elem pred_P s ↘ typ_rel ↘ exp_rel }} ->
    {{ DG a' ∈ glu_sort_elem pred_P s' ↘ typ_rel' ↘ exp_rel' }} ->
    {{ Γ ⊢ A' ® typ_rel' }} ->
    {{ Γ ⊢ M : A ® m ∈ exp_rel }} ->
    {{ Γ ⊢ M : A' ® m ∈ exp_rel' }}.
Proof.
  intros * H.
  gen typ_rel typ_rel' exp_rel exp_rel'. gen A A' M m. gen s s' Γ.
  induction H; intros.
  - invert_glu_sort_elem H2.
    invert_glu_sort_elem H1.
    unfold sort_glu_exp_pred' in *.
    unfold glu_sort_typ_rec in *.
    
    simpl_glu_rel.
    handle_functional_glu_sort_elem P.
    
    epose proof glu_sort_elem_cumu pred_P H H8 as [? []].
    epose proof glu_sort_elem_typ_cumu pred_P H H8 H1 H9.
    simpl_glu_rel.
    
    split; [|split]; mauto 4.
  - invert_glu_sort_elem H2.
    invert_glu_sort_elem H1.
    unfold nat_glu_typ_pred in *.
    unfold nat_glu_exp_pred in *.
    simpl_glu_rel.
    handle_functional_glu_sort_elem P.
    split; mauto 3 using glu_nat_rule_irrelevance.
  - intros.
    invert_glu_sort_elem H5.
    invert_glu_sort_elem H10.
    invert_per_sort_elems.
    destruct_conjs.
    clear_pi_sort_eq_and_pred_rel.
    handle_per_sort_elem_irrel.
    simpl_glu_rel.
    econstructor; mauto 4.
    intros.

    assert (in_rel0 n n') as equiv_n_n'0 by intuition.
    assert (in_rel1 n n') as equiv_n_n'1 by intuition.
    assert (in_rel2 n n') as equiv_n_n'2 by intuition.
    assert (in_rel3 n n') as equiv_n_n'3 by intuition.
    assert (in_rel4 n n') as equiv_n_n'4 by intuition.
    rename equiv_n_n' into equiv_n_n'5.

    destruct_rel_mod_eval.
    simplify_evals.

    rename a1 into bn.
    rename a'1 into bn'.
    rename a0 into b'n.
    rename a'0 into b'n'.
    
    clear_pi_sort_eq_and_pred_rel.
    destruct_rel_mod_app.
    econstructor; mauto.
    + assert {{ SubT bn <: b'n' ∈ per_subtyp pred_P }} by mauto 2.
      saturate_refl_for @per_sort_elem.
      handle_per_sort_elem_irrel.
      assert (per_typ_elem pred_P (out_rel n n' equiv_n_n'0) bn bn) as equiv_bn by mauto 2.
      assert (per_typ_elem pred_P (out_rel0 n n' equiv_n_n'1) b'n' b'n') as equiv_b'n' by mauto 2.
      apply H56; mauto.
      eapply per_elem_subtyping_gen; mauto 2.
      eapply H55; mauto.

    + intros.
      assert (in_rel0 n n) as equiv_n0 by intuition.
      assert (in_rel1 n n) as equiv_n1 by intuition.
      assert (in_rel2 n n) as equiv_n2 by intuition.
      assert (in_rel3 n n) as equiv_n3 by intuition.
      assert (in_rel5 n n) as equiv_n5 by intuition.
      rename equiv_n into equiv_n4.
      
      assert (per_sort pred_P s1 a a') by mauto 3.
      assert (glu_sort_elem pred_P s1 IP IEL a') by (eapply glu_sort_elem_resp_per_sort; mauto 3).
      handle_functional_glu_sort_elem P.

      assert (IP Γ' {{{ IT[σ] }}}) by mauto 2.
      assert (IP0 Γ' {{{ IT0[σ] }}}) by mauto 2.
      eapply H35 in H15.

      assert {{ Γ' ⊢ IT[σ] ≈ IT0[σ] : Sort@s1 }} by mauto 2.
      assert (IEL Γ' {{{ IT[σ] }}} N n) by (eapply glu_sort_elem_trm_resp_typ_exp_eq; mauto 2).
      assert (exists mn : domain P, {{ $| m & n |↘ mn }} /\ OEL n equiv_n2 Γ' {{{ OT[σ,,N] }}} {{{ M[σ] N }}} mn) as [mn []] by mauto 3.
      eexists; split; mauto 4.

      destruct_rel_mod_eval.
      simplify_evals.
      rename a1 into b.
      rename a0 into b'.

      clear_pi_sort_eq_and_pred_rel.
      assert {{ SubT b <: b' ∈ per_subtyp pred_P }} by mauto 2.
      handle_per_sort_elem_irrel.
      
      assert ((s2 = s0 -> glu_sort_elem pred_P s0 (OP _ equiv_n2) (OEL _ equiv_n2) b) /\
                (pred_rel pred_P s2 s0 -> glu_sort_elem pred_P s2 (OP _ equiv_n2) (OEL _ equiv_n2) b))
        as [] by mauto 3.
      assert ((s2 = s' -> glu_sort_elem pred_P s' (OP0 _ equiv_n4) (OEL0 _ equiv_n4) b') /\
                (pred_rel pred_P s2 s' -> glu_sort_elem pred_P s2 (OP0 _ equiv_n4) (OEL0 _ equiv_n4) b'))
        as [] by mauto 3.

      clear_pi_sort_eq_and_pred_rel.
      assert (IEL0 Γ' {{{ IT0[σ] }}} N n) by intuition.
      assert (OP0 n equiv_n4 Γ' {{{ OT0[σ,,N] }}}) by intuition.
      eapply H1; mauto 2.      
      eapply glu_sort_elem_per_subtyp_typ_sorted_escape; mauto.
      eapply glu_sort_elem_trm_typ; mauto 4.

  - invert_glu_sort_elem H2.
    invert_glu_sort_elem H1.
    match_by_head (per_bot e e') ltac:(fun H => specialize (H (length Γ)) as [V []]).
    simpl in *.

    unfold neut_glu_typ_pred in *.
    simpl_glu_rel.
    handle_functional_glu_sort_elem P.
    econstructor; mauto 4.
    econstructor; mauto 4.
    intros; mauto 4.

    saturate_weakening_escape.
    assert {{ Γ ⊢w Id : Γ }} by mauto 3.
    assert {{ Γ ⊢ A[Id] ≈ V }} by mauto 3.
    assert {{ Γ ⊢ A'[Id] ≈ V }} by mauto 3.
    assert {{ Γ ⊢ A ≈ V }} by (transitivity {{{ A[Id] }}}; mauto 3).
    assert {{ Γ ⊢ A' ≈ V }} by (transitivity {{{ A'[Id] }}}; mauto 3).
    assert {{ Γ ⊢ A ≈ A' }} by mauto 3.
    assert {{ Γ' ⊢ A[σ] ≈ A'[σ] }} by mauto 3.
    mauto 3.
Qed.

Lemma glu_sort_elem_per_subtyp_trm_if {P} (pred_P : PredicativeSig P) : forall {s a a' typ_rel typ_rel' exp_rel exp_rel' Γ A A' M m},
    {{ SubT a <: a' ∈ per_subtyp pred_P }} ->
    {{ DG a ∈ glu_sort_elem pred_P s ↘ typ_rel ↘ exp_rel }} ->
    {{ DG a' ∈ glu_sort_elem pred_P s ↘ typ_rel' ↘ exp_rel' }} ->
    {{ Γ ⊢ A' ® typ_rel' }} ->
    {{ Γ ⊢ M : A ® m ∈ exp_rel }} ->
    {{ Γ ⊢ M : A' ® m ∈ exp_rel' }}.
Proof.
  intros.
  assert {{ Γ ⊢ A ® typ_rel }} by (eapply glu_sort_elem_trm_typ; mauto 2).
  assert {{ Γ ⊢ A ⊆ A' }} by (eapply glu_sort_elem_per_subtyp_typ_sorted_escape; mauto 2).
  eapply glu_sort_elem_per_subtyp_trm_conv; mauto 2.
Qed.

Lemma glu_sort_elem_resp_per_subtyp {P} (pred_P : PredicativeSig P) : forall a a' s typ_rel exp_rel,
    {{ DG a ∈ glu_sort_elem pred_P s ↘ typ_rel ↘ exp_rel }} ->
    {{ SubT a <: a' ∈ per_subtyp pred_P }} ->
    exists so' typ_rel' exp_rel',
      {{ DG a' ∈ glu_typ_elem pred_P so' ↘ typ_rel' ↘ exp_rel' }}.
Proof.
  simpl.
  intros * Hglu Hsub.
  inversion Hsub; subst.
  - repeat eexists; econstructor; mauto 2; reflexivity.
  - repeat eexists; econstructor; mauto 2; reflexivity.
  - pose proof (per_sort_glu_sort_elem pred_P s0 d{{{ Π r a'0 ρ' B' }}} ltac:(mauto 3)) as [? [?]].
    repeat eexists; econstructor; mauto 2.
  - saturate_refl_for @per_bot.
    eassert (glu_sort_elem pred_P s _ _ d{{{ ⇑ a'0 e' }}}) by (glu_sort_elem_econstructor; try reflexivity; eassumption).
    repeat eexists; econstructor; mauto 2.
Qed.

(** ** Stability of [glu_typ_elem] under subtyping *)
Lemma glu_typ_elem_resp_per_subtyp {P} (pred_P : PredicativeSig P) : forall a a' so typ_rel exp_rel,
    {{ DG a ∈ glu_typ_elem pred_P so ↘ typ_rel ↘ exp_rel }} ->
    {{ SubT a <: a' ∈ per_subtyp pred_P }} ->
    exists so' typ_rel' exp_rel',
      {{ DG a' ∈ glu_typ_elem pred_P so' ↘ typ_rel' ↘ exp_rel' }}.
Proof.
  induction 1 using glu_typ_elem_ind; intros Hsub.
  - inversion Hsub; subst.
    repeat eexists; mauto 2.
    econstructor; mauto 2; reflexivity.
  - eapply glu_sort_elem_resp_per_subtyp; mauto 2.
Qed.

Lemma glu_typ_elem_per_subtyp_trm_if {P} (pred_P : PredicativeSig P) : forall {so a a' typ_rel typ_rel' exp_rel exp_rel' Γ A A' M m},
    {{ SubT a <: a' ∈ per_subtyp pred_P }} ->
    {{ DG a ∈ glu_typ_elem pred_P so ↘ typ_rel ↘ exp_rel }} ->
    {{ DG a' ∈ glu_typ_elem pred_P so ↘ typ_rel' ↘ exp_rel' }} ->
    {{ Γ ⊢ A' ® typ_rel' }} ->
    {{ Γ ⊢ M : A ® m ∈ exp_rel }} ->
    {{ Γ ⊢ M : A' ® m ∈ exp_rel' }}.
Proof.
  intros * Hsub Hglu Hglu' ? ?.
  inversion Hglu; subst;
    inversion Hglu'; subst.
  - simpl_glu_rel.
    assert (st_subtyp s s0) as Hsub' by (inversion Hsub; mauto 2).
    split; [eassumption |].
    pose proof glu_sort_elem_cumu pred_P Hsub' ltac:(eassumption) as [? [?]].
    repeat eexists; mauto 2.
    eapply glu_sort_elem_typ_cumu; mauto 2.
  - inversion Hglu; subst.
    eapply glu_sort_elem_per_subtyp_trm_if; mauto 2.
Qed.

Lemma glu_typ_elem_per_subtyp_trm_if' {P} (pred_P : PredicativeSig P) : forall {so so' a a' typ_rel typ_rel' exp_rel exp_rel' Γ A A' M m},
    {{ Γ ⊢ A ⊆ A' }} ->
    {{ SubT a <: a' ∈ per_subtyp pred_P }} ->
    {{ DG a ∈ glu_typ_elem pred_P so ↘ typ_rel ↘ exp_rel }} ->
    {{ DG a' ∈ glu_typ_elem pred_P so' ↘ typ_rel' ↘ exp_rel' }} ->
    {{ Γ ⊢ A' ® typ_rel' }} ->
    {{ Γ ⊢ M : A ® m ∈ exp_rel }} ->
    {{ Γ ⊢ M : A' ® m ∈ exp_rel' }}.
Proof.
  intros.
  destruct so; destruct so'.
  - eapply glu_typ_elem_per_subtyp_trm_if; mauto 4.
  - inversion H1; subst.
    inversion H2; subst.
    epose proof per_subtyp_sort_inv_left pred_P H0 as [s' []]; subst.
    apply_predicate_equivalence.
    destruct H4.
    destruct_conjs.
    invert_glu_sort_elem H8.
    apply_predicate_equivalence.
    unfold top_sort_glu_typ_pred in *.
    unfold top_sort_glu_exp_pred in *.
    unfold sort_glu_exp_pred' in *.
    unfold sort_glu_typ_pred in *.
    unfold glu_sort_typ_rec in *.
    simpl_glu_rel.
    assert {{ Γ ⊢ M : Sort@s0 }} by (eapply glu_sort_elem_sort_lvl; mauto 2).
    assert {{ Γ ⊢ Sort@s0 ⊆ Sort@s' }} by mauto 2.
    assert {{ Γ ⊢ M : Sort@s' }} by mauto 2.
    assert {{ Γ ⊢ M : A' }} by mauto 3.
    epose proof glu_sort_elem_cumu pred_P H11 H7. (* H11 : st_subtyp s0 s', H7 : glu_sort_elem pred_P s0 H5 H6 m *)
    destruct_conjs.
    repeat eexists; mauto 4.
    eapply glu_sort_elem_typ_cumu; mauto 4.
  - inversion H1; subst.
    inversion H2; subst.
    epose proof per_subtyp_sort_inv_right pred_P H0 as [s' []]; subst.
    invert_glu_sort_elem H6; subst.
    apply_predicate_equivalence.
    unfold top_sort_glu_typ_pred in *.
    unfold sort_glu_exp_pred' in *.
    destruct_conjs.
    unfold glu_sort_typ_rec in *.
    destruct_conjs.
    
    simpl_glu_rel.
    econstructor; mauto 4.
    epose proof glu_sort_elem_cumu pred_P H9 H8. (* H9 : st_subtyp s' s0, H8 : glu_sort_elem pred_P s' H6 H7 m *)
    destruct_conjs.
    repeat eexists; mauto 4.
    eapply glu_sort_elem_typ_cumu; mauto 4.
  - inversion H1; subst.
    inversion H2; subst.
    eapply glu_sort_elem_per_subtyp_trm_conv; mauto 4.
Qed.
