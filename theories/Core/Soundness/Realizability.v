From Stdlib Require Import Nat.

From McPTS Require Import PtsSignature LibTactics Base.
From McPTS.Core.Syntactic Require Import Corollaries.
From McPTS.Core.Semantic Require Import Realizability.
From McPTS.Core.Soundness.LogicalRelation Require Export Core.
Import Domain_Notations.

Open Scope list_scope.

Lemma var_glu_elem_bot {P} (pred_P : PredicativeSig P) : forall a s typ_rel exp_rel Γ A,
    {{ DG a ∈ glu_sort_elem pred_P s ↘ typ_rel ↘ exp_rel }} ->
    {{ Γ ⊢ A ® typ_rel }} ->
    {{ Γ, A ⊢ #0 : A[Wk] ® !(length Γ) ∈ glu_elem_bot pred_P (so_Some s) a }}.
Proof.
  intros. saturate_glu_info.
  econstructor; mauto 3.
  - econstructor; mauto 2.
    econstructor; mauto 2.
  - econstructor; try eassumption; try reflexivity.
  - eapply glu_sort_elem_typ_monotone; mauto 3.
    assert {{ ⊢ Γ, A }} by (econstructor; mauto 2).
    eapply weakening_wk; mauto 3.
  - intros.
    progressive_inversion.
    exact (var_weaken_gen _ _ _ H2 nil _ _ eq_refl).
Qed.

#[local]
Hint Rewrite -> @wf_sub_eq_extend_compose using mauto 4 : mcpts.

Ltac raise_sorted_to_typ1 H :=
  match type of H with
  | {{ ^?Γ ⊢ ^?A : Sort@?s }} =>
      assert {{ Γ ⊢ A }} by mauto 2
  | {{ ^?Γ ⊢ ^?A ≈ ^?B : Sort@?s }} =>
      assert {{ Γ ⊢ A ≈ B }} by mauto 2
  end.

Ltac raise_sorted_to_typ :=
  (on_all_hyp: raise_sorted_to_typ1).

Theorem realize_glu_sort_elem_gen {P} {pred_P : PredicativeSig P} : forall a s typ_rel exp_rel,
    {{ DG a ∈ glu_sort_elem pred_P s ↘ typ_rel ↘ exp_rel }} ->
    (forall Γ A R,
        {{ DF a ≈ a ∈ per_sort_elem pred_P s ↘ R }} ->
        {{ Γ ⊢ A ® typ_rel }} ->
        {{ Γ ⊢ A ® glu_typ_top_of_sort pred_P s a }}) /\
      (forall Γ M A m,
          (** We repeat this to get the relation between [a] and [P]
              more easily after applying [induction 1.] *)
          {{ DG a ∈ glu_sort_elem pred_P s ↘ typ_rel ↘ exp_rel }} ->
          {{ Γ ⊢ M : A ® m ∈ glu_elem_bot pred_P (so_Some s) a }} ->
          {{ Γ ⊢ M : A ® ⇑ a m ∈ exp_rel }}) /\
      (forall Γ M A m R,
          (** We repeat this to get the relation between [a] and [P]
              more easily after applying [induction 1.] *)
          {{ DG a ∈ glu_sort_elem pred_P s ↘ typ_rel ↘ exp_rel }} ->
          {{ Γ ⊢ M : A ® m ∈ exp_rel }} ->
          {{ DF a ≈ a ∈ per_sort_elem pred_P s ↘ R }} ->
          {{ Dom m ≈ m ∈ R }} ->
          {{ Γ ⊢ M : A ® m ∈ glu_elem_top pred_P (so_Some s) a }}).
Proof.
  simpl. induction 1 using glu_sort_elem_ind.
  all:split; [| split]; intros;
    apply_equiv_left;
    gen_presups;
    try match_by_head1 (@per_sort_elem P) ltac:(fun H => pose proof (per_sort_then_per_top_typ H));
    match_by_head (@glu_elem_bot P) ltac:(fun H => destruct H as []);
    destruct_all.
  - econstructor; eauto; intros.
    raise_sorted_to_typ.
    progressive_inversion; mauto 2.
    transitivity {{{ Sort@s''[σ] }}}; mauto 3.
    enough {{ Γ' ⊢ Sort@s'' : Sort@s }} by mauto 3.
    assert {{ Γ' ⊢ Sort@s' ⊆ Sort@s }} by mauto 4.
    eapply wf_exp_conv'; mauto 3.
  - match_by_head (glu_typ_elem pred_P) ltac:(fun H => inversion H; subst).
    handle_functional_glu_sort_elem P.    
    match_by_head (@glu_sort_elem P) invert_glu_sort_elem.
    unfold sort_glu_typ_pred in *.    
    repeat split; eauto.
    repeat eexists.
    + glu_sort_elem_econstructor; eauto; reflexivity.
    + simpl. repeat split; mauto 2.
      intros.
      saturate_weakening_escape.
      assert {{ Γ' ⊢ A[σ] ≈ Sort@s'' }} by (etransitivity; mauto 3).
      enough {{ Γ' ⊢ M[σ] ≈ A' : A[σ] }} by mauto 3.
      firstorder.

  - deepexec (@glu_sort_elem_per_sort P) ltac:(fun H => pose proof H).
    unfold per_sort in *. deex.
    specialize (H _ _ _ H8) as [? []].
    econstructor; mauto 3.
    + econstructor; mauto 2.
    + apply_equiv_left; trivial.
    + intros.
      saturate_weakening_escape.
      deepexec H ltac:(fun H => destruct H).
      match_by_head @read_nf ltac:(fun H => progressive_invert H).
      assert {{ Γ' ⊢ M[σ] ≈ A0 : Sort@s'' }} by mauto 2.
      bulky_rewrite.
      
  - match_by_head (@pi_glu_typ_pred P) progressive_invert.
    handle_per_sort_elem_irrel.
    match_by_head @per_sort_elem ltac:(fun H => directed invert_per_sort_elem H).
    econstructor; eauto; intros.
    + gen_presups.
      mauto 2.
    + saturate_weakening_escape.
      assert {{ Γ ⊢w Id : Γ }} by mauto 4.
      assert {{ Γ' ⊢ IT[σ] ® IP }} by mauto 3.
      assert (IP Γ {{{ IT[Id] }}}) as HITId by mauto 3.
      bulky_rewrite_in HITId.
      assert {{ Γ ⊢ IT[Id] ≈ IT : Sort@s1 }} by mauto 3.
      match_by_head @read_typ ltac:(fun H => directed dependent destruction H).
      assert {{ Γ ⊢ IT ® glu_typ_top_of_sort pred_P s1 a }} as [] by mauto 3.
      simpl.
      assert {{ Γ' ⊢ Sort@s3 ⊆ Sort@s }} by mauto 4.
      assert {{ Γ' ⊢ A[σ] ≈ (Π r IT OT)[σ] : Sort@s }} by mauto 3.
      transitivity {{{ (Π r IT OT)[σ] }}}; mauto 3.
      assert {{ Γ' ⊢ (Π r IT OT)[σ] ≈ Π r IT[σ] OT[q σ] : Sort@s3 }} by mauto 3.
      assert {{ Γ' ⊢ (Π r IT OT)[σ] ≈ Π r IT[σ] OT[q σ] : Sort@s }} by (eapply wf_exp_eq_conv'; mauto 3).
      transitivity {{{ Π r IT[σ] OT[q σ] }}}; mauto 3.
      enough {{ Γ' ⊢ Π r IT[σ] OT[q σ] ≈ Π r A0 B' : Sort@s3 }} by mauto 3.
      apply wf_exp_eq_pi_cong'; [firstorder |].
      pose proof (var_per_elem (length Γ') H0).

      clear_pi_sort_eq_and_pred_rel.
      handle_per_sort_elem_irrel.
      destruct_rel_mod_eval.
      simplify_evals.
      clear_pi_sort_eq_and_pred_rel.      
      assert (IEL {{{ Γ', IT[σ] }}} {{{ IT[σ][Wk] }}} {{{ #0 }}} d{{{ ⇑! a (length Γ') }}}) by mauto 3 using var_glu_elem_bot.
      saturate_weakening_escape.
      assert {{ ⊢ Γ', IT[σ] }} by mauto 3.
      assert {{ Γ', IT[σ] ⊢s Wk : Γ' }} by mauto 2.
      assert {{ Γ', IT[σ] ⊢ IT[σ][Wk] ≈ IT[σ∘Wk] : Sort@s1 }} by mauto 3.
      (* by (eapply wf_exp_eq_sub_compose_sorted2; mauto). *)
      assert (IEL {{{ Γ',IT[σ] }}} {{{ IT[σ∘Wk] }}} {{{ #0 }}} d{{{ ⇑! a (length Γ') }}}) by (eapply glu_sort_elem_trm_resp_typ_exp_eq; mauto 2).
      assert {{ Γ', IT[σ] ⊢w σ∘Wk : Γ }} by mauto 4.

      assert (in_rel d{{{ ⇑! a (length Γ') }}} d{{{ ⇑! a (length Γ') }}}) by intuition.
      specialize (H1 d{{{ ⇑! a (length Γ') }}} ltac:(eassumption) b ltac:(eassumption)).
      specialize (H2 d{{{ ⇑! a (length Γ') }}} ltac:(eassumption) b ltac:(eassumption)) as [? []].
      
      specialize (H15 {{{ Γ', IT[σ] }}} {{{ σ∘Wk }}} _ _ ltac:(mauto) ltac:(eassumption) ltac:(intuition)).
      specialize (H2 _ _ _ H0 H15) as [].
      etransitivity; [| eapply H42]; mauto 3.
      
  - match_by_head (@glu_typ_elem) ltac:(fun H => directed inversion H; subst).
    handle_functional_glu_sort_elem P.
    apply_equiv_left.
    invert_glu_rel1.
    econstructor; try eapply per_bot_then_per_elem; eauto.

    intros.
    saturate_weakening_escape.
    saturate_glu_info.
    match_by_head1 (@per_sort_elem P) invert_per_sort_elem.
    clear_pi_sort_eq_and_pred_rel.
    handle_per_sort_elem_irrel.
    assert (in_rel0 n n) by intuition.
    destruct_rel_mod_eval.
    simplify_evals.
    rename a0 into b.
    clear_pi_sort_eq_and_pred_rel.
    eexists; repeat split; mauto 3.
    eapply H2; eauto.
    assert (HAs3: {{ Γ ⊢ A : Sort@s }}) by (gen_presup H6; mauto 2). (* H6 : {{ Γ ⊢ A ≈ Π r IT OT : Sort@s }} *)
    assert {{ Γ' ⊢ M[σ] : A[σ] }} by mauto 3.
    bulky_rewrite_in H26. (* H26 : {{ Γ' ⊢ M[σ] : A[σ] }} *)
    unshelve (invert_glu_sort_elem H19); try eassumption. (* H19 : glu_sort_elem pred_P s (pi_glu_typ_pred r sub_s3_s in_rel IP IEL OP) ... *)
    assert (glu_sort_elem pred_P s2 (OP n equiv_n) (OEL n equiv_n) b) by mauto 2.
    assert (glu_sort_elem pred_P s2 (x n H0) (x0 n H0) b) by mauto 2.
    handle_functional_glu_sort_elem P.
    unshelve (econstructor; mauto 3); shelve_unifiable.
    + assert {{ Γ ⊢ M : Π r IT OT }} by mauto 3.
      assert {{ Γ' ⊢ M[σ] : (Π r IT OT)[σ] }} by mauto 4.
      assert {{ Γ' ⊢ M[σ] : Π r IT[σ] OT[q σ] }} by mauto 3.
      assert {{ Γ' ⊢ M[σ] N : OT[q σ][Id,,N] }} by mauto 3.
      assert {{ Γ' ⊢ M[σ] N : OT[σ,,N] }} by mauto 3.
      trivial.
    + econstructor; mauto 2.
    + eapply H33; mauto 2. (* H33 : OP n equiv_n <∙> x n H0 *)
    + mauto using domain_app_per.
    + intros.
      saturate_weakening_escape.
      progressive_invert H35. (* H35 : {{ Rne m ⇓ a n in length Γ'0 ↘ M' }} *)
      
      destruct (H15 _ _ _ _ _ ltac:(eassumption) ltac:(eassumption) ltac:(eassumption) H0).
      handle_functional_glu_sort_elem P. 

      assert {{ Γ'0 ⊢ OT[σ∘σ0,,N[σ0]] ≈ OT[σ,,N][σ0] : Sort@s2 }} by (transitivity {{{ OT[(σ,,N)∘σ0] }}}; mauto 5).
      enough {{ Γ'0 ⊢ (M[σ] N)[σ0] ≈ ^ n{{{ M0 N0 }}} : OT[σ∘σ0,,N[σ0]] }} by mauto.

      etransitivity.
      * assert {{ Γ'0 ⊢ OT[σ∘σ0,,N[σ0]] ≈ OT[q σ][σ0,,N[σ0]] }} as -> by (eapply sub_decompose_q_typ; mauto 4).       
        eapply wf_exp_eq_app_sub with (A := {{{ IT[σ] }}}) ; mauto 3.
      * simpl.
        assert {{ Γ'0 ⊢ N[σ0] : IT[σ∘σ0] }}.
        {
          assert {{ Γ'0 ⊢ IT[σ∘σ0] ≈ IT[σ][σ0] }} as ->; mauto 3.
          econstructor; mauto 3.
        }
        
        rewrite <- @wf_sub_eq_q_sigma_id_extend; mauto 4.
        assert {{ Γ'0 ⊢ OT[q (σ∘σ0)][(Id,,N[σ0])] ≈ OT[q (σ∘σ0)∘(Id,,N[σ0])] : Sort@s2 }}.
        {
          symmetry.
          assert {{ Γ'0 ⊢ IT[σ][σ0][Id] ≈ IT[σ][σ0] : Sort@s1 }} by mauto 4.
          assert {{ Γ'0 ⊢ N[σ0] : IT[σ][σ0] }} by mauto 4.
          assert {{ Γ'0 ⊢ N[σ0] : IT[σ][σ0][Id] }} by mauto 3.
          assert {{ Γ'0 ⊢s Id,,N[σ0] : Γ'0, IT[σ][σ0] }} by mauto 5.
          assert {{ Γ'0 ⊢s σ∘σ0 : Γ }} by mauto 2.
          assert {{ Γ'0, IT[σ∘σ0] ⊢s q (σ∘σ0) : Γ, IT }} by mauto 4.
          assert {{ Γ'0 ⊢ IT[σ∘σ0] ≈ IT[σ][σ0] : Sort@s1 }} by mauto 3.
          assert {{ ⊢ Γ'0 }} by mauto 2.
          assert {{ ⊢ Γ'0, IT[σ][σ0] ≈ Γ'0, IT[σ∘σ0] }} by mauto 5.
          assert {{ Γ'0 ⊢s Id,,N[σ0] : Γ'0, IT[σ∘σ0] }} by mauto 4.
          eapply wf_exp_eq_sub_compose_sorted1; mauto 2.
        }

        eapply wf_exp_eq_conv'; mauto 3.
        eapply wf_exp_eq_app_cong'.
        -- (* H17 : forall (Γ' : list (exp P)) (σ : sub P) (M' : ne P),
              {{ Γ' ⊢w σ : Γ }} -> {{ Rne m in length Γ' ↘ M' }} -> {{ Γ' ⊢ M[σ] ≈ M' : A[σ] }} *)
           specialize (H17 _ {{{σ ∘ σ0}}} _ ltac:(mauto 3) ltac:(eassumption)).
           bulky_rewrite_in H17.
           transitivity {{{ M[σ∘σ0] }}}; mauto 3.
           assert {{ Γ'0 ⊢ (Π r IT OT)[σ∘σ0] ≈ Π r IT[σ∘σ0] OT[q (σ∘σ0)] : Sort@s3 }} as <- by mauto 3.
           symmetry.
           eapply wf_exp_eq_sub_compose; mauto 3.
        -- assert (wf_typ_eq Γ'0 {{{ IT[σ][σ0] }}} {{{ IT[σ∘σ0] }}}) by mauto.
           eapply wf_exp_eq_conv'; mauto 3.

  - handle_functional_glu_sort_elem P.
    handle_per_sort_elem_irrel.
    pose proof H8 as HperPi.
    invert_per_sort_elem H8.
    
    econstructor; mauto 3.
    + invert_glu_rel1. trivial.
    + econstructor; mauto 2.
    + eapply glu_sort_elem_trm_typ; eauto.
    + intros.
      saturate_weakening_escape.
      assert {{ Γ' ⊢s σ : Γ }} by mauto 2.
      invert_glu_rel1. clear_dups.
      match_by_head @read_nf ltac:(fun H => progressive_invert H).

      assert {{ Γ ⊢w Id : Γ }} by mauto 3.
      assert (IP Γ {{{ IT[Id] }}}) by mauto 3.
      assert {{ Γ ⊢ IT[Id] ≈ IT : Sort@s1 }} by mauto 3.
      bulky_rewrite_in H27. (* H27 : {{ Γ ⊢ IT[Id] ≈ IT : Sort@s1 }} *)
      
      destruct (H11 _ _ _ ltac:(eassumption) ltac:(eassumption)) as [].
      assert {{ Γ' ⊢ IT[σ] ® IP }} by mauto 3.
      specialize (H30 _ _ _ H19 H9).
      autorewrite with mcpts in H30.
      assert {{ Γ' ⊢ A[σ] ≈ (Π r IT OT)[σ] : Sort@s }} as -> by mauto 3.
      rewrite -> H10 in *.      
      assert {{ Γ, IT ⊢ OT : Sort@s2 }} by mauto 3.
      
      assert {{ Γ' ⊢ (Π r IT OT)[σ] ≈ Π r IT[σ] OT[q σ] : Sort@s }} by (econstructor; mauto 3).
      assert {{ Γ' ⊢ M[σ] : (Π r IT OT)[σ] }} by mauto 4.
      autorewrite with mcpts in H34.
      rewrite -> H33.
      rewrite @wf_exp_eq_pi_eta' with (M := {{{ M[σ] }}}); [| trivial].
      cbn [nf_to_exp].

      pose proof (var_per_elem (length Γ') H0).
      assert (per_sort_elem pred_P s1 in_rel0 a a) by (destruct_conjs; pose proof ord_ru_pi_sub pred_P r sub_s3_s as [[] ?]; subst; mauto 2).
      handle_per_sort_elem_irrel.
      assert (in_rel d{{{ ⇑! a (length Γ') }}} d{{{ ⇑! a (length Γ') }}}) by intuition.
      destruct_rel_mod_eval.
      simplify_evals.
      
      destruct (H2 _ ltac:(eassumption) _ ltac:(eassumption)) as [? []].
      specialize (H12 _ _ _ _ ltac:(trivial) (var_glu_elem_bot _ _ _ _ _ _ _ H H31)).
      assert {{ Γ', IT[σ] ⊢ IT[σ∘Wk] ≈ IT[σ][Wk] : Sort@s1 }} by (eapply wf_exp_eq_sub_compose_sorted1; mauto 4).
      rewrite <- H43 in H12.
      
      specialize (H17 {{{ Γ', IT[σ] }}} {{{ σ∘Wk }}} _ _ ltac:(mauto) ltac:(eassumption) ltac:(eassumption)) as [? []].
      apply_equiv_left.
      destruct_rel_mod_app.
      simplify_evals.
      deepexec H1 ltac:(fun H => pose proof H).

      assert (per_sort_elem pred_P s2 (out_rel d{{{ ⇑! a (length Γ') }}} d{{{ ⇑! a (length Γ') }}} H35) b b) by (pose proof ord_ru_pi_sub pred_P r sub_s3_s as [? []]; subst; mauto 2).
      specialize (H42 _ _ _ _ _ ltac:(eassumption) ltac:(eassumption) ltac:(eassumption) ltac:(eassumption)) as [].
      specialize (H50 _ {{{Id}}} _ ltac:(mauto 3) ltac:(eassumption)).
      do 2 (rewrite wf_exp_eq_sub_id in H50; mauto 3).
      eapply wf_exp_eq_fn_cong'; mauto 3.
      * etransitivity; [|eassumption].
        simpl.
        assert {{ Γ', IT[σ] ⊢s σ∘Wk : Γ }} by mauto 4.
        assert {{ Γ', IT[σ] ⊢ #0 : IT[σ∘Wk] }} by (rewrite -> @wf_exp_eq_sub_compose_sorted1; mauto 3).
        rewrite <- @wf_sub_eq_q_sigma_id_extend; mauto 4.
        assert {{ Γ', IT[σ] ⊢ OT[q (σ∘Wk)∘(Id,,#0)] ≈ OT[q (σ∘Wk)][Id,,#0] : Sort@s2 }} as -> by (eapply wf_exp_eq_sub_compose_sorted1; mauto 3).
        eapply wf_exp_eq_app_cong'; [| mauto 3].
        symmetry.
        rewrite <- wf_exp_eq_pi_sub; mauto 4.
        eapply wf_exp_eq_sub_compose; mauto 3.
             
      * match_by_head (@glu_typ_elem) ltac:(fun H => directed inversion H; subst).
        handle_functional_glu_sort_elem P.
        assert {{ Γ', IT[σ] ⊢w Id : Γ', IT[σ] }} by mauto 3.
        assert {{ Γ', IT[σ] ⊢ OT[σ∘Wk,,#0] ® glu_typ_top_of_sort pred_P s2 b }}  as [] by mauto 3.
        assert ({{ Γ', IT[σ] ⊢ OT[σ∘Wk,,#0][Id] ≈ B' : Sort@s2 }}) by mauto 4.
        mauto 4.
      
  - econstructor; eauto; intros.
    progressive_inversion.
    transitivity {{{ ℕ[σ] }}}; mauto 3.
    assert {{ ⊢ Γ' }} by mauto 3.
    assert {{ Γ' ⊢ Sort@s' ⊆ Sort@s }} by mauto 3.
    enough {{ Γ' ⊢ ℕ[σ] ≈ ℕ : Sort@s' }} by (eapply wf_exp_eq_conv; mauto 3).
    mauto 3.
    
  - match_by_head (@glu_typ_elem) ltac:(fun H => directed inversion H; subst).
    handle_functional_glu_sort_elem P.
    match_by_head (@glu_sort_elem P) invert_glu_sort_elem.
    apply_equiv_left.
    repeat split; eauto.
    econstructor; trivial.

    intros.
    saturate_weakening_escape.
    assert {{ Γ' ⊢ A[σ] ≈ ℕ[σ] : Sort@s }} by mauto 3.
    assert {{ Γ' ⊢ A[σ] ≈ ℕ[σ] }} by mauto 2.
    rewrite <- wf_exp_eq_nat_sub; try eassumption.
    mauto 3.

  - econstructor; mauto 3.
    + bulky_rewrite. mauto 3.
    + econstructor; mauto 2.
    + apply_equiv_left. trivial.
    + intros.
      saturate_weakening_escape.
      bulky_rewrite.
      mauto using glu_nat_readback.

  - econstructor; eauto.
    intros.
    progressive_inversion.
    firstorder.
    
  - match_by_head (@glu_typ_elem) ltac:(fun H => directed inversion H; subst).
    handle_functional_glu_sort_elem P.
    apply_equiv_left.
    econstructor; eauto.
  - handle_functional_glu_sort_elem P.
    invert_glu_rel1.
    econstructor; eauto.
    + econstructor; mauto 2.
    + intros i. destruct (H3 i) as [? []].
      mauto.
    + intros.
      progressive_inversion.
      specialize (H3 (length Γ')) as [? []].
      firstorder.
Qed.

Corollary realize_glu_sort_typ_top {P} (pred_P : PredicativeSig P) : forall a s typ_rel exp_rel,
    {{ DG a ∈ glu_sort_elem pred_P s ↘ typ_rel ↘ exp_rel }} ->
    forall Γ A,
      {{ Γ ⊢ A ® typ_rel }} ->
      {{ Γ ⊢ A ® glu_typ_top_of_sort pred_P s a }}.
Proof.
  intros.
  pose proof H.
  eapply glu_sort_elem_per_sort in H.
  simpl in *. destruct_all.
  eapply realize_glu_sort_elem_gen; eauto.
Qed.

Corollary realize_glu_sort_elem_bot {P} (pred_P : PredicativeSig P) : forall a s typ_rel exp_rel,
    {{ DG a ∈ glu_sort_elem pred_P s ↘ typ_rel ↘ exp_rel }} ->
    forall Γ A M m,
      {{ Γ ⊢ M : A ® m ∈ glu_elem_bot pred_P (so_Some s) a }} ->
      {{ Γ ⊢ M : A ® ⇑ a m ∈ exp_rel }}.
Proof.
  intros.
  eapply realize_glu_sort_elem_gen; eauto.
Qed.

Corollary realize_glu_sort_elem_top {P} (pred_P : PredicativeSig P) : forall a s typ_rel exp_rel,
    {{ DG a ∈ glu_sort_elem pred_P s ↘ typ_rel ↘ exp_rel }} ->
    forall Γ A M m,
      {{ Γ ⊢ M : A ® m ∈ exp_rel }} ->
      {{ Γ ⊢ M : A ® m ∈ glu_elem_top pred_P (so_Some s) a }}.
Proof.
  intros.
  pose proof H.
  eapply glu_sort_elem_per_sort in H.
  simpl in *. destruct_all.
  eapply realize_glu_sort_elem_gen; eauto.
  eapply glu_sort_elem_per_elem; eauto.
Qed.

#[export]
Hint Resolve realize_glu_sort_typ_top realize_glu_sort_elem_top : mcpts.

Corollary var0_glu_elem {P} (pred_P : PredicativeSig P) : forall {s a typ_rel exp_rel Γ A},
    {{ DG a ∈ glu_sort_elem pred_P s ↘ typ_rel ↘ exp_rel }} ->
    {{ Γ ⊢ A ® typ_rel }} ->
    {{ Γ, A ⊢ #0 : A[Wk] ® ⇑! a (length Γ) ∈ exp_rel }}.
Proof.
  intros.
  eapply realize_glu_sort_elem_bot; mauto 4.
  eauto using var_glu_elem_bot.
Qed.


(** Realizability for unsorted gluing model *)
Theorem realize_glu_typ_elem_gen {P} {pred_P : PredicativeSig P} : forall a so typ_rel exp_rel,
    {{ DG a ∈ glu_typ_elem pred_P so ↘ typ_rel ↘ exp_rel }} ->
    (forall Γ A R,
        {{ DF a ≈ a ∈ per_typ_elem pred_P ↘ R }} ->
        {{ Γ ⊢ A ® typ_rel }} ->
        {{ Γ ⊢ A ® glu_typ_top pred_P a }}) /\
      (forall Γ M A m,
          (** We repeat this to get the relation between [a] and [P]
              more easily after applying [induction 1.] *)
          {{ DG a ∈ glu_typ_elem pred_P so ↘ typ_rel ↘ exp_rel }} ->
          {{ Γ ⊢ M : A ® m ∈ glu_elem_bot pred_P so a }} ->
          {{ Γ ⊢ M : A ® ⇑ a m ∈ exp_rel }}) /\
      (forall Γ M A m R,
          (** We repeat this to get the relation between [a] and [P]
              more easily after applying [induction 1.] *)
          {{ DG a ∈ glu_typ_elem pred_P so ↘ typ_rel ↘ exp_rel }} ->
          {{ Γ ⊢ M : A ® m ∈ exp_rel }} ->
          {{ DF a ≈ a ∈ per_typ_elem pred_P ↘ R }} ->
          {{ Dom m ≈ m ∈ R }} ->
          {{ Γ ⊢ M : A ® m ∈ glu_elem_top pred_P so a }}).
Proof.
  inversion 1; subst.
  - repeat split; intros.
    + simpl_glu_rel; eassumption.
    + econstructor; mauto 2.
    + simpl_glu_rel.
      match_by_head (@read_typ) ltac:(fun H => inversion_clear H).
      transitivity {{{ Sort@s[σ] }}}; mauto 3.
    + match_by_head (@glu_elem_bot) ltac:(fun H => inversion_clear H).
      match_by_head (@glu_typ_elem) ltac:(fun H => invert_glu_typ_elem H).      
      handle_functional_glu_sort_elem P.
      inversion H.
      on_all_hyp: ltac:(fun H => match type of H with
                              | d{{{ Sort@?s }}} = d{{{ Sort@?s' }}} => inversion H; subst
                              end).
      rename s2 into s.
      simpl_glu_rel.
      simpl in *.
      split; [eassumption|].
      do 2 eexists; split.
      * glu_sort_elem_econstructor; mauto 2; reflexivity.
      * simpl.
        split; [subst; mauto 2|].
        intros.
        assert {{ Γ' ⊢ A[σ] ≈ Sort@s[σ] }} by mauto 3.
        assert {{ Γ' ⊢ A[σ] ≈ Sort@s }} by mauto 4.
        enough {{ Γ' ⊢ M[σ] ≈ A' : A[σ] }}; mauto 2.
    + match_by_head (@glu_typ_elem) ltac:(fun H => invert_glu_typ_elem H).
      simpl_glu_rel.
      on_all_hyp: ltac:(fun H => match type of H with
                              | d{{{ Sort@?s }}} = d{{{ Sort@?s' }}} => inversion H; subst
                              end).
      rename s1 into s.
      assert {{ Γ ⊢ M ® glu_typ_top_of_sort pred_P s m }} as [] by mauto 3.
      econstructor.
      * mauto 3.
      * econstructor; mauto 2.
      * simpl_glu_rel.
        eassumption.
      * mauto 2.
      * intros.
        match_by_head (@read_nf) ltac:(fun H => inversion_clear H).
        assert {{ Γ' ⊢ A[σ] ≈ Sort@s[σ] }} by mauto 3.
        assert {{ Γ' ⊢ A[σ] ≈ Sort@s }} as -> by mauto 4.
        mauto 3.

  - assert (glu_sort_elem pred_P s typ_rel exp_rel a) as Hglu by eassumption.
    eapply realize_glu_sort_elem_gen in Hglu.
    destruct_conjs.
    repeat split; intros; mauto 3.
    + enough (glu_typ_top pred_P a Γ A) as HA by (destruct HA; eassumption).
      enough (glu_typ_top_of_sort pred_P s a Γ A) by (eapply glu_typ_top_of_sort_implies_glu_typ_top; mauto 2).
      assert (per_sort pred_P s a a) as [] by mauto 2.
      mauto 3.
    + enough (glu_typ_top pred_P a Γ A) as HA by (destruct HA; mauto 2).
      enough (glu_typ_top_of_sort pred_P s a Γ A) by (eapply glu_typ_top_of_sort_implies_glu_typ_top; mauto 2).
      mauto 2.
Qed.


Corollary realize_glu_typ_typ_top {P} (pred_P : PredicativeSig P) : forall a so typ_rel exp_rel,
    {{ DG a ∈ glu_typ_elem pred_P so ↘ typ_rel ↘ exp_rel }} ->
    forall Γ A,
      {{ Γ ⊢ A ® typ_rel }} ->
      {{ Γ ⊢ A ® glu_typ_top pred_P a }}.
Proof.
  intros.
  pose proof H.
  eapply glu_typ_elem_per_typ in H.
  simpl in *. destruct_all.
  eapply realize_glu_typ_elem_gen; eauto.
Qed.

Corollary realize_glu_typ_elem_bot {P} (pred_P : PredicativeSig P) : forall a so typ_rel exp_rel,
    {{ DG a ∈ glu_typ_elem pred_P so ↘ typ_rel ↘ exp_rel }} ->
    forall Γ A M m,
      {{ Γ ⊢ M : A ® m ∈ glu_elem_bot pred_P so a }} ->
      {{ Γ ⊢ M : A ® ⇑ a m ∈ exp_rel }}.
Proof.
  intros.
  eapply realize_glu_typ_elem_gen; eauto.
Qed.

Corollary realize_glu_typ_elem_top {P} (pred_P : PredicativeSig P) : forall a so typ_rel exp_rel,
    {{ DG a ∈ glu_typ_elem pred_P so ↘ typ_rel ↘ exp_rel }} ->
    forall Γ A M m,
      {{ Γ ⊢ M : A ® m ∈ exp_rel }} ->
      {{ Γ ⊢ M : A ® m ∈ glu_elem_top pred_P so a }}.
Proof.
  intros.
  pose proof H.
  eapply glu_typ_elem_per_typ in H.
  simpl in *. destruct_all.
  eapply realize_glu_typ_elem_gen; eauto.
  eapply glu_typ_elem_per_elem; eauto.
Qed.

#[export]
Hint Resolve realize_glu_typ_typ_top realize_glu_typ_elem_top : mcpts.

Lemma var_glu_typ_elem_bot {P} (pred_P : PredicativeSig P) : forall a typ_rel exp_rel Γ A,
    {{ DG a ∈ glu_typ_elem pred_P so_None ↘ typ_rel ↘ exp_rel }} ->
    {{ Γ ⊢ A ® typ_rel }} ->
    {{ Γ, A ⊢ #0 : A[Wk] ® !(length Γ) ∈ glu_elem_bot pred_P so_None a }}.
Proof.
  intros.
  saturate_glu_info.
  econstructor; mauto 4.
  - eapply glu_typ_elem_typ_monotone; mauto 3.
    assert {{ ⊢ Γ, A }} by mauto 4.
    eapply weakening_wk; mauto 3.
  - intros.
    progressive_inversion.
    exact (var_weaken_gen _ _ _ H2 nil _ _ eq_refl).
Qed.

Corollary var0_glu_typ_elem {P} (pred_P : PredicativeSig P) : forall {a typ_rel exp_rel Γ A},
    {{ DG a ∈ glu_typ_elem pred_P so_None ↘ typ_rel ↘ exp_rel }} ->
    {{ Γ ⊢ A ® typ_rel }} ->
    {{ Γ, A ⊢ #0 : A[Wk] ® ⇑! a (length Γ) ∈ exp_rel }}.
Proof.
  intros.
  eapply realize_glu_typ_elem_bot; mauto 4.
  eauto using var_glu_typ_elem_bot.
Qed.
