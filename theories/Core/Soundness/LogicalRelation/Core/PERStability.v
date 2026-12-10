From Coq Require Import Equivalence Morphisms Morphisms_Prop Morphisms_Relations Relation_Definitions RelationClasses.

From McPTS Require Import PtsSignature LibTactics Base.
From McPTS.Core.Syntactic Require Import Corollaries.
From McPTS.Core.Soundness.LogicalRelation Require Import Definitions.
From McPTS.Core.Soundness.LogicalRelation.Core Require Import Tactics BasicRewrite NatLemmas SortConstructor Functionality Inversion.
From McPTS.Core.Syntactic.Weakening Require Export Lemmas.
Import Domain_Notations.

#[local]
Ltac resp_per_IH :=
  match_by_head1 glu_sort_elem
    ltac:(fun H =>
            match goal with
            | H' : _ |- _ => eapply H' in H
            end);
  eauto; intuition.


Lemma glu_sort_elem_resp_per_sort_elem {P} (pred_P : PredicativeSig P) : forall s a a' R,
    {{ DF a ≈ a' ∈ per_sort_elem pred_P s ↘ R }} ->
    forall typ_rel exp_rel,
    {{ DG a ∈ glu_sort_elem pred_P s ↘ typ_rel ↘ exp_rel }} ->
    {{ DG a' ∈ glu_sort_elem pred_P s ↘ typ_rel ↘ exp_rel }} /\
      (forall Γ M A m m',
          {{ Γ ⊢ M : A ® m ∈ exp_rel }} ->
          {{ Dom m ≈ m' ∈ R }} ->
          {{ Γ ⊢ M : A ® m' ∈ exp_rel }}).
Proof.
  simpl.
  intros * Hper * Horig.
  pose proof Hper.
  gen typ_rel exp_rel.

  induction Hper using per_sort_elem_ind; intros; subst;
    saturate_refl_for (@per_sort_elem P);
    (unshelve invert_glu_sort_elem Horig; try eassumption; shelve_unifiable);
    split;
    try glu_sort_elem_econstructor;
    try eassumption; mauto 3;
    intros;
    handle_per_sort_elem_irrel;
    handle_functional_glu_sort_elem P;
    simpl in *;
    destruct_all;
    mauto 3.
  
  
  - repeat split; eauto.
    unfold glu_sort_typ_rec in *.
    destruct_conjs.
    do 2 eexists; split; mauto.
    resp_per_IH.
  - rename x into IP, x0 into IEL.
    resp_per_IH.
    subst.
    mauto.
  - invert_per_sort_elem H.
    clear_pi_sort_eq_and_pred_rel.
    handle_per_sort_elem_irrel.
    assert (equiv0_c : in_rel0 c c) by intuition.
    destruct_rel_mod_eval.
    handle_per_sort_elem_irrel.
    rename x into IP, x0 into IEL, x1 into OP, x2 into OEL.
    enough (glu_sort_elem pred_P s_out (OP c equiv_c) (OEL c equiv_c) b) by (split; intros; subst; eassumption).
    clear_pi_sort_eq_and_pred_rel.
    assert (glu_sort_elem pred_P s_out (OP c equiv_c) (OEL c equiv_c) a0) by mauto 2.
    resp_per_IH.
    
  - reflexivity. 
  - simpl_glu_rel.
    invert_per_sort_elem H10. (* H10 : per_sort_elem pred_P s_elem (...) Π r a ρ B *)
    econstructor; mauto 3.
    + intros.
      assert (in_rel n n) as equiv_n_n by (transitivity n'; [| symmetry]; eassumption).
      assert (in_rel n' n') as equiv_n'_n' by (transitivity n; [symmetry |]; eassumption).
      assert (in_rel n' n) as equiv_n'_n by intuition.

      destruct_rel_mod_eval.
      destruct_rel_mod_app.
      simplify_evals.

      handle_per_sort_elem_irrel.
      apply_relation_equivalence.
      
      econstructor; mauto 2.
      
      transitivity fa1.
      * symmetry; eassumption.
      * eapply H34; (* H34 : out_rel n n' equiv_n_n' <~> out_rel n n equiv_n_n *)
          eassumption.        
        
    + resp_per_IH.
      destruct_rel_mod_eval.
      handle_per_sort_elem_irrel.
      assert (glu_sort_elem pred_P s_out (x1 n equiv_n) (x2 n equiv_n) a0) by mauto 3.
      assert ((glu_sort_elem pred_P s_out (x1 n equiv_n) (x2 n equiv_n) a'0) /\ (forall Γ M A m m', x2 n equiv_n Γ A M m -> out_rel n n equiv_n m m' -> x2 n equiv_n Γ A M m')) as [] by mauto 2.
      assert (exists mn, {{ $| m & n |↘ mn }} /\ x2 n equiv_n Γ' {{{ OT[σ,,N] }}} {{{ M[σ] N }}} mn) as [? []] by mauto 2.
      destruct_rel_mod_app.
      simplify_evals.
      eauto.

  - apply neut_glu_typ_pred_morphism_glu_typ_pred_equivalence.
    eassumption.
  - apply neut_glu_exp_pred_morphism_glu_exp_pred_equivalence.
    eassumption.
  - simpl_glu_rel.
    match_by_head (@per_ne) ltac:(fun H => progressive_invert H).
    econstructor; unfold neut_glu_typ_pred; mauto 3.
    intros.
    match_by_head (@per_bot) ltac:(fun H => specialize (H (length Γ'))).
    destruct_all.
    functional_read_rewrite_clear.
    mauto.
Qed.

Lemma glu_sort_elem_resp_per_sort {P} (pred_P : PredicativeSig P) : forall s a a' typ_rel exp_rel,
    {{ Dom a ≈ a' ∈ per_sort pred_P s }} ->
    {{ DG a ∈ glu_sort_elem pred_P s ↘ typ_rel ↘ exp_rel }} ->
    {{ DG a' ∈ glu_sort_elem pred_P s ↘ typ_rel ↘ exp_rel }}.
Proof.
  intros * [? H] ?.
  eapply glu_sort_elem_resp_per_sort_elem in H; eauto.
  intuition.
Qed.

Lemma glu_sort_elem_resp_per_elem {P} (pred_P : PredicativeSig P) : forall s a a' R typ_rel exp_rel Γ M A m m',
    {{ DF a ≈ a' ∈ per_sort_elem pred_P s ↘ R }} ->
    {{ DG a ∈ glu_sort_elem pred_P s ↘ typ_rel ↘ exp_rel }} ->
    {{ Γ ⊢ M : A ® m ∈ exp_rel }} ->
    {{ Dom m ≈ m' ∈ R }} ->
    {{ Γ ⊢ M : A ® m' ∈ exp_rel }}.
Proof.
  intros * H ?.
  eapply glu_sort_elem_resp_per_sort_elem in H; eauto.
  intuition.
Qed.

(** *** Morphism instances for [glu_sort_elem] *)
Add Parametric Morphism {P} (pred_P : PredicativeSig P) s : (glu_sort_elem pred_P s)
    with signature glu_typ_pred_equivalence P ==> glu_exp_pred_equivalence P ==> per_sort pred_P s ==> iff as glu_sort_elem_morphism_iff.
Proof with mautosolve.
  intros typ_rel typ_rel' HPP' exp_rel exp_rel' HElEl' a a' Haa'.
  rewrite HPP', HElEl'.
  split; intros; eapply glu_sort_elem_resp_per_sort; mauto.
  symmetry; eassumption.
Qed.

Add Parametric Morphism {P} (pred_P : PredicativeSig P) s R : (glu_sort_elem pred_P s)
    with signature glu_typ_pred_equivalence P ==> glu_exp_pred_equivalence P ==> per_sort_elem pred_P s R ==> iff as glu_sort_elem_morphism_iff'.
Proof with mautosolve.
  intros typ_rel typ_rel' HPP' exp_rel exp_rel' HElEl' **.
  rewrite HPP', HElEl'.
  split; intros; eapply glu_sort_elem_resp_per_sort; mauto.
  symmetry; mauto.
Qed.

Ltac saturate_glu_by_per1 :=
  match goal with
  | H : glu_sort_elem ?pred_P ?s ?typ_rel ?exp_rel ?a,
      H1 : per_sort_elem ?pred_P ?s _ ?a ?a' |- _ =>
      assert (glu_sort_elem pred_P s typ_rel exp_rel a') by (rewrite <- H1; eassumption);
      fail_if_dup
  | H : glu_sort_elem ?pred_P ?s ?typ_rel ?exp_rel ?a',
      H1 : per_sort_elem ?pred_P ?s _ ?a ?a' |- _ =>
      assert (glu_sort_elem pred_P s typ_rel exp_rel a) by (rewrite H1; eassumption);
      fail_if_dup
  end.

Ltac saturate_glu_by_per :=
  clear_dups;
  repeat saturate_glu_by_per1.



Lemma per_sort_glu_sort_elem {P} (pred_P : PredicativeSig P) : forall s a,
    {{ Dom a ≈ a ∈ per_sort pred_P s }} ->
    exists typ_rel exp_rel, {{ DG a ∈ glu_sort_elem pred_P s ↘ typ_rel ↘ exp_rel }}.
Proof.
  simpl.
  intros * [? Hper].
  induction Hper using per_sort_elem_ind; intros;
    try solve [do 2 eexists; unshelve (glu_sort_elem_econstructor; try reflexivity; subst; trivial)].

  - destruct_conjs.
    do 2 eexists.
    subst.
    glu_sort_elem_econstructor; try (eassumption + reflexivity).
  
  - destruct_conjs.
    do 2 eexists.
    unshelve glu_sort_elem_econstructor; only 1: eassumption; shelve_unifiable; try (eassumption + reflexivity).
    + saturate_refl; split; intros; subst; eassumption.
    + transitivity a; [symmetry|]; eassumption.
    + instantiate (1 := fun (c : domain P) (equiv_c : in_rel c c) Γ A M m =>
                          forall b OP OEL,
                            {{ ⟦ B' ⟧ ρ' ↦ c ↘ b }} ->
                            glu_sort_elem pred_P s_out OP OEL b ->
                            {{ Γ ⊢ M : A ® m ∈ OEL }}).
      instantiate (1 := fun (c : domain P) (equiv_c : in_rel c c) Γ A =>
                          forall b OP OEL,
                            {{ ⟦ B' ⟧ ρ' ↦ c ↘ b }} ->
                            glu_sort_elem pred_P s_out OP OEL b ->
                            {{ Γ ⊢ A ® OP }}).

      intros.
      (on_all_hyp: destruct_rel_by_assumption in_rel).
      handle_per_sort_elem_irrel.
      split; intros; subst;
        rewrite simple_glu_sort_elem_morphism_iff; try (eassumption + reflexivity);
        split; intros; handle_functional_glu_sort_elem P; intuition.

    + enough {{ DF Π r a ρ B ≈ Π r a' ρ' B' ∈ per_sort_elem pred_P s_elem ↘ elem_rel }} by (etransitivity; [symmetry |]; eassumption).
      per_sort_elem_econstructor; mauto.
      intros.
      (on_all_hyp: destruct_rel_by_assumption in_rel).
      econstructor; mauto.
    
  - saturate_refl.
    do 2 eexists.
    unshelve glu_sort_elem_econstructor; [| eassumption | | |]; eauto; reflexivity.

  - saturate_refl.
    do 2 eexists.
    glu_sort_elem_econstructor; eauto; reflexivity.
Qed.

#[export]
Hint Resolve per_sort_glu_sort_elem : mcpts.

Corollary per_sort_elem_glu_sort_elem {P} (pred_P : PredicativeSig P) : forall s a R,
    {{ DF a ≈ a ∈ per_sort_elem pred_P s ↘ R }} ->
    exists typ_rel exp_rel, {{ DG a ∈ glu_sort_elem pred_P s ↘ typ_rel ↘ exp_rel }}.
Proof.
  intros.
  apply per_sort_glu_sort_elem; mauto.
Qed.

#[export]
Hint Resolve per_sort_elem_glu_sort_elem : mcpts.
