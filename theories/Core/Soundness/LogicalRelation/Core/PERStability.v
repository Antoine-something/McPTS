From Stdlib Require Import Equivalence Morphisms Morphisms_Prop Morphisms_Relations Relation_Definitions RelationClasses.

From McPTS Require Import PtsSignature LibTactics Base.
From McPTS.Core.Syntactic Require Import Corollaries.
From McPTS.Core.Semantic Require Import PER.
From McPTS.Core.Soundness.LogicalRelation Require Import Definitions.
From McPTS.Core.Soundness.LogicalRelation.Core Require Import Tactics BasicRewrite NatLemmas SortConstructor PEREscape Functionality Inversion.
From McPTS.Core.Syntactic.Weakening Require Export Lemmas.
Import Domain_Notations.

(** * Stability of gluing model under PER equivalence *)

#[local]
Ltac resp_per_IH :=
  match_by_head1 glu_sort_elem
    ltac:(fun H =>
            match goal with
            | H' : _ |- _ => eapply H' in H
            end);
  eauto; intuition.

(** ** Stability of glu_sort_elem under per_sort_elem *)
(** This is the main lemma, it asserts that not only is glu_sort_elem respects PER equivalence, but the output gluing relation for expressions also respect the output PERs *)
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

Corollary glu_sort_elem_resp_per_sort {P} (pred_P : PredicativeSig P) : forall s a a' typ_rel exp_rel,
    {{ Dom a ≈ a' ∈ per_sort pred_P s }} ->
    {{ DG a ∈ glu_sort_elem pred_P s ↘ typ_rel ↘ exp_rel }} ->
    {{ DG a' ∈ glu_sort_elem pred_P s ↘ typ_rel ↘ exp_rel }}.
Proof.
  intros * [? H] ?.
  eapply glu_sort_elem_resp_per_sort_elem in H; eauto.
  intuition.
Qed.

Corollary glu_sort_elem_resp_per_elem {P} (pred_P : PredicativeSig P) : forall s a a' R typ_rel exp_rel Γ M A m m',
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

(** ** Stability of glu_sort_elem under per_typ_elem *)
Lemma glu_sort_elem_resp_per_typ_elem {P} (pred_P : PredicativeSig P) : forall s a a' R,
    {{ DF a ≈ a' ∈ per_typ_elem pred_P ↘ R }} ->
    forall typ_rel exp_rel,
    {{ DG a ∈ glu_sort_elem pred_P s ↘ typ_rel ↘ exp_rel }} ->
    {{ DG a' ∈ glu_sort_elem pred_P s ↘ typ_rel ↘ exp_rel }} /\
      (forall Γ M A m m',
          {{ Γ ⊢ M : A ® m ∈ exp_rel }} ->
          {{ Dom m ≈ m' ∈ R }} ->
          {{ Γ ⊢ M : A ® m' ∈ exp_rel }}).
Proof.
  intros.
  assert {{ Dom a ≈ a ∈ per_sort pred_P s }} as [R'] by mauto 2.
  assert {{ DF a ≈ a' ∈ per_sort_elem pred_P s ↘ R }} by mauto 2.
  eapply glu_sort_elem_resp_per_sort_elem; mauto 2.
Qed.

Corollary glu_sort_elem_resp_per_typ {P} (pred_P : PredicativeSig P) : forall s a a' typ_rel exp_rel,
    {{ Dom a ≈ a' ∈ per_typ pred_P }} ->
    {{ DG a ∈ glu_sort_elem pred_P s ↘ typ_rel ↘ exp_rel }} ->
    {{ DG a' ∈ glu_sort_elem pred_P s ↘ typ_rel ↘ exp_rel }}.
Proof.
  intros * [? H] ?.
  eapply glu_sort_elem_resp_per_typ_elem in H; eauto.
  intuition.
Qed.

Corollary glu_sort_elem_resp_per_typ_elem_out {P} (pred_P : PredicativeSig P) : forall s a a' R typ_rel exp_rel Γ M A m m',
    {{ DF a ≈ a' ∈ per_typ_elem pred_P ↘ R }} ->
    {{ DG a ∈ glu_sort_elem pred_P s ↘ typ_rel ↘ exp_rel }} ->
    {{ Γ ⊢ M : A ® m ∈ exp_rel }} ->
    {{ Dom m ≈ m' ∈ R }} ->
    {{ Γ ⊢ M : A ® m' ∈ exp_rel }}.
Proof.
  intros * H ?.
  eapply glu_sort_elem_resp_per_typ_elem in H; eauto.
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

Add Parametric Morphism {P} (pred_P : PredicativeSig P) s : (glu_sort_elem pred_P s)
    with signature glu_typ_pred_equivalence P ==> glu_exp_pred_equivalence P ==> per_typ pred_P ==> iff as glu_sort_elem_per_typ_morphism_iff.
Proof with mautosolve.
  intros typ_rel typ_rel' HPP' exp_rel exp_rel' HElEl' a a' Haa'.
  rewrite HPP', HElEl'.
  split; intros; eapply glu_sort_elem_resp_per_typ; mauto.
  symmetry; eassumption.
Qed.

Add Parametric Morphism {P} (pred_P : PredicativeSig P) s R : (glu_sort_elem pred_P s)
    with signature glu_typ_pred_equivalence P ==> glu_exp_pred_equivalence P ==> per_typ_elem pred_P R ==> iff as glu_sort_elem_per_typ_morphism_iff'.
Proof with mautosolve.
  intros typ_rel typ_rel' HPP' exp_rel exp_rel' HElEl' **.
  rewrite HPP', HElEl'.
  split; intros; eapply glu_sort_elem_resp_per_typ; mauto.
  symmetry; mauto.
Qed.


(** ** Stability of glu_typ_elem under per_typ_elem *)
Lemma glu_typ_elem_resp_per_typ_elem {P} (pred_P : PredicativeSig P) : forall so a a' R,
    {{ DF a ≈ a' ∈ per_typ_elem pred_P ↘ R }} ->
    forall typ_rel exp_rel,
    {{ DG a ∈ glu_typ_elem pred_P so ↘ typ_rel ↘ exp_rel }} ->
    {{ DG a' ∈ glu_typ_elem pred_P so ↘ typ_rel ↘ exp_rel }} /\
      (forall Γ M A m m',
          {{ Γ ⊢ M : A ® m ∈ exp_rel }} ->
          {{ Dom m ≈ m' ∈ R }} ->
          {{ Γ ⊢ M : A ® m' ∈ exp_rel }}).
Proof.
  intros [] * Hper * Hglu;
    invert_glu_typ_elem Hglu; subst.
  - invert_per_typ_elem_sort Hper.
    
    split; [econstructor; mauto 2 |].
    intros.
    simpl_glu_rel.
    split; [eassumption|].
    do 2 eexists; split; mauto 2.
    eapply glu_sort_elem_resp_per_sort; mauto 2.
    eexists; eassumption.
  - split; [econstructor; mauto 2 |].
    + eapply glu_sort_elem_resp_per_sort; mauto 2.
      assert (per_sort pred_P s a a) as [R'] by mauto 2.
      assert (per_sort_elem pred_P s R a a') by mauto 2.
      eexists; eassumption.
    + intros.
      eapply glu_sort_elem_resp_per_typ_elem_out; mauto 2.
Qed.

Corollary glu_typ_elem_resp_per_typ {P} (pred_P : PredicativeSig P) : forall so a a' typ_rel exp_rel,
    {{ Dom a ≈ a' ∈ per_typ pred_P }} ->
    {{ DG a ∈ glu_typ_elem pred_P so ↘ typ_rel ↘ exp_rel }} ->
    {{ DG a' ∈ glu_typ_elem pred_P so ↘ typ_rel ↘ exp_rel }}.
Proof.
  intros * [? H] ?.
  eapply glu_typ_elem_resp_per_typ_elem in H; eauto.
  intuition.
Qed.

Corollary glu_typ_elem_resp_per_typ_elem_out {P} (pred_P : PredicativeSig P) : forall so a a' R typ_rel exp_rel Γ M A m m',
    {{ DF a ≈ a' ∈ per_typ_elem pred_P ↘ R }} ->
    {{ DG a ∈ glu_typ_elem pred_P so ↘ typ_rel ↘ exp_rel }} ->
    {{ Γ ⊢ M : A ® m ∈ exp_rel }} ->
    {{ Dom m ≈ m' ∈ R }} ->
    {{ Γ ⊢ M : A ® m' ∈ exp_rel }}.
Proof.
  intros * H ?.
  eapply glu_typ_elem_resp_per_typ_elem in H; eauto.
  intuition.
Qed.

(** *** Morphism instances for [glu_typ_elem] *)
(* This could probably be done in SortConstructor, but it is useful to have 'invert_glu-typ_elem', which comes later *)
Add Parametric Morphism {P} (pred_P : PredicativeSig P) so : (glu_typ_elem pred_P so)
    with signature glu_typ_pred_equivalence P ==> glu_exp_pred_equivalence P ==> eq ==> iff as simple_glu_typ_elem_morphism_iff.
Proof with mautosolve.
  destruct so.
  - intros typ_rel typ_rel' ? exp_rel exp_rel' ? a.
    split; intro Horig;
      invert_glu_typ_elem Horig;
      subst.
    + econstructor; mauto 2.
      * etransitivity; [symmetry |]; try eassumption.
      * etransitivity; [symmetry |]; try eassumption.
    + econstructor; mauto 2.
      * etransitivity; try eassumption.
      * etransitivity; try eassumption.
  - intros typ_rel typ_rel' ? exp_rel exp_rel' ? a.
    split; intro Horig;
      invert_glu_typ_elem Horig;
      subst.
    + econstructor.
      rewrite <- H; rewrite <- H0; eassumption.
    + econstructor.
      rewrite H; rewrite H0; eassumption.
Qed.  
  
Add Parametric Morphism {P} (pred_P : PredicativeSig P) so : (glu_typ_elem pred_P so)
    with signature glu_typ_pred_equivalence P ==> glu_exp_pred_equivalence P ==> per_typ pred_P ==> iff as glu_typ_elem_per_typ_morphism_iff.
Proof with mautosolve.
  intros typ_rel typ_rel' HPP' exp_rel exp_rel' HElEl' a a' Haa'.
  rewrite HPP', HElEl'.
  split; intros; eapply glu_typ_elem_resp_per_typ; mauto.
  symmetry; eassumption.
Qed.

Add Parametric Morphism {P} (pred_P : PredicativeSig P) so R : (glu_typ_elem pred_P so)
    with signature glu_typ_pred_equivalence P ==> glu_exp_pred_equivalence P ==> per_typ_elem pred_P R ==> iff as glu_typ_elem_per_typ_morphism_iff'.
Proof with mautosolve.
  intros typ_rel typ_rel' HPP' exp_rel exp_rel' HElEl' **.
  rewrite HPP', HElEl'.
  split; intros; eapply glu_typ_elem_resp_per_typ; mauto.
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
  | H : glu_sort_elem ?pred_P ?s ?typ_rel ?exp_rel ?a,
      H1 : per_typ_elem ?pred_P _ ?a ?a' |- _ =>
      assert (glu_sort_elem pred_P s typ_rel exp_rel a') by (rewrite <- H1; eassumption);
      fail_if_dup
  | H : glu_sort_elem ?pred_P ?s ?typ_rel ?exp_rel ?a',
      H1 : per_typ_elem ?pred_P _ ?a ?a' |- _ =>
      assert (glu_sort_elem pred_P s typ_rel exp_rel a) by (rewrite H1; eassumption);
      fail_if_dup
  | H : glu_typ_elem ?pred_P ?so ?typ_rel ?exp_rel ?a,
      H1 : per_typ_elem ?pred_P _ ?a ?a' |- _ =>
      assert (glu_typ_elem pred_P so typ_rel exp_rel a') by (rewrite <- H1; eassumption);
      fail_if_dup
  | H : glu_typ_elem ?pred_P ?so ?typ_rel ?exp_rel ?a',
      H1 : per_typ_elem ?pred_P _ ?a ?a' |- _ =>
      assert (glu_typ_elem pred_P so typ_rel exp_rel a) by (rewrite H1; eassumption);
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


(** ** Corollaries: Functionality holds under PER equivalence *)
Lemma glu_sort_elem_per_sort_typ_iff {P} (pred_P : PredicativeSig P) : forall {s a a' typ_rel typ_rel' exp_rel exp_rel'},
    {{ Dom a ≈ a' ∈ per_sort pred_P s }} ->
    {{ DG a ∈ glu_sort_elem pred_P s ↘ typ_rel ↘ exp_rel }} ->
    {{ DG a' ∈ glu_sort_elem pred_P s ↘ typ_rel' ↘ exp_rel' }} ->
    (typ_rel <∙> typ_rel') /\ (exp_rel <∙> exp_rel').
Proof.
  intros * Hper **.
  eapply functional_glu_sort_elem;
    [eassumption | rewrite Hper];
    eassumption.
Qed.


Lemma glu_sort_elem_per_typ_iff {P} (pred_P : PredicativeSig P) : forall {s a a' typ_rel typ_rel' exp_rel exp_rel'},
    {{ Dom a ≈ a' ∈ per_typ pred_P }} ->
    {{ DG a ∈ glu_sort_elem pred_P s ↘ typ_rel ↘ exp_rel }} ->
    {{ DG a' ∈ glu_sort_elem pred_P s ↘ typ_rel' ↘ exp_rel' }} ->
    (typ_rel <∙> typ_rel') /\ (exp_rel <∙> exp_rel').
Proof.
  intros * [R Hper] **.
  saturate_glu_by_per.
  handle_functional_glu_sort_elem P.
  split; reflexivity.
Qed.

Lemma glu_typ_elem_per_typ_iff {P} (pred_P : PredicativeSig P) : forall {so a a' typ_rel typ_rel' exp_rel exp_rel'},
    {{ Dom a ≈ a' ∈ per_typ pred_P  }} ->
    {{ DG a ∈ glu_typ_elem pred_P so ↘ typ_rel ↘ exp_rel }} ->
    {{ DG a' ∈ glu_typ_elem pred_P so ↘ typ_rel' ↘ exp_rel' }} ->
    (typ_rel <∙> typ_rel') /\ (exp_rel <∙> exp_rel').
Proof.
  intros * [R Hper] **.
  saturate_glu_by_per.
  handle_functional_glu_typ_elem P.
  split; reflexivity.
Qed.

