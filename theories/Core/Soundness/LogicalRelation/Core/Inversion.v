From Stdlib Require Import Equivalence Morphisms Morphisms_Prop Morphisms_Relations Relation_Definitions RelationClasses.

From McPTS Require Import PtsSignature LibTactics Base.
From McPTS.Core.Syntactic Require Import Corollaries.
From McPTS.Core.Soundness.LogicalRelation Require Import Definitions.
From McPTS.Core.Soundness.LogicalRelation.Core Require Import Tactics BasicRewrite NatLemmas SortConstructor Functionality.
From McPTS.Core.Syntactic.Weakening Require Export Lemmas.
Import Domain_Notations.


Lemma glu_sort_elem_pi_clean_inversion1 {P} (pred_P : PredicativeSig P) : forall {s1 s2 s3 s a ρ B in_rel typ_rel exp_rel} {r : Ru_pi P s1 s2 s3} (sub_s3_s : st_subtyp s3 s),
  {{ DF a ≈ a ∈ per_sort_elem pred_P s1 ↘ in_rel }} ->
  {{ DG Π r a ρ B ∈ glu_sort_elem pred_P s ↘ typ_rel ↘ exp_rel }} ->
  exists IP IEl (OP : forall c (equiv_c_c : {{ Dom c ≈ c ∈ in_rel }}), glu_typ_pred P)
     (OEl : forall c (equiv_c_c : {{ Dom c ≈ c ∈ in_rel }}), glu_exp_pred P) elem_rel,
      {{ DG a ∈ glu_sort_elem pred_P s1 ↘ IP ↘ IEl }} /\
        (forall c (equiv_c : {{ Dom c ≈ c ∈ in_rel }}) b,
            {{ ⟦ B ⟧ ρ ↦ c ↘ b }} ->
            {{ DG b ∈ glu_sort_elem pred_P s2 ↘ OP c equiv_c ↘ OEl c equiv_c }}) /\
        {{ DF Π r a ρ B ≈ Π r a ρ B ∈ per_sort_elem pred_P s ↘ elem_rel }} /\
        (typ_rel <∙> pi_glu_typ_pred r sub_s3_s in_rel IP IEl OP) /\
        (exp_rel <∙> pi_glu_exp_pred r sub_s3_s in_rel IP IEl elem_rel OEl).
Proof.
  intros *.
  simpl.
  intros Hinper Hglu.
  basic_invert_glu_sort_elem Hglu.
  handle_per_sort_elem_irrel.
  handle_functional_glu_sort_elem P.
  clear_pi_sort_eq_and_pred_rel.
  do 5 eexists; repeat split; try eassumption.
  1: instantiate (1 := fun c equiv_c Γ A M m => forall (b : domain P) Pb Elb,
                           {{ ⟦ B ⟧ ρ ↦ c ↘ b }} ->
                           {{ DG b ∈ glu_sort_elem pred_P s2 ↘ Pb ↘ Elb }} ->
                           {{ Γ ⊢ M : A ® m ∈ Elb }}).
  1: instantiate (1 := fun c equiv_c Γ A => forall (b : domain P) Pb Elb,
                           {{ ⟦ B ⟧ ρ ↦ c ↘ b }} ->
                           {{ DG b ∈ glu_sort_elem pred_P s2 ↘ Pb ↘ Elb }} ->
                           {{ Γ ⊢ A ® Pb }}).
  2-5: intros []; econstructor; mauto.
  all: intros.  
  - assert {{ Dom c ≈ c ∈ in_rel0 }} as equiv0_c by intuition.
    pose proof (H0 _ equiv0_c _ ltac:(eassumption)).
    clear_pi_sort_eq_and_pred_rel.
    assert {{ DG b ∈ glu_sort_elem pred_P s2 ↘ OP c equiv0_c ↘ OEL c equiv0_c }} by mauto 2.
    apply -> simple_glu_sort_elem_morphism_iff; [| reflexivity | |]; [eauto | |].
    + intros ? ? ? ?.
      split; intros; handle_functional_glu_sort_elem P; intuition.
    + intros ? ?.
      split; [intros; handle_functional_glu_sort_elem P |]; intuition.
  - assert {{ Dom m ≈ m ∈ in_rel0 }} as equiv0_m by intuition.
    pose proof (H0 _ equiv0_m _ ltac:(eassumption)).
    clear_pi_sort_eq_and_pred_rel.
    assert {{ DG b ∈ glu_sort_elem pred_P s2 ↘ OP m equiv0_m ↘ OEL m equiv0_m }} by mauto 2.
    handle_functional_glu_sort_elem P.
    intuition.
  - match_by_head (@per_sort_elem P) ltac:(fun H => directed invert_per_sort_elem H).
    clear_pi_sort_eq_and_pred_rel.
    handle_per_sort_elem_irrel.
    rename equiv_m into equiv0_m.
    assert (equiv1_m : in_rel1 m m) by intuition.
    destruct_rel_mod_eval.
    functional_eval_rewrite_clear.
    pose proof (H0 _ ltac:(eassumption) _ ltac:(eassumption)).
    clear_pi_sort_eq_and_pred_rel.
    assert (glu_sort_elem pred_P s2 (OP m equiv0_m) (OEL m equiv0_m) a0) by mauto 2.
    intuition.

  - assert {{ Dom n ≈ n ∈ in_rel0 }} as equiv0_n by intuition.
    assert (exists mn : domain P, {{ $| m & n |↘ mn }} /\ {{ Γ' ⊢ M[σ] N : OT[σ,,N] ® mn ∈ OEL n equiv0_n }}) by mauto 3.
    destruct_conjs.
    eexists.
    split; mauto 2.
    intros.
    pose proof (H0 _ ltac:(eassumption) _ ltac:(eassumption)).
    clear_pi_sort_eq_and_pred_rel.
    assert (glu_sort_elem pred_P s2 (OP n equiv0_n) (OEL n equiv0_n) b) by mauto 2.
    handle_functional_glu_sort_elem P.
    eassumption.

  - assert (exists mn : domain P,
               {{ $| m & n |↘ mn }} /\
                 (forall (b : domain P) (Pb : glu_typ_pred P) (Elb : glu_exp_pred P),
                     {{ ⟦ B ⟧ ρ ↦ n ↘ b }} ->
                     {{ DG b ∈ glu_sort_elem pred_P s2 ↘ Pb ↘ Elb }} ->
                     {{ Γ' ⊢ M[σ] N : OT[σ,,N] ® mn ∈ Elb }})) by intuition.
    destruct_conjs.
    match_by_head (@per_sort_elem P) ltac:(fun H => directed invert_per_sort_elem H).
    handle_per_sort_elem_irrel.
    clear_pi_sort_eq_and_pred_rel.
    handle_per_sort_elem_irrel.
    assert (equiv1_n : in_rel1 n n) by intuition.    
    destruct_rel_mod_eval.
    functional_eval_rewrite_clear.
    pose proof (H0 _ equiv_n _ ltac:(eassumption)).
    clear_pi_sort_eq_and_pred_rel.
    assert (glu_sort_elem pred_P s2 (OP n equiv_n) (OEL n equiv_n) a0) by mauto 2.
    eexists; intuition.
Qed.

Lemma glu_sort_elem_pi_clean_inversion2 {P} (pred_P : PredicativeSig P) : forall {s1 s2 s3 s a ρ B in_rel IP IEl typ_rel exp_rel} {r : Ru_pi P s1 s2 s3} (sub_s3_s : st_subtyp s3 s),
  {{ DF a ≈ a ∈ per_sort_elem pred_P s1 ↘ in_rel }} ->
  {{ DG a ∈ glu_sort_elem pred_P s1 ↘ IP ↘ IEl }} ->
  {{ DG Π r a ρ B ∈ glu_sort_elem pred_P s ↘ typ_rel ↘ exp_rel }} ->
  exists (OP : forall c (equiv_c_c : {{ Dom c ≈ c ∈ in_rel }}), glu_typ_pred P)
     (OEl : forall c (equiv_c_c : {{ Dom c ≈ c ∈ in_rel }}), glu_exp_pred P) elem_rel,
    (forall c (equiv_c : {{ Dom c ≈ c ∈ in_rel }}) b,
        {{ ⟦ B ⟧ ρ ↦ c ↘ b }} ->
        {{ DG b ∈ glu_sort_elem pred_P s2 ↘ OP c equiv_c ↘ OEl c equiv_c }}) /\
      {{ DF Π r a ρ B ≈ Π r a ρ B ∈ per_sort_elem pred_P s ↘ elem_rel }} /\
      (typ_rel <∙> pi_glu_typ_pred r sub_s3_s in_rel IP IEl OP) /\
      (exp_rel <∙> pi_glu_exp_pred r sub_s3_s in_rel IP IEl elem_rel OEl).
Proof.
  intros *.
  simpl.
  intros Hinper Hinglu Hglu.
  unshelve eapply (glu_sort_elem_pi_clean_inversion1 pred_P sub_s3_s _) in Hglu;
    shelve_unifiable; [eassumption |];
    destruct Hglu as [? [? [? [? [? [? [? [? []]]]]]]]].
  handle_functional_glu_sort_elem P.
  do 3 eexists.
  repeat split; try eassumption;
    intros []; econstructor; mauto.
Qed.

Ltac invert_glu_sort_elem H :=
  (unshelve eapply (glu_sort_elem_pi_clean_inversion2 _ _ _ _) in H; shelve_unifiable; [eassumption | eassumption |];
   destruct H as [? [? [? [? [? []]]]]])
  + (unshelve eapply (glu_sort_elem_pi_clean_inversion1 _ _ _) in H; shelve_unifiable; [eassumption |];
   destruct H as [? [? [? [? [? [? [? [? []]]]]]]]])
  + basic_invert_glu_sort_elem H.

(** ** Inversion for glu_typ_elem *)
Lemma glu_typ_elem_none_inversion {P} (pred_P : PredicativeSig P) : forall a typ_rel exp_rel,
    {{ DG a ∈ glu_typ_elem pred_P so_None ↘ typ_rel ↘ exp_rel }} ->
    exists s,
      (a = d{{{ Sort@s }}}) /\
        (typ_rel <∙> top_sort_glu_typ_pred pred_P s) /\
        (exp_rel <∙> top_sort_glu_exp_pred pred_P s).
Proof.
  inversion 1; subst.
  eexists; do 2 split; mauto 2.
Qed.

Lemma glu_typ_elem_some_inversion {P} (pred_P : PredicativeSig P) : forall s a typ_rel exp_rel,
    {{ DG a ∈ glu_typ_elem pred_P (so_Some s) ↘ typ_rel ↘ exp_rel }} ->
    {{ DG a ∈ glu_sort_elem pred_P s ↘ typ_rel ↘ exp_rel }}.
Proof.
  inversion 1; subst; mauto 2.
Qed.

Ltac invert_glu_typ_elem H :=
  match type of H with
  | {{ DG ^?a ∈ glu_typ_elem ?pred_P so_None ↘ ?typ_rel ↘ ?exp_rel }} =>
      eapply (glu_typ_elem_none_inversion pred_P a typ_rel exp_rel) in H;
      deex_in H;
      destruct_conjs
  | {{ DG ^?a ∈ glu_typ_elem ?pred_P (so_Some ?s) ↘ ?typ_rel ↘ ?exp_rel }} =>
      eapply (glu_typ_elem_some_inversion pred_P s a typ_rel exp_rel) in H
  end.

(** ** Helpful corollary when dealing with pi *)
Lemma glu_typ_elem_exp_rel_glu_sort_elem_typ_rel {P} (pred_P : PredicativeSig P) : forall {so s typ_rel exp_rel IP IEL Γ K A a},
    glu_typ_elem pred_P so typ_rel exp_rel d{{{ Sort @ s }}} ->
    glu_sort_elem pred_P s IP IEL a ->
    exp_rel Γ K A a ->
    IP Γ A.
Proof.
  intros.
  dependent destruction H.
  - simpl_glu_rel.
    handle_functional_glu_sort_elem P.
    eassumption.
  - invert_glu_sort_elem H.
    simpl_glu_rel.
    unfold glu_sort_typ_rec in *.
    deex.
    destruct_conjs.
    handle_functional_glu_sort_elem P.
    eassumption.
Qed.
