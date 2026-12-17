From Stdlib Require Import Equivalence Morphisms Morphisms_Prop Morphisms_Relations Relation_Definitions RelationClasses.

From McPTS Require Import PtsSignature LibTactics Base.
From McPTS.Core.Completeness Require Import FundamentalTheorem.
From McPTS.Core.Semantic Require Import Realizability.
From McPTS.Core.Soundness Require Export Realizability.
Import Domain_Notations.

(** ** Optimized constructors for glu_rel_typ *)
Lemma mk_glu_rel_typ_with_sub' {P} (pred_P : PredicativeSig P) : forall {s Γ' A σ ρ a},
    {{ ⟦ A ⟧ ρ ↘ a }} ->
    (exists typ_rel exp_rel, {{ DG a ∈ glu_sort_elem pred_P s ↘ typ_rel ↘ exp_rel }}) ->
    (forall typ_rel exp_rel, {{ DG a ∈ glu_sort_elem pred_P s ↘ typ_rel ↘ exp_rel }} -> {{ Γ' ⊢ A[σ] ® typ_rel }}) ->
    glu_rel_typ_with_sub pred_P (so_Some s) Γ' A σ ρ.
Proof.
  intros * ? [? []] HEl.
  econstructor; mauto.
  - econstructor; mauto.
  - eapply HEl; mauto.
Qed.

#[export]
Hint Resolve mk_glu_rel_typ_with_sub' : mcpts.

Lemma mk_glu_rel_typ_with_sub'' {P} (pred_P : PredicativeSig P) : forall {s Γ' A σ ρ a},
    {{ ⟦ A ⟧ ρ ↘ a }} ->
    {{ Dom a ≈ a ∈ per_sort pred_P s }} ->
    (forall typ_rel exp_rel, {{ DG a ∈ glu_sort_elem pred_P s ↘ typ_rel ↘ exp_rel }} -> {{ Γ' ⊢ A[σ] ® typ_rel }}) ->
    glu_rel_typ_with_sub pred_P (so_Some s) Γ' A σ ρ.
Proof.
  intros * ? [] ?.
  assert (exists typ_rel exp_rel, {{ DG a ∈ glu_sort_elem pred_P s ↘ typ_rel ↘ exp_rel }}) as [? []] by mauto.
  eapply mk_glu_rel_typ_with_sub'; mauto.
Qed.

#[export]
Hint Resolve mk_glu_rel_typ_with_sub'' : mcpts.

(** ** Optimized constructors for glu_rel_exp *)
Lemma mk_glu_rel_exp_with_sub' {P} (pred_P : PredicativeSig P) : forall {s Γ' A M σ ρ a m},
    {{ ⟦ A ⟧ ρ ↘ a }} ->
    {{ ⟦ M ⟧ ρ ↘ m }} ->
    (exists typ_rel exp_rel, {{ DG a ∈ glu_sort_elem pred_P s ↘ typ_rel ↘ exp_rel }}) ->
    (forall typ_rel exp_rel, {{ DG a ∈ glu_sort_elem pred_P s ↘ typ_rel ↘ exp_rel }} -> {{ Γ' ⊢ M[σ] : A[σ] ® m ∈ exp_rel }}) ->
    glu_rel_exp_with_sub pred_P (so_Some s) Γ' M A σ ρ.
Proof.
  intros * ? ? [? []] HEl.
  econstructor; mauto.
  - econstructor; mauto.
  - eapply HEl; mauto.
Qed.

#[export]
Hint Resolve mk_glu_rel_exp_with_sub' : mcpts.

Lemma mk_glu_rel_exp_with_sub'' {P} (pred_P : PredicativeSig P) : forall {s Γ' A M σ ρ a m},
    {{ ⟦ A ⟧ ρ ↘ a }} ->
    {{ ⟦ M ⟧ ρ ↘ m }} ->
    {{ Dom a ≈ a ∈ per_sort pred_P s }} ->
    (forall typ_rel exp_rel, {{ DG a ∈ glu_sort_elem pred_P s ↘ typ_rel ↘ exp_rel }} -> {{ Γ' ⊢ M[σ] : A[σ] ® m ∈ exp_rel }}) ->
    glu_rel_exp_with_sub pred_P (so_Some s) Γ' M A σ ρ.
Proof.
  intros * ? ? [] ?.
  assert (exists typ_rel exp_rel, {{ DG a ∈ glu_sort_elem pred_P s ↘ typ_rel ↘ exp_rel }}) as [? []] by mauto.
  eapply mk_glu_rel_exp_with_sub'; mauto.
Qed.

#[export]
Hint Resolve mk_glu_rel_exp_with_sub'' : mcpts.


(** ** Conversions between expression relation and type relation *)
Lemma glu_rel_exp_with_sub_implies_glu_rel_exp_with_sub_typ {P} (pred_P : PredicativeSig P) : forall {s s' Γ' A M σ Γ ρ},
    Ax_typ P s s' ->
    {{ Γ' ⊢s σ : Γ }} ->
    glu_rel_exp_with_sub pred_P (so_Some s) Γ' M A σ ρ ->
    glu_rel_exp_with_sub pred_P (so_Some s') Γ' A {{{ Sort@s }}} σ ρ.
Proof.
  intros * ? ? [].
  inversion H3; subst.
  econstructor; mauto.
  - econstructor; mauto.
  - assert {{ Γ' ⊢ A[σ] : Sort@s }} by mauto 3 using glu_sort_elem_trm_sort_lvl.
    assert {{ Γ' ⊢ Sort@s : Sort@s' }} by mauto 3.
    assert {{ Γ ⊢ Sort@s : Sort@s' }} by mauto 3.
    assert {{ Γ' ⊢ Sort@s[σ] ≈ Sort@s : Sort@s' }} by mauto 2.
    repeat split; try do 2 eexists; mauto 3.
    split; mauto 4.
    eapply glu_sort_elem_trm_typ; mauto 3.
Qed.

#[export]
Hint Resolve glu_rel_exp_with_sub_implies_glu_rel_exp_with_sub_typ : mcpts.

Lemma glu_rel_exp_with_sub_of_sort_implies_glu_rel_typ_with_sub {P} (pred_P : PredicativeSig P) : forall {so Γ A s σ ρ},
  glu_rel_exp_with_sub pred_P so Γ A {{{ Sort@s }}} σ ρ ->
  glu_rel_typ_with_sub pred_P (so_Some s) Γ A σ ρ.
Proof.
  intros * [].
  simplify_evals.
  inversion H1; subst.
  - simpl_glu_rel.
    econstructor; mauto 2.
    econstructor; mauto 2.
  - match_by_head1 (@glu_sort_elem P) invert_glu_sort_elem.
    apply_predicate_equivalence.
    unfold sort_glu_exp_pred' in *.
    unfold glu_sort_typ_rec in *.
    destruct_conjs.
    econstructor; mauto 3.
    econstructor; mauto 3.
Qed.

#[export]
Hint Resolve glu_rel_exp_with_sub_of_sort_implies_glu_rel_typ_with_sub : mcpts.

Lemma glu_rel_typ_with_sub_implies_glu_rel_exp_with_sub {P} (pred_P : PredicativeSig P) : forall {Γ' A s s' σ Γ ρ},
    Ax_typ P s s' ->
    {{ Γ' ⊢s σ : Γ }} ->
    glu_rel_typ_with_sub pred_P (so_Some s) Γ' A σ ρ ->
    glu_rel_exp_with_sub pred_P (so_Some s') Γ' A {{{ Sort@s }}} σ ρ.
Proof.
  intros * ? ? [].
  inversion H2; subst.
  simplify_evals.
  econstructor; mauto;
    [econstructor; mauto |].
  assert {{ Γ' ⊢ A[σ] : Sort@s }} by mauto 4 using glu_sort_elem_sort_lvl.
  repeat split; try do 2 eexists; mauto 3.
  assert {{ Γ ⊢ Sort@s : Sort@s' }} by mauto 3.
  assert {{ Γ' ⊢ Sort@s : Sort@s' }} by mauto 3.
  mauto 2.
Qed.

#[export]
Hint Resolve glu_rel_typ_with_sub_implies_glu_rel_exp_with_sub : mcpts.

(** ** Tactics to destruct glu_rel_* under common assumptions *)
Ltac destruct_glu_rel_by_assumption sub_glu_rel H :=
  repeat
    match goal with
    | H' : {{ ^?Γ' ⊢s ^?σ ® ^?ρ ∈ ?sub_glu_rel0 }} |- _ =>
        unify sub_glu_rel0 sub_glu_rel;
        destruct (H _ _ _ H') as [];
        destruct_conjs;
        mark_with H' 1
    end;
  unmark_all_with 1.

Ltac destruct_glu_rel_exp_with_sub :=
  repeat
    match goal with
    | H : (forall Γ' σ ρ, {{ Γ' ⊢s σ ® ρ ∈ ?sub_glu_rel }} -> glu_rel_exp_with_sub _ _ _ _ _ _ _) |- _ =>
        destruct_glu_rel_by_assumption sub_glu_rel H; fail_if_dup; mark H
    | H : glu_rel_exp_with_sub _ _ _ _ _ _ _ |- _ =>
        dependent destruction H
    end;
  unmark_all.

Ltac destruct_glu_rel_sub_with_sub :=
  repeat
    match goal with
    | H : (forall Γ' σ ρ, {{ Γ' ⊢s σ ® ρ ∈ ?sub_glu_rel }} -> glu_rel_sub_with_sub _ _ _ _ _ _) |- _ =>
        destruct_glu_rel_by_assumption sub_glu_rel H; fail_if_dup; mark H
    | H : glu_rel_sub_with_sub _ _ _ _ _ _ |- _ =>
        dependent destruction H
    end;
  unmark_all.

Ltac destruct_glu_rel_typ_with_sub :=
  repeat
    match goal with
    | H : (forall Γ' σ ρ, {{ Γ' ⊢s σ ® ρ ∈ ?sub_glu_rel }} -> glu_rel_typ_with_sub _ _ _ _ _ _) |- _ =>
        destruct_glu_rel_by_assumption sub_glu_rel H; fail_if_dup; mark H
    | H : glu_rel_typ_with_sub _ _ _ _ _ _ |- _ =>
        dependent destruction H
    end;
  unmark_all.
