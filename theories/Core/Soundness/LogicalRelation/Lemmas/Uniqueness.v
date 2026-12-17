From Stdlib Require Import Equivalence Morphisms Morphisms_Prop Morphisms_Relations Relation_Definitions RelationClasses.

From McPTS Require Import PtsSignature LibTactics Base.
From McPTS.Core.Completeness Require Import FundamentalTheorem.
From McPTS.Core.Semantic Require Import Realizability.
From McPTS.Core.Soundness Require Export Realizability.
Import Domain_Notations.

(** * Uniqueness of related objects *)
(** Any two objects related in the same gluing relation are judgmentally equal *)

(** ** For type gluing obtained with glu_sort_elem *)
Lemma glu_sort_elem_typ_unique_upto_exp_eq {P} (pred_P : PredicativeSig P) : forall {s a typ_rel typ_rel' exp_rel exp_rel' Γ A A'},
    {{ DG a ∈ glu_sort_elem pred_P s ↘ typ_rel ↘ exp_rel }} ->
    {{ DG a ∈ glu_sort_elem pred_P s ↘ typ_rel' ↘ exp_rel' }} ->
    {{ Γ ⊢ A ® typ_rel }} ->
    {{ Γ ⊢ A' ® typ_rel' }} ->
    {{ Γ ⊢ A ≈ A' : Sort@s }}.
Proof with mautosolve 4.
  intros.
  assert {{ Γ ⊢ A ® glu_typ_top_of_sort pred_P s a }} as [] by mauto 3.
  assert {{ Γ ⊢ A' ® glu_typ_top_of_sort pred_P s a }} as [] by mauto 3.
  match_by_head (@per_top_typ P) ltac:(fun H => destruct (H (length Γ)) as [V []]).
  clear_dups.
  functional_read_rewrite_clear.
  assert {{ Γ ⊢ A[Id] ≈ V : Sort@s }} by mauto 4.
  assert {{ Γ ⊢ A ≈ A[Id] : Sort@s }} by mauto 3.
  assert {{ Γ ⊢ A ≈ V : Sort@s }} by (etransitivity; mauto 3).
  assert {{ Γ ⊢ A'[Id] ≈ V : Sort@s }} by mauto 4.
  assert {{ Γ ⊢ A' ≈ A'[Id] : Sort@s }} by mauto 3.
  assert {{ Γ ⊢ A' ≈ V : Sort@s }} by (etransitivity; mauto 3).
  etransitivity; mauto 3.
Qed.

#[export]
Hint Resolve glu_sort_elem_typ_unique_upto_exp_eq : mcpts.



(** Uniqueness also holds up to PER equivalence *)
Lemma glu_sort_elem_per_sort_elem_typ_escape {P} (pred_P : PredicativeSig P) : forall {s a a' elem_rel typ_rel typ_rel' exp_rel exp_rel' Γ A A'},
    {{ DF a ≈ a' ∈ per_sort_elem pred_P s ↘ elem_rel }} ->
    {{ DG a ∈ glu_sort_elem pred_P s ↘ typ_rel ↘ exp_rel }} ->
    {{ DG a' ∈ glu_sort_elem pred_P s ↘ typ_rel' ↘ exp_rel' }} ->
    {{ Γ ⊢ A ® typ_rel }} ->
    {{ Γ ⊢ A' ® typ_rel' }} ->
    {{ Γ ⊢ A ≈ A' : Sort@s }}.
Proof with mautosolve 4.
  simpl in *.
  intros * Hper Hglu Hglu' HA HA'.
  assert {{ DG a ∈ glu_sort_elem pred_P s ↘ typ_rel' ↘ exp_rel' }} by (setoid_rewrite Hper; eassumption).
  (handle_functional_glu_sort_elem P)...
Qed.

#[export]
Hint Resolve glu_sort_elem_per_sort_elem_typ_escape : mcpts.

Lemma glu_sort_elem_per_sort_typ_escape {P} (pred_P : PredicativeSig P) : forall {s a a' typ_rel typ_rel' exp_rel exp_rel' Γ A A'},
    {{ Dom a ≈ a' ∈ per_sort pred_P s }} ->
    {{ DG a ∈ glu_sort_elem pred_P s ↘ typ_rel ↘ exp_rel }} ->
    {{ DG a' ∈ glu_sort_elem pred_P s ↘ typ_rel' ↘ exp_rel' }} ->
    {{ Γ ⊢ A ® typ_rel }} ->
    {{ Γ ⊢ A' ® typ_rel' }} ->
    {{ Γ ⊢ A ≈ A' : Sort@s }}.
Proof.
  intros * [] **...
  mauto 4.
Qed.

#[export]
Hint Resolve glu_sort_elem_per_sort_typ_escape : mcpts.

Lemma glu_sort_elem_per_typ_elem_typ_escape {P} (pred_P : PredicativeSig P) : forall {s a a' elem_rel typ_rel typ_rel' exp_rel exp_rel' Γ A A'},
    {{ DF a ≈ a' ∈ per_typ_elem pred_P ↘ elem_rel }} ->
    {{ DG a ∈ glu_sort_elem pred_P s ↘ typ_rel ↘ exp_rel }} ->
    {{ DG a' ∈ glu_sort_elem pred_P s ↘ typ_rel' ↘ exp_rel' }} ->
    {{ Γ ⊢ A ® typ_rel }} ->
    {{ Γ ⊢ A' ® typ_rel' }} ->
    {{ Γ ⊢ A ≈ A' : Sort@s }}.
Proof with mautosolve 4.
  simpl in *.
  intros * Hper Hglu Hglu' HA HA'.
  assert {{ Dom a ≈ a ∈ per_sort pred_P s }} as [R] by mauto 3.
  assert {{ DF a ≈ a' ∈ per_sort_elem pred_P s ↘ elem_rel }} as Hper' by mauto 3.
  assert {{ DG a ∈ glu_sort_elem pred_P s ↘ typ_rel' ↘ exp_rel' }} by (setoid_rewrite Hper'; eassumption).
  (handle_functional_glu_sort_elem P)...
Qed.

#[export]
Hint Resolve glu_sort_elem_per_typ_elem_typ_escape : mcpts.

Lemma glu_sort_elem_per_typ_typ_escape {P} (pred_P : PredicativeSig P) : forall {s a a' typ_rel typ_rel' exp_rel exp_rel' Γ A A'},
    {{ Dom a ≈ a' ∈ per_typ pred_P }} ->
    {{ DG a ∈ glu_sort_elem pred_P s ↘ typ_rel ↘ exp_rel }} ->
    {{ DG a' ∈ glu_sort_elem pred_P s ↘ typ_rel' ↘ exp_rel' }} ->
    {{ Γ ⊢ A ® typ_rel }} ->
    {{ Γ ⊢ A' ® typ_rel' }} ->
    {{ Γ ⊢ A ≈ A' : Sort@s }}.
Proof.
  intros * [] **...
  mauto 4.
Qed.

#[export]
Hint Resolve glu_sort_elem_per_typ_typ_escape : mcpts.


(** ** For type gluing obtained with glu_sort_elem *)
Lemma glu_typ_elem_of_sort_typ_unique_upto_exp_eq {P} (pred_P : PredicativeSig P) : forall {s a typ_rel typ_rel' exp_rel exp_rel' Γ A A'},
    {{ DG a ∈ glu_typ_elem pred_P (so_Some s) ↘ typ_rel ↘ exp_rel }} ->
    {{ DG a ∈ glu_typ_elem pred_P (so_Some s) ↘ typ_rel' ↘ exp_rel' }} ->
    {{ Γ ⊢ A ® typ_rel }} ->
    {{ Γ ⊢ A' ® typ_rel' }} ->
    {{ Γ ⊢ A ≈ A' : Sort@s }}.
Proof with mautosolve 4.
  intros * Hglu Hglu';
    inversion_clear Hglu;
    inversion_clear Hglu';
    intros;
    mauto 2.
Qed.

#[export]
Hint Resolve glu_typ_elem_of_sort_typ_unique_upto_exp_eq : mcpts.

Lemma glu_typ_elem_typ_unique_upto_exp_eq {P} (pred_P : PredicativeSig P) : forall {so a typ_rel typ_rel' exp_rel exp_rel' Γ A A'},
    {{ DG a ∈ glu_typ_elem pred_P so ↘ typ_rel ↘ exp_rel }} ->
    {{ DG a ∈ glu_typ_elem pred_P so ↘ typ_rel' ↘ exp_rel' }} ->
    {{ Γ ⊢ A ® typ_rel }} ->
    {{ Γ ⊢ A' ® typ_rel' }} ->
    {{ Γ ⊢ A ≈ A' }}.
Proof with mautosolve 4.
  intros * Hglu Hglu'.
  destruct so;
    invert_glu_typ_elem Hglu; invert_glu_typ_elem Hglu'; subst;
    intros; mauto 3.

  inversion H2; subst.
  simpl_glu_rel.
  mauto 3.
Qed.

#[export]
Hint Resolve glu_typ_elem_typ_unique_upto_exp_eq : mcpts.

Lemma glu_typ_elem_per_typ_elem_typ_escape {P} (pred_P : PredicativeSig P) : forall {so a a' elem_rel typ_rel typ_rel' exp_rel exp_rel' Γ A A'},
    {{ DF a ≈ a' ∈ per_typ_elem pred_P ↘ elem_rel }} ->
    {{ DG a ∈ glu_typ_elem pred_P so ↘ typ_rel ↘ exp_rel }} ->
    {{ DG a' ∈ glu_typ_elem pred_P so ↘ typ_rel' ↘ exp_rel' }} ->
    {{ Γ ⊢ A ® typ_rel }} ->
    {{ Γ ⊢ A' ® typ_rel' }} ->
    {{ Γ ⊢ A ≈ A' }}.
Proof with mautosolve 4.
  simpl in *.
  intros * Hper Hglu Hglu'.
  destruct so;
    invert_glu_typ_elem Hglu; invert_glu_typ_elem Hglu'; subst;
    intros; mauto 3.
  assert (s = s0).
  {
    inversion Hper; subst; try reflexivity.
    invert_per_sort_elems; reflexivity.
  }
  subst.
  simpl_glu_rel; mauto 3.
Qed.

#[export]
Hint Resolve glu_typ_elem_per_typ_elem_typ_escape : mcpts.

Lemma glu_typ_elem_per_typ_typ_escape {P} (pred_P : PredicativeSig P) : forall {so a a' typ_rel typ_rel' exp_rel exp_rel' Γ A A'},
    {{ Dom a ≈ a' ∈ per_typ pred_P }} ->
    {{ DG a ∈ glu_typ_elem pred_P so ↘ typ_rel ↘ exp_rel }} ->
    {{ DG a' ∈ glu_typ_elem pred_P so ↘ typ_rel' ↘ exp_rel' }} ->
    {{ Γ ⊢ A ® typ_rel }} ->
    {{ Γ ⊢ A' ® typ_rel' }} ->
    {{ Γ ⊢ A ≈ A' }}.
Proof.
  intros * [] **...
  mauto 4.
Qed.

#[export]
Hint Resolve glu_typ_elem_per_typ_typ_escape : mcpts.


(** ** For expression gluing obtained with glu_sort_elem *)
Lemma glu_sort_elem_exp_unique_upto_exp_eq {P} (pred_P : PredicativeSig P) : forall {s a typ_rel typ_rel' exp_rel exp_rel' Γ A A' M M' m},
    {{ DG a ∈ glu_sort_elem pred_P s ↘ typ_rel ↘ exp_rel }} ->
    {{ DG a ∈ glu_sort_elem pred_P s ↘ typ_rel' ↘ exp_rel' }} ->
    {{ Γ ⊢ M : A ® m ∈ exp_rel }} ->
    {{ Γ ⊢ M' : A' ® m ∈ exp_rel' }} ->
    {{ Γ ⊢ M ≈ M' : A }}.
Proof.
  intros.
  assert {{ Γ ⊢ M : A ® m ∈ glu_elem_top pred_P (so_Some s) a }} as [] by mauto 3.
  assert {{ Γ ⊢ M' : A' ® m ∈ glu_elem_top pred_P (so_Some s) a }} as [] by mauto 3.
  assert {{ Γ ⊢ A ≈ A' : Sort@s }} by mauto 3.
  match_by_head (@per_top P) ltac:(fun H => destruct (H (length Γ)) as [W []]).
  clear_dups.
  assert {{ Γ ⊢ M[Id] ≈ W : A[Id] }} by mauto 4.
  assert {{ Γ ⊢ M[Id] ≈ W : A }} by (gen_presups; mauto 4).
  assert {{ Γ ⊢ M : A }} by mauto 4.
  assert {{ Γ ⊢ M'[Id] ≈ W : A'[Id] }} by mauto 4.
  assert {{ Γ ⊢ M'[Id] ≈ W : A' }} by (gen_presups; mauto 4).
  assert {{ Γ ⊢ M'[Id] ≈ W : A }} by (gen_presups; mauto 4).
  assert {{ Γ ⊢ M' : A }} by mauto 4.
  transitivity {{{M[Id]}}}; [mauto 3 |].
  transitivity W; [mauto 3 |].
  mauto 4.
Qed.

#[export]
Hint Resolve glu_sort_elem_exp_unique_upto_exp_eq : mcpts.

Lemma glu_sort_elem_exp_unique_upto_exp_eq' {P} (pred_P : PredicativeSig P) : forall {s a typ_rel exp_rel Γ A A' M M' m},
    {{ DG a ∈ glu_sort_elem pred_P s ↘ typ_rel ↘ exp_rel }} ->
    {{ Γ ⊢ M : A ® m ∈ exp_rel }} ->
    {{ Γ ⊢ M' : A' ® m ∈ exp_rel }} ->
    {{ Γ ⊢ M ≈ M' : A }}.
Proof. mautosolve 4. Qed.

#[export]
Hint Resolve glu_sort_elem_exp_unique_upto_exp_eq' : mcpts.


(** ** For expression gluing obtained with glu_typ_elem *)
Lemma glu_typ_elem_exp_unique_upto_exp_eq {P} (pred_P : PredicativeSig P) : forall {so a typ_rel typ_rel' exp_rel exp_rel' Γ A A' M M' m},
    {{ DG a ∈ glu_typ_elem pred_P so ↘ typ_rel ↘ exp_rel }} ->
    {{ DG a ∈ glu_typ_elem pred_P so ↘ typ_rel' ↘ exp_rel' }} ->
    {{ Γ ⊢ M : A ® m ∈ exp_rel }} ->
    {{ Γ ⊢ M' : A' ® m ∈ exp_rel' }} ->
    {{ Γ ⊢ M ≈ M' : A }}.
Proof.
  inversion_clear 1; inversion_clear 1; intros.
  - simpl_glu_rel.
    subst.
    mauto 4.
  - mauto 3.
Qed.

#[export]
Hint Resolve glu_typ_elem_exp_unique_upto_exp_eq : mcpts.

Lemma glu_typ_elem_exp_unique_upto_exp_eq' {P} (pred_P : PredicativeSig P) : forall {so a typ_rel exp_rel Γ A A' M M' m},
    {{ DG a ∈ glu_typ_elem pred_P so ↘ typ_rel ↘ exp_rel }} ->
    {{ Γ ⊢ M : A ® m ∈ exp_rel }} ->
    {{ Γ ⊢ M' : A' ® m ∈ exp_rel }} ->
    {{ Γ ⊢ M ≈ M' : A }}.
Proof. mautosolve 4. Qed.

#[export]
Hint Resolve glu_typ_elem_exp_unique_upto_exp_eq' : mcpts.
