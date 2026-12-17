From Stdlib Require Import Equivalence Morphisms Morphisms_Prop Morphisms_Relations Relation_Definitions RelationClasses.

From McPTS Require Import PtsSignature LibTactics Base.
From McPTS.Core.Syntactic Require Import Corollaries.
From McPTS.Core.Soundness.LogicalRelation Require Import Definitions.
From McPTS.Core.Soundness.LogicalRelation.Core Require Import Tactics.
From McPTS.Core.Syntactic.Weakening Require Export Lemmas.
Import Domain_Notations.

Lemma glu_nat_per_nat {P} {s} (r : Ru_nat P s) : forall (Γ : ctx P) M a,
    glu_nat r Γ M a ->
    {{ Dom a ≈ a ∈ per_nat }}.
Proof.
  induction 1; mauto.
Qed.

#[export]
Hint Resolve glu_nat_per_nat : mcpts.

Lemma glu_nat_escape {P} {s} (r : Ru_nat P s) : forall (Γ : ctx P) M a,
    glu_nat r Γ M a ->
    {{ ⊢ Γ }} ->
    {{ Γ ⊢ M : ℕ }}.
Proof.
  induction 1; intros;
    try match goal with
    | H : _ |- _ => solve [gen_presup H; mauto]
    end.
  assert {{ Γ ⊢w Id : Γ }} by mauto.
  match_by_head (per_bot m m) ltac:(fun H => specialize (H (length Γ)) as [M' []]).
  clear_dups.
  assert {{ Γ ⊢ M[Id] ≈ M' : ℕ }} by mauto.
  gen_presups.
  mauto.
Qed.

#[export]
Hint Resolve glu_nat_escape : mcpts.

Lemma glu_nat_resp_ctx_eq {P} {s} (r : Ru_nat P s) : forall (Γ : ctx P) M a Γ',
    glu_nat r Γ M a ->
    {{ ⊢ Γ ≈ Γ' }} ->
    glu_nat r Γ' M a.
Proof.
  induction 1; intros; mauto 4.
  assert {{ ⊢ Γ' ⊆ Γ }} by mauto 3.
  econstructor; mauto 3.
Qed.

#[export]
Hint Resolve glu_nat_resp_ctx_eq : mcpts.

Add Parametric Morphism {P} {s} (r : Ru_nat P s) : (glu_nat r)
    with signature wf_ctx_eq ==> eq ==> eq ==> iff as glu_ctx_env_sub_morphism_iff1.
Proof.
  split; mauto using glu_nat_resp_ctx_eq.
Qed.

Lemma glu_nat_resp_exp_eq {P} {s} (r : Ru_nat P s) : forall (Γ : ctx P) M a,
    glu_nat r Γ M a ->
    forall M',
    {{ Γ ⊢ M ≈ M' : ℕ }} ->
    glu_nat r Γ M' a.
Proof.
  induction 1; intros; mauto 4.
  econstructor; trivial.
  intros.
  transitivity {{{ M[σ] }}}; mauto 2.
  symmetry.
  assert {{ Γ' ⊢s σ : Γ }} by mauto 2.
  mauto 3.
Qed.

#[export]
Hint Resolve glu_nat_resp_exp_eq : mcpts.

Add Parametric Morphism {P} {s} (r : Ru_nat P s) Γ : (glu_nat r Γ)
    with signature wf_exp_eq Γ {{{ ℕ }}} ==> eq ==> iff as glu_ctx_env_sub_morphism_iff2.
Proof.
  split; mauto using glu_nat_resp_exp_eq.
Qed.

Lemma glu_nat_readback {P} {s} (r : Ru_nat P s) : forall Γ M a,
    glu_nat r Γ M a ->
    forall Γ' σ M',
      {{ Γ' ⊢w σ : Γ }} ->
      {{ Rnf ⇓ ℕ a in length Γ' ↘ M' }} ->
      {{ Γ' ⊢ M[σ] ≈ M' : ℕ }}.
Proof.
  induction 1; intros; progressive_inversion; gen_presups.
  - transitivity {{{ zero[σ] }}}; mauto 3.
  - assert {{ Γ' ⊢ M'[σ] ≈ M0 : ℕ }} by mauto 4.
    transitivity {{{ (succ M')[σ] }}}; mauto 3.
    transitivity {{{ succ M'[σ] }}}; mauto 4.
  - mauto 4.
Qed.

Lemma glu_nat_rule_irrelevance {P} {s} (r : Ru_nat P s) : forall Γ M a,
    glu_nat r Γ M a ->
    forall s' (r' : Ru_nat P s'), glu_nat r' Γ M a.
Proof.
  intros.
  induction H; mauto 2.
Qed.

#[export]
Hint Resolve glu_nat_rule_irrelevance : mcpts.

Lemma glu_nat_resp_per_nat {P} {s} (r : Ru_nat P s) : forall m n,
    {{ Dom m ≈ n ∈ per_nat }} ->
    forall Γ M,
      glu_nat r Γ M m ->
      glu_nat r Γ M n.
Proof.
  induction 1; intros; progressive_inversion; mauto 3.
  econstructor; mauto 3.
  intros.
  specialize (H (length Γ')).
  destruct_all.
  functional_read_rewrite_clear.
  mauto.
Qed.

#[export]
Hint Resolve glu_nat_resp_per_nat : mcpts.

Lemma glu_nat_resp_subtyp {P} {s} (r : Ru_nat P s) : forall (Γ : ctx P) M a,
    glu_nat r Γ M a ->
    forall s' (r' : Ru_nat P s'),
      st_subtyp s s' ->
      glu_nat r' Γ M a.
Proof.
  induction 1; intros; mauto 3.
Qed.

#[export]
Hint Resolve glu_nat_resp_subtyp : mcpts.

Lemma glu_nat_monotone {P} {s} (r : Ru_nat P s) : forall Γ M m,
    {{ ⊢ Γ }} ->
    glu_nat r Γ M m ->
    forall Γ' σ,
      {{ Γ' ⊢w σ : Γ }} ->
      glu_nat r Γ' {{{ M[σ] }}} m.
Proof.
  intros * HΓ Hglu.
  assert {{ Γ ⊢ M : ℕ }} by mauto 2.
  induction Hglu; intros; econstructor; mauto 2.
  - transitivity {{{ zero[σ] }}}; mauto 3.
  - transitivity {{{ (succ M')[σ] }}}; mauto 3.
    econstructor; mauto 3.
  - eapply IHHglu; mauto 3.
  - intros.
    assert {{ Γ'0 ⊢w σ∘σ0 : Γ }} by mauto.
    assert {{ Γ'0 ⊢ M[σ∘σ0] ≈ M' : ℕ }} by mauto 3.
    transitivity {{{ M[σ∘σ0] }}}; mauto 3.
    eapply (@wf_exp_eq_sub_compose_nat _ _ _ _ M σ σ0 s r); mauto 3.
Qed.
