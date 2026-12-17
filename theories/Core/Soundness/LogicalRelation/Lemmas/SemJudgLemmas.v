From Stdlib Require Import Equivalence Morphisms Morphisms_Prop Morphisms_Relations Relation_Definitions RelationClasses.

From McPTS Require Import PtsSignature LibTactics Base.
From McPTS.Core.Completeness Require Import FundamentalTheorem.
From McPTS.Core.Semantic Require Import Realizability.
From McPTS.Core.Soundness Require Export Realizability.
From McPTS.Core.Soundness.LogicalRelation.Lemmas Require Import Uniqueness Subtyping GluRelLemmas CtxLemmas.
Import Domain_Notations.

(** ** Syntactic escape for [glu_rel_*] *)
(** For exp *)
Lemma glu_rel_exp_to_wf_exp {P} (pred_P : PredicativeSig P) : forall {anns s Γ A M},
    {{ ⟪ pred_P ⟫ Γ @ anns ⊩ M : A @ s }} ->
    {{ Γ ⊢ M : A }}.
Proof.
  intros * [Sb].
  destruct_conjs.
  assert (exists env_rel, {{ EF Γ ≈ Γ ∈ per_ctx_env pred_P ↘ env_rel }}) as [env_rel] by mauto 3.
  assert (exists ρ ρ', initial_env Γ ρ /\ initial_env Γ ρ' /\ {{ Dom ρ ≈ ρ' ∈ env_rel }}) as [ρ] by mauto using per_ctx_then_per_env_initial_env.
  destruct_conjs.
  functional_initial_env_rewrite_clear.
  assert {{ Γ ⊢s Id ® ρ ∈ Sb }} by (eapply initial_env_glu_rel_exp; mauto 3).
  destruct_glu_rel_exp_with_sub.
  enough {{ Γ ⊢ M[Id] : A[Id] }} as HId; mauto 3 using glu_typ_elem_trm_escape.
Qed.

#[export]
Hint Resolve glu_rel_exp_to_wf_exp : mcpts.

Lemma glu_rel_exp_typ_well_sorted {P} (pred_P : PredicativeSig P) : forall {anns Γ M A s},
    {{ ⟪ pred_P ⟫ Γ @ anns ⊩ M : A @ ^(so_Some s) }} ->
    {{ Γ ⊢ A : Sort@s }}.
Proof.
  intros.
  destruct H as [Sb []].
  assert (exists env_rel, {{ EF Γ ≈ Γ ∈ per_ctx_env pred_P ↘ env_rel }}) as [env_rel] by mauto 3.
  assert (exists ρ ρ', initial_env Γ ρ /\ initial_env Γ ρ' /\ {{ Dom ρ ≈ ρ' ∈ env_rel }}) as [ρ [ρ' []]] by mauto using per_ctx_then_per_env_initial_env.
  assert (Sb Γ {{{ Id }}} ρ) by (eapply initial_env_glu_rel_exp; mauto 3).
  destruct_glu_rel_exp_with_sub.
  invert_glu_typ_elem H7.
  assert (typ_rel Γ {{{ A[Id] }}}) by (eapply glu_sort_elem_trm_typ; mauto 3).
  saturate_glu_info.
  mauto 2.
Qed.

(** For typ *)
Lemma glu_rel_typ_implies_wf_typ {P} (pred_P : PredicativeSig P) : forall {Γ anns A so},
    {{ ⟪ pred_P ⟫ Γ @ anns ⊩ A @ so }} ->
    {{ Γ ⊢ A }}.
Proof.
  intros * [SbΓ []].
  assert (exists env_rel, {{ EF Γ ≈ Γ ∈ per_ctx_env pred_P ↘ env_rel }}) as [env_rel] by mauto 3.
  assert (exists ρ ρ', initial_env Γ ρ /\ initial_env Γ ρ' /\ {{ Dom ρ ≈ ρ' ∈ env_rel }}) as [ρ [ρ' []]] by mauto using per_ctx_then_per_env_initial_env.
  assert (SbΓ Γ {{{ Id }}} ρ) by (eapply initial_env_glu_rel_exp; mauto 3).
  destruct_glu_rel_typ_with_sub.
  assert {{ Γ ⊢ A[Id] }} by (eapply glu_typ_elem_typ_escape; mauto 2).
  mauto 3.
Qed.

#[export]
Hint Resolve glu_rel_typ_implies_wf_typ : mcpts.


(** For sub *)
Lemma glu_rel_sub_wf_sub {P} (pred_P : PredicativeSig P) : forall {anns anns' Γ σ Γ'},
    {{ ⟪ pred_P ⟫ Γ @ anns ⊩s σ : Γ' @ anns'}} ->
    {{ Γ ⊢s σ : Γ' }}.
Proof.
  intros * [SbΓ [SbΓ']].
  destruct_conjs.
  assert (exists env_relΓ, {{ EF Γ ≈ Γ ∈ per_ctx_env pred_P ↘ env_relΓ }}) as [env_relΓ] by mauto 3.
  assert (exists ρ ρ', initial_env Γ ρ /\ initial_env Γ ρ' /\ {{ Dom ρ ≈ ρ' ∈ env_relΓ }}) as [ρ] by mauto 3 using per_ctx_then_per_env_initial_env.
  destruct_conjs.
  functional_initial_env_rewrite_clear.
  assert {{ Γ ⊢s Id ® ρ ∈ SbΓ }} by (eapply initial_env_glu_rel_exp; mauto 3).
  destruct_glu_rel_sub_with_sub.
  mauto 3.
Qed.

#[export]
Hint Resolve glu_rel_sub_wf_sub : mcpts.

(** ** Presupposition results for semantic judgments *)
Lemma presup_glu_rel_exp_typ_of_sort {P} (pred_P : PredicativeSig P) : forall {s anns Γ M A},
    {{ ⟪ pred_P ⟫ Γ @ anns ⊩ M : A @ ^(so_Some s) }} ->
    {{ ⟪ pred_P ⟫ ⊩ Γ @ anns }} /\ {{ ⟪ pred_P ⟫ Γ @ anns ⊩ A : Sort@s @ ^so_None }}.
Proof.
  intros * [SbΓ []].
  split; [eexists; eassumption |].
  eexists; intuition.
  assert (glu_rel_exp_with_sub pred_P (so_Some s) Γ' M A σ ρ) as [] by mauto 2.
  econstructor; try reflexivity; mauto 2.
  - econstructor; try reflexivity.
  - split; [mauto 3|].
    match_by_head (@glu_typ_elem) ltac:(fun H => inversion H; subst).
    do 2 eexists; split; mauto 2.
    eapply glu_typ_elem_trm_typ; mauto 2.
Qed.

Lemma presup_glu_rel_exp_of_sort {P} (pred_P : PredicativeSig P) : forall {anns Γ M A},
    {{ ⟪ pred_P ⟫ Γ @ anns ⊩ M : A @ ^so_None }} ->
    {{ ⟪ pred_P ⟫ ⊩ Γ @ anns }} /\ {{ ⟪ pred_P ⟫ Γ @ anns ⊩ A @ ^so_None }} /\ (exists s, {{ Γ ⊢ A ≈ Sort@s }} ).
Proof.
  intros * [SbΓ []].
  split; [eexists; eassumption |].
  split.
  - eexists; split; [ eassumption |].
    intros.
    assert (glu_rel_exp_with_sub pred_P so_None Γ' M A σ ρ) as [] by mauto 2.
    econstructor; mauto 3.
    eapply glu_typ_elem_trm_typ; mauto 2.
  - assert (exists env_relΓ, {{ EF Γ ≈ Γ ∈ per_ctx_env pred_P ↘ env_relΓ }}) as [env_relΓ] by mauto 2.
    assert (exists ρ ρ', initial_env Γ ρ /\ initial_env Γ ρ' /\ {{ Dom ρ ≈ ρ' ∈ env_relΓ }}) as [ρ [ρ' []]] by (eauto using per_ctx_then_per_env_initial_env).
    assert {{ Γ ⊢s Id ® ρ ∈ SbΓ }} by (eapply initial_env_glu_rel_exp; mauto 2).
    assert (glu_rel_exp_with_sub pred_P so_None Γ M A {{{ Id }}} ρ) by mauto 2.
    match_by_head @glu_rel_exp_with_sub ltac:(fun H => inversion H; subst).
    match_by_head @glu_typ_elem ltac:(fun H => inversion H; subst).
    simpl_glu_rel.
    assert {{ Γ ⊢ A }} by mauto 3.
    assert {{ Γ ⊢ A[Id] ≈ A }} by mauto 3.
    assert {{ Γ ⊢ A ≈ Sort@s }} by mauto 3.
    eauto.
Qed.

Lemma presup_ctx_glu_rel_exp {P} (pred_P : PredicativeSig P) : forall {so anns Γ M A},
    {{ ⟪ pred_P ⟫ Γ @ anns ⊩ M : A @ so }} ->
    {{ ⟪ pred_P ⟫ ⊩ Γ @ anns }}.
Proof.
  intros *.
  destruct so;
    [ intros []%presup_glu_rel_exp_of_sort
    | intros []%presup_glu_rel_exp_typ_of_sort];
    eassumption.
Qed.

#[export]
Hint Resolve presup_ctx_glu_rel_exp : mcpts.


Lemma presup_typ_glu_rel_exp_typ_of_sort {P} (pred_P : PredicativeSig P) : forall {s anns Γ M A},
    {{ ⟪ pred_P ⟫ Γ @ anns ⊩ M : A @ ^(so_Some s) }} ->
    {{ ⟪ pred_P ⟫ Γ @ anns ⊩ A : Sort@s @ ^so_None }}.
Proof.
  intros * []%presup_glu_rel_exp_typ_of_sort;
    eassumption.
Qed.

#[export]
Hint Resolve presup_typ_glu_rel_exp_typ_of_sort : mcpts.


Lemma presup_typ_glu_rel_exp {P} (pred_P : PredicativeSig P) : forall {so anns Γ M A},
    {{ ⟪ pred_P ⟫ Γ @ anns ⊩ M : A @ so }} ->
    {{ ⟪ pred_P ⟫ Γ @ anns ⊩ A  @ so }}.
Proof.
  intros *.
  destruct so.
  - intros []%presup_glu_rel_exp_of_sort.
    destruct_conjs.
    eassumption.
  - intros []%presup_glu_rel_exp_typ_of_sort.
    destruct H0 as [SbΓ []].
    eexists; split; [eassumption |].
    intros.
    assert (glu_rel_exp_with_sub pred_P so_None Γ' A {{{ Sort@s }}} σ ρ) as [] by mauto 2.
    simplify_evals.
    match_by_head (@glu_typ_elem) ltac:(fun H => inversion H; subst).
    simpl_glu_rel.
    econstructor; mauto 3.
    econstructor; mauto 2.
Qed.

#[export]
Hint Resolve presup_typ_glu_rel_exp : mcpts.

Lemma presup_typ_glu_rel_exp_of_sort {P} (pred_P : PredicativeSig P) : forall {anns Γ M A},
    {{ ⟪ pred_P ⟫ Γ @ anns ⊩ M : A @ ^so_None }} ->
    exists s, {{ Γ ⊢ A ≈ Sort@s }}.
Proof.
  intros * []%presup_glu_rel_exp_of_sort;
    destruct_conjs;
    eauto.
Qed.

#[export]
Hint Resolve presup_typ_glu_rel_exp_of_sort : mcpts.


Lemma presup_glu_rel_typ_of_sort {P} (pred_P : PredicativeSig P) : forall {s anns Γ A},
    {{ ⟪ pred_P ⟫ Γ @ anns ⊩ A @ ^(so_Some s) }} ->
    {{ ⟪ pred_P ⟫ ⊩ Γ @ anns }} /\ {{ ⟪ pred_P ⟫ Γ @ anns ⊩ A : Sort@s @ ^so_None }}.
Proof.
  intros * [SbΓ []].
  split; [eexists; eassumption |].
  eexists; intuition.
  assert (glu_rel_typ_with_sub pred_P (so_Some s) Γ' A σ ρ) as [] by mauto 2.
  econstructor; try reflexivity; mauto 2.
  - econstructor; try reflexivity.
  - split; [mauto 3|].
    match_by_head @glu_typ_elem ltac:(fun H => inversion H; subst).
    do 2 eexists; split; mauto 2.
Qed.

Lemma presup_glu_rel_typ_sort {P} (pred_P : PredicativeSig P) : forall {anns Γ A},
    {{ ⟪ pred_P ⟫ Γ @ anns ⊩ A @ ^so_None }} ->
    {{ ⟪ pred_P ⟫ ⊩ Γ @ anns }} /\ (exists s, {{ Γ ⊢ A ≈ Sort@s }}).
Proof.
  intros * [SbΓ []].
  split; [eexists; eassumption |].
  assert (exists env_relΓ, {{ EF Γ ≈ Γ ∈ per_ctx_env pred_P ↘ env_relΓ }}) as [env_relΓ] by mauto 2.
  assert (exists ρ ρ', initial_env Γ ρ /\ initial_env Γ ρ' /\ {{ Dom ρ ≈ ρ' ∈ env_relΓ }}) as [ρ [ρ' []]] by (eauto using per_ctx_then_per_env_initial_env).
  assert {{ Γ ⊢s Id ® ρ ∈ SbΓ }} by (eapply initial_env_glu_rel_exp; mauto 2).
  assert (glu_rel_typ_with_sub pred_P so_None Γ A {{{ Id }}} ρ) by mauto 2.
  match_by_head @glu_rel_typ_with_sub ltac:(fun H => inversion H; subst).
  match_by_head @glu_typ_elem ltac:(fun H => inversion H; subst).
  simpl_glu_rel.
  assert {{ Γ ⊢ A }} by mauto 3.
  assert {{ Γ ⊢ A[Id] ≈ A }} by mauto 3.
  assert {{ Γ ⊢ A ≈ Sort@s }} by mauto 3.
  eauto.
Qed.  


Lemma presup_typ_glu_rel_typ_of_sort {P} (pred_P : PredicativeSig P) : forall {s anns Γ A},
    {{ ⟪ pred_P ⟫ Γ @ anns ⊩ A @ ^(so_Some s) }} ->
    {{ ⟪ pred_P ⟫ Γ @ anns ⊩ A : Sort@s @ ^so_None }}.
Proof.
  intros * []%presup_glu_rel_typ_of_sort;
    eassumption.
Qed.

#[export]
Hint Resolve presup_typ_glu_rel_typ_of_sort : mcpts.


Lemma presup_typ_glu_rel_typ_sort {P} (pred_P : PredicativeSig P) : forall {anns Γ A},
    {{ ⟪ pred_P ⟫ Γ @ anns ⊩ A @ ^so_None }} ->
    exists s, {{ Γ ⊢ A ≈ Sort@s }}.
Proof.
  intros * []%presup_glu_rel_typ_sort;
    eassumption.
Qed.

#[export]
Hint Resolve presup_typ_glu_rel_typ_sort : mcpts.


(** ** Inversion principles for [glu_rel_*] *)
(** For exp *)
Lemma glu_rel_exp_clean_inversion1 {P} (pred_P : PredicativeSig P) : forall {anns s Γ Sb M A},
    {{ EG Γ ∈ glu_ctx_env pred_P anns ↘ Sb }} ->
    {{ ⟪ pred_P ⟫ Γ @ anns ⊩ M : A @ s }} ->
    glu_rel_exp_resp_sub_env pred_P s Sb M A.
Proof.
  intros * ? [].
  destruct_conjs.
  intros ? **.
  handle_functional_glu_ctx_env P.
  mauto.
Qed.

#[global]
Ltac invert_glu_rel_exp H :=
 (unshelve eapply (glu_rel_exp_clean_inversion1 _ _) in H; shelve_unifiable; [eassumption |];
  unfold glu_rel_exp_resp_sub_env in H)
  + (inversion H as [? [? [? ?]]]; subst).

(** For typ *)
Lemma glu_rel_typ_clean_inversion1 {P} (pred_P : PredicativeSig P) : forall {anns so Γ Sb A},
    {{ EG Γ ∈ glu_ctx_env pred_P anns ↘ Sb }} ->
    {{ ⟪ pred_P ⟫ Γ @ anns ⊩ A @ so }} ->
    glu_rel_typ_resp_sub_env pred_P so Sb A.
Proof.
  intros * ? [SbΓ []].
  intros ? **.
  handle_functional_glu_ctx_env P.
  mauto.
Qed.

#[global]
Ltac invert_glu_rel_typ H :=
 (unshelve eapply (glu_rel_typ_clean_inversion1 _ _) in H; shelve_unifiable; [eassumption |];
  unfold glu_rel_typ_resp_sub_env in H)
  + (inversion H as [? [? [? ?]]]; subst).

(** For sub *)
Lemma glu_rel_sub_clean_inversion1 {P} (pred_P : PredicativeSig P) : forall {anns anns' Γ Sb τ Γ'},
    {{ EG Γ ∈ glu_ctx_env pred_P anns ↘ Sb }} ->
    {{ ⟪ pred_P ⟫ Γ @ anns ⊩s τ : Γ' @ anns'}} ->
    exists Sb' : glu_sub_pred P,
      glu_ctx_env pred_P anns' Sb' Γ' /\ (forall (Γ' : ctx P) (σ : sub P) (ρ : env P), Sb Γ' σ ρ -> glu_rel_sub_with_sub pred_P Γ' τ Sb' σ ρ).
Proof.
  intros * ? [? []].
  destruct_conjs.
  handle_functional_glu_ctx_env P.
  eexists; split; mauto 3.
  intros.
  rewrite_predicate_equivalence_left.
  mauto 3.
Qed.

Lemma glu_rel_sub_clean_inversion2 {P} (pred_P : PredicativeSig P) : forall {anns anns' Γ τ Γ' Sb'},
    {{ EG Γ' ∈ glu_ctx_env pred_P anns' ↘ Sb' }} ->
    {{ ⟪ pred_P ⟫ Γ @ anns ⊩s τ : Γ' @ anns' }} ->
    exists Sb : glu_sub_pred P,
      glu_ctx_env pred_P anns Sb Γ /\ (forall (Γ' : ctx P) (σ : sub P) (ρ : env P), Sb Γ' σ ρ -> glu_rel_sub_with_sub pred_P Γ' τ Sb' σ ρ).
Proof.
  intros * ? [? [Sb'0]].
  destruct_conjs.
  handle_functional_glu_ctx_env P.
  eexists; split; mauto 3.
  intros.
  assert (glu_rel_sub_with_sub pred_P Γ'0 τ Sb'0 σ ρ) as [] by mauto 3.
  econstructor; mauto 3.
  rewrite_predicate_equivalence_left.
  mauto 3.
Qed.

Lemma glu_rel_sub_clean_inversion3 {P} (pred_P : PredicativeSig P) : forall {anns anns' Γ Sb τ Γ' Sb'},
    {{ EG Γ ∈ glu_ctx_env pred_P anns ↘ Sb }} ->
    {{ EG Γ' ∈ glu_ctx_env pred_P anns' ↘ Sb' }} ->
    {{ ⟪ pred_P ⟫ Γ @ anns ⊩s τ : Γ' @ anns' }} ->
    glu_rel_sub_resp_sub_env pred_P Sb Sb' τ.
Proof.
  simpl. intros * ? ? Hglu.
  eapply glu_rel_sub_clean_inversion2 in Hglu; [| eassumption].
  destruct_conjs.
  handle_functional_glu_ctx_env P.
  intros.
  rewrite_predicate_equivalence_right.
  mauto 3.
Qed.

Ltac invert_glu_rel_sub H :=
  (unshelve eapply (glu_rel_sub_clean_inversion3 _ _ _) in H; shelve_unifiable; [eassumption | eassumption |])
  + (unshelve eapply (glu_rel_sub_clean_inversion2 _ _) in H; shelve_unifiable; [eassumption |];
     destruct H as [? []])
  + (unshelve eapply (glu_rel_sub_clean_inversion1 _ _) in H; shelve_unifiable; [eassumption |];
     destruct H as [? []])
  + (inversion H; subst).


(** ** More inversions to get information about the syntactic objects *)
Lemma glu_rel_exp_sort_implies_ax {P} (pred_P : PredicativeSig P) : forall {anns Γ A s s'},
    {{ ⟪ pred_P ⟫ Γ @ anns ⊩ A : Sort@s @ ^(so_Some s') }} ->
    exists s'', Ax_typ P s s'' /\ st_subtyp s'' s'.
Proof.
  intros.
  destruct H as [SbΓ []].
  assert {{ ⊢ Γ }} by mauto 2.
  assert (exists env_rel, {{ EF Γ ≈ Γ ∈ per_ctx_env pred_P ↘ env_rel }}) as [env_rel] by mauto 3.
  assert (exists ρ ρ', initial_env Γ ρ /\ initial_env Γ ρ' /\ {{ Dom ρ ≈ ρ' ∈ env_rel }}) as [ρ [ρ' []]] by mauto using per_ctx_then_per_env_initial_env.
  assert (SbΓ Γ {{{ Id }}} ρ) by (eapply initial_env_glu_rel_exp; mauto 3).
  destruct_glu_rel_exp_with_sub.
  simplify_evals.
  match_by_head (@glu_typ_elem) ltac:(fun H => inversion H; subst).
  invert_glu_sort_elem H11.
  eexists; split; eassumption.
Qed.

Lemma glu_rel_typ_to_wf_typ_or_wf_exp_of_sort {P} {pred_P : PredicativeSig P} : forall {Γ anns A sa},
    {{ ⟪ pred_P ⟫ Γ @ anns ⊩ A @ sa }} ->
    (sa = so_None) \/ (exists s, sa = so_Some s /\ {{ Γ ⊢ A : Sort@s }}).
Proof.
  intros.
  destruct sa.
  - left; reflexivity.
  - right; eexists; split; try reflexivity.
    mauto 3.
Qed.

Ltac saturate_glu_typ_from_el1 :=
  match goal with
  | H : glu_sort_elem _ _ _ ?exp_rel _, H1 : ?exp_rel _ _ _ _ |- _ =>
      pose proof (glu_sort_elem_trm_typ _ _ _ _ _ H _ _ _ _ H1);
      fail_if_dup
  end.

Ltac saturate_glu_typ_from_el :=
  fail_if_dup;
  repeat saturate_glu_typ_from_el1.

Ltac apply_glu_rel_judge P :=
  destruct_glu_rel_typ_with_sub;
  destruct_glu_rel_exp_with_sub;
  destruct_glu_rel_sub_with_sub;
  simplify_evals;
  match_by_head (@glu_sort_elem P) ltac:(fun H => directed invert_glu_sort_elem H);
  handle_functional_glu_sort_elem P;
  unfold sort_glu_exp_pred' in *;
  destruct_conjs;
  clear_dups.


(** ** Further escape results *)
Lemma glu_rel_exp_preserves_lvl {P} (pred_P : PredicativeSig P) : forall {anns Γ Sb M A s},
    {{ EG Γ ∈ glu_ctx_env pred_P anns ↘ Sb }} ->
    (forall Γ' σ ρ,
        {{ Γ' ⊢s σ ® ρ ∈ Sb }} ->
        glu_rel_exp_with_sub pred_P (so_Some s) Γ' M A σ ρ) ->
    {{ Γ ⊢ A : Sort@s }}.
Proof.
  intros.
  assert (exists env_relΓ, {{ EF Γ ≈ Γ ∈ per_ctx_env pred_P ↘ env_relΓ }}) as [env_relΓ] by mauto 3.
  assert (exists ρ ρ', initial_env Γ ρ /\ initial_env Γ ρ' /\ {{ Dom ρ ≈ ρ' ∈ env_relΓ }}) as [ρ] by mauto 3 using per_ctx_then_per_env_initial_env.
  destruct_conjs.
  functional_initial_env_rewrite_clear.
  assert {{ Γ ⊢s Id ® ρ ∈ Sb }} by (eapply initial_env_glu_rel_exp; mauto 3).
  assert (glu_rel_exp_with_sub pred_P (so_Some s) Γ M A {{{ Id }}} ρ) by mauto 2.
  dependent destruction H4.
  match_by_head (@glu_typ_elem) ltac:(fun H => inversion H; subst).
  saturate_glu_typ_from_el.
  saturate_glu_info.
  mauto 3.
Qed.

#[export]
Hint Resolve glu_rel_exp_preserves_lvl : mcpts.

Ltac saturate_syn_judge1 :=
  match goal with
  | H : {{ ⟪ ?pred_P ⟫ ^?Γ @ ^?anns ⊩ ^?M : ^?A @ ^?s }} |- _ =>
      assert {{ Γ ⊢ M : A }} by mauto; fail_if_dup
  | H : {{ ⟪ ?pred_P ⟫ ^?Γ @ ^?anns ⊩s ^?τ : ^?Γ' @ ^?anns' }} |- _ =>
      assert {{ Γ ⊢s τ : Γ' }} by mauto; fail_if_dup
  end.

#[global]
Ltac saturate_syn_judge :=
  repeat saturate_syn_judge1.

Ltac invert_sem_judge1 :=
  match goal with
  | H : {{ ⟪ ?pred_P ⟫ ^?Γ @ ^?anns ⊩ ^?M : ^?A @ ^?s }} |- _ =>
      invert_glu_rel_exp H
  | H : {{ ⟪ ?pred_P ⟫ ^?Γ @ ^?anns ⊩s ^?τ : ^?Γ' @ ^?anns'}} |- _ =>
      invert_glu_rel_sub H
  end.

#[global]
Ltac invert_sem_judge :=
  repeat invert_sem_judge1.

(** ** Helpers for [cons_glu_sub_pred] using semantic judgments *)
Lemma cons_glu_sub_pred_helper {P} (pred_P : PredicativeSig P) : forall {anns Γ Sb Γ' σ ρ A a sa typ_rel exp_rel M c},
    {{ EG Γ ∈ glu_ctx_env pred_P anns ↘ Sb }} ->
    {{ Γ' ⊢s σ ® ρ ∈ Sb }} ->
    {{ ⟪ pred_P ⟫ Γ @ anns ⊩ A @ sa }} ->
    {{ ⟦ A ⟧ ρ ↘ a }} ->
    {{ DG a ∈ glu_typ_elem pred_P sa ↘ typ_rel ↘ exp_rel }} ->
    {{ Γ' ⊢ M : A[σ] ® c ∈ exp_rel }} ->
    {{ Γ' ⊢s σ,,M ® ρ ↦ c ∈ cons_glu_sub_pred pred_P sa Γ A Sb }}.
Proof.
  intros * ? ? HA **.
  pose proof glu_rel_typ_to_wf_typ_or_wf_exp_of_sort HA as HAofSort.
  destruct sa;
    destruct HAofSort as [Heq | [s' [Heq HAs']]]; inversion Heq; subst;
    mauto 3.
Qed.

#[export]
Hint Resolve cons_glu_sub_pred_helper : mcpts.


Lemma cons_glu_sub_pred_q_helper {P} (pred_P : PredicativeSig P) : forall {so anns Γ SbΓ Γ' σ ρ A a},
    {{ EG Γ ∈ glu_ctx_env pred_P anns ↘ SbΓ }} ->
    {{ Γ' ⊢s σ ® ρ ∈ SbΓ }} ->
    {{ ⟪ pred_P ⟫ Γ @ anns ⊩ A @ so }} ->
    {{ ⟦ A ⟧ ρ ↘ a }} ->
    {{ Γ', A[σ] ⊢s q σ ® ρ ↦ ⇑! a (length Γ') ∈ cons_glu_sub_pred pred_P so Γ A SbΓ }}.
Proof.
  intros * ? ? HA ?.
  destruct so;
    [ assert {{ Γ ⊢ A }} by mauto 2 | assert {{ Γ ⊢ A : Sort@s }} by mauto 3];
    invert_glu_rel_typ HA;
    handle_functional_glu_ctx_env P;

    assert {{ Γ' ⊢s σ : Γ }} by mauto 2;
    assert {{ ⊢ Γ', A[σ] }} by mauto 4;
    assert {{ Γ', A[σ] ⊢w Wk : Γ' }} by mauto 2;
    [assert (glu_rel_typ_with_sub pred_P so_None Γ' A σ ρ) by mauto 2 |
      assert (glu_rel_typ_with_sub pred_P (so_Some s) Γ' A σ ρ) by mauto 2];
    inversion H6;
    simplify_evals.
  - eapply cons_glu_sub_pred_helper_unsorted; mauto 2.
    + eapply glu_ctx_env_sub_monotone; eassumption.
    + assert {{ Γ', A[σ] ⊢s Wk : Γ' }} by mauto 2.
      assert {{ Γ', A[σ] ⊢ A[σ∘Wk] ≈ A[σ][Wk] }} as -> by mauto 3.
      eapply var0_glu_typ_elem; eassumption.
  - eapply cons_glu_sub_pred_helper_sorted; mauto 2.
    + eapply glu_ctx_env_sub_monotone; eassumption.
    + assert {{ Γ', A[σ] ⊢s Wk : Γ' }} by mauto 2.
      assert {{ Γ', A[σ] ⊢ A[σ∘Wk] ≈ A[σ][Wk] : Sort@s }} as -> by mauto 3.
      inversion H8; subst.
      eapply var0_glu_elem; eassumption.
Qed.

#[export]
Hint Resolve cons_glu_sub_pred_q_helper : mcpts.
