From Stdlib Require Import Equivalence Morphisms Morphisms_Prop Morphisms_Relations Relation_Definitions RelationClasses.

From McPTS Require Import PtsSignature LibTactics Base.
From McPTS.Core.Syntactic Require Import Corollaries.
From McPTS.Core.Soundness.LogicalRelation Require Import Definitions.
From McPTS.Core.Soundness.LogicalRelation.Core Require Import Tactics NatLemmas.
From McPTS.Core.Syntactic.Weakening Require Export Lemmas.
Import Domain_Notations.

(** * Functionality of the gluing model *)
(** Functionality states that the relations produced by glu_sort_elem and glu_typ_elem are unique up to relation equivalence *)

(** ** Funtionality of glu_sort_elem *)
Lemma functional_glu_sort_elem {P} (pred_P : PredicativeSig P) : forall s a typ_rel typ_rel' exp_rel exp_rel',
    {{ DG a ∈ glu_sort_elem pred_P s ↘ typ_rel ↘ exp_rel }} ->
    {{ DG a ∈ glu_sort_elem pred_P s ↘ typ_rel' ↘ exp_rel' }} ->
    (typ_rel <∙> typ_rel') /\ (exp_rel <∙> exp_rel').
Proof.
  simpl.
  intros * Ha Ha'. gen typ_rel' exp_rel'.
  induction Ha using glu_sort_elem_ind; intros; basic_invert_glu_sort_elem Ha';
    apply_predicate_equivalence; try solve [split; reflexivity].

  - clear_pi_sort_eq_and_pred_rel.
    assert ((IP <∙> IP0) /\ (IEL <∙> IEL0)) as [] by mauto 2.
    apply_predicate_equivalence.
    handle_per_sort_elem_irrel.
    (on_all_hyp: fun H => directed invert_per_sort_elem H).
    clear_pi_sort_eq_and_pred_rel.
    handle_per_sort_elem_irrel.
    
    split; [intros Γ C | intros Γ M C m].
    + split; intros []; econstructor; intuition;
        [rename equiv_m into equiv0_m; assert (equiv_m : in_rel m m) by intuition
        | assert (equiv0_m : in_rel0 m m) by intuition ];
        assert (equiv1_m : in_rel1 m m) by intuition;
        destruct_rel_mod_eval;
        functional_eval_rewrite_clear;
        specialize (H7 _ ltac:(eassumption) _ ltac:(eassumption));
        clear_pi_sort_eq_and_pred_rel;
        assert ((OP m equiv_m <∙> OP0 m equiv0_m) /\ (OEL m equiv_m <∙> OEL0 m equiv0_m)) as [] by mauto 3;
        intuition.
      
    + split; intros []; econstructor; intuition;
        [rename equiv_n into equiv0_n; assert (equiv_n : in_rel n n) by intuition
        | assert (equiv0_n : in_rel0 n n) by intuition];
        assert (equiv1_n : in_rel1 n n) by intuition;
        destruct_rel_mod_eval;
        [assert (exists m0n, {{ $| m0 & n |↘ m0n }} /\ {{ Γ' ⊢ M0[σ] N : OT[σ,,N] ® m0n ∈ OEL n equiv_n }}) by intuition
        | assert (exists m0n, {{ $| m0 & n |↘ m0n }} /\ {{ Γ' ⊢ M0[σ] N : OT[σ,,N] ® m0n ∈ OEL0 n equiv0_n }}) by intuition];
        destruct_conjs;
        functional_eval_rewrite_clear;
        specialize (H7 _ ltac:(eassumption) _ ltac:(eassumption));
        clear_pi_sort_eq_and_pred_rel;
        assert ((OP n equiv_n <∙> OP0 n equiv0_n) /\ (OEL n equiv_n <∙> OEL0 n equiv0_n)) as [] by mauto 3;
        eexists; split; intuition.

  - split; [solve_refl |].
    split; intros []; econstructor; mauto 2.
Qed.

Ltac apply_functional_glu_sort_elem1 :=
  let tactic_error o1 o2 := fail 2 "functional_glu_sort_elem biconditional between" o1 "and" o2 "cannot be solved" in
  match goal with
  | H1 : {{ DG ^?a ∈ glu_sort_elem ?pred_P ?s ↘ ?typ_rel1 ↘ ?exp_rel1 }},
      H2 : {{ DG ^?a ∈ glu_sort_elem ?pred_P ?s' ↘ ?typ_rel2 ↘ ?exp_rel2 }} |- _ =>
      match goal with
      | H : typ_rel1 <∙> typ_rel2, H0 : exp_rel1 <∙> exp_rel2 |- _ => fail 1
      | H : typ_rel1 <∙> typ_rel2, H0 : exp_rel2 <∙> exp_rel1 |- _ => fail 1
      | H : typ_rel2 <∙> typ_rel1, H0 : exp_rel1 <∙> exp_rel2 |- _ => fail 1
      | H : typ_rel2 <∙> typ_rel1, H0 : exp_rel2 <∙> exp_rel1 |- _ => fail 1
      | _ => assert ((typ_rel1 <∙> typ_rel2) /\ (exp_rel1 <∙> exp_rel2)) as [] by (eapply functional_glu_sort_elem; [apply H1 | apply H2]) || tactic_error typ_rel1 typ_rel2
      end
  end.

Ltac apply_functional_glu_sort_elem :=
  repeat apply_functional_glu_sort_elem1.

Ltac handle_functional_glu_sort_elem P :=
  functional_eval_rewrite_clear;
  fold (glu_typ_pred P) in *;
  fold (glu_exp_pred P) in *;
  apply_functional_glu_sort_elem;
  apply_predicate_equivalence;
  clear_dups.


(** ** Functionality for glu_typ_elem *)
Lemma functional_glu_typ_elem {P} (pred_P : PredicativeSig P) : forall so a typ_rel typ_rel' exp_rel exp_rel',
    {{ DG a ∈ glu_typ_elem pred_P so ↘ typ_rel ↘ exp_rel }} ->
    {{ DG a ∈ glu_typ_elem pred_P so ↘ typ_rel' ↘ exp_rel' }} ->
    (typ_rel <∙> typ_rel') /\ (exp_rel <∙> exp_rel').
Proof.
  simpl.
  intros * Ha Ha'.
  inversion Ha; subst;
    inversion_clear Ha'; [ | eapply functional_glu_sort_elem; mauto 2].
  split; etransitivity; try eassumption;
    symmetry; eassumption.
Qed.

Ltac apply_functional_glu_typ_elem1 :=
  let tactic_error o1 o2 := fail 2 "functional_glu_sort_elem biconditional between" o1 "and" o2 "cannot be solved" in
  match goal with
  | H1 : {{ DG ^?a ∈ glu_typ_elem ?pred_P ?so ↘ ?typ_rel1 ↘ ?exp_rel1 }},
      H2 : {{ DG ^?a ∈ glu_typ_elem ?pred_P ?so ↘ ?typ_rel2 ↘ ?exp_rel2 }} |- _ =>
      match goal with
      | H : typ_rel1 <∙> typ_rel2, H0 : exp_rel1 <∙> exp_rel2 |- _ => fail 1
      | H : typ_rel1 <∙> typ_rel2, H0 : exp_rel2 <∙> exp_rel1 |- _ => fail 1
      | H : typ_rel2 <∙> typ_rel1, H0 : exp_rel1 <∙> exp_rel2 |- _ => fail 1
      | H : typ_rel2 <∙> typ_rel1, H0 : exp_rel2 <∙> exp_rel1 |- _ => fail 1
      | _ => assert ((typ_rel1 <∙> typ_rel2) /\ (exp_rel1 <∙> exp_rel2)) as [] by (eapply functional_glu_typ_elem; [apply H1 | apply H2]) || tactic_error typ_rel1 typ_rel2
      end
  end.

Ltac apply_functional_glu_typ_elem :=
  repeat apply_functional_glu_typ_elem1.

Ltac handle_functional_glu_typ_elem P :=
  functional_eval_rewrite_clear;
  fold (glu_typ_pred P) in *;
  fold (glu_exp_pred P) in *;
  apply_functional_glu_typ_elem;
  apply_predicate_equivalence;
  clear_dups.
