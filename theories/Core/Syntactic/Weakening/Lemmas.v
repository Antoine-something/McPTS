From Stdlib Require Import Program.Equality Nat.

From McPTS Require Import LibTactics PtsSignature Base.
From McPTS.Core.Syntactic.Weakening Require Import Definitions.
From McPTS.Core.Syntactic Require Export Corollaries.
Import Syntax_Notations.

Lemma weakening_escape {P} : forall (Γ : ctx P) Γ' σ,
    {{ Γ ⊢w σ : Γ' }} ->
    {{ Γ ⊢s σ : Γ' }}.
Proof.
  induction 1;
    match goal with
    | H : _ |- _ =>
        solve [gen_presup H; trivial]
    end.
Qed.

#[export]
Hint Resolve weakening_escape : mcpts.


Ltac saturate_weakening_escape1 :=
  match goal with
  | H : {{ ^_ ⊢w ^_ : ^_ }} |- _ =>
      pose proof (weakening_escape _ _ _ H);
      fail_if_dup
  end.

Ltac saturate_weakening_escape :=
  repeat saturate_weakening_escape1.

Lemma weakening_resp_equiv {P} : forall (Γ : ctx P) Γ' σ σ',
    {{ Γ ⊢w σ : Γ'}} ->
    {{ Γ ⊢s σ ≈ σ' : Γ' }} ->
    {{ Γ ⊢w σ' : Γ' }}.
Proof.
  induction 1; mauto.
Qed.

Lemma ctxeq_weakening {P} : forall (Γ : ctx P) Γ' σ,
    {{ Γ ⊢w σ : Γ' }} ->
    forall Γ'',
      {{ ⊢ Γ ≈ Γ'' }} ->
      {{ Γ'' ⊢w σ : Γ' }}.
Proof.
  induction 1; mauto.
Qed.

Lemma weakening_conv {P} : forall (Γ : ctx P) Γ' σ,
    {{ Γ ⊢w σ : Γ' }} ->
    forall Γ'',
      {{ ⊢ Γ' ⊆ Γ'' }} ->
      {{ Γ ⊢w σ : Γ'' }}.
Proof.
  induction 1; mauto.
Qed.

#[export]
Hint Resolve weakening_conv : mcpts.

Lemma weakening_compose {P} : forall (Γ' : ctx P) Γ'' σ',
    {{ Γ' ⊢w σ' : Γ'' }} ->
    forall Γ σ,
      {{ Γ ⊢w σ : Γ' }} ->
      {{ Γ ⊢w σ' ∘ σ : Γ'' }}.
Proof with mautosolve.
  induction 1; intros.
  - gen_presup H.
    assert {{ ⊢ Γ ⊆ Γ' }} by mauto.
    eapply weakening_resp_equiv with (σ := σ0); [mauto 2 |].
    transitivity {{{ Id ∘ σ0 }}}...
  - saturate_weakening_escape.
    gen_presups.
    eapply wk_p; eauto.
    transitivity {{{ (Wk ∘ τ) ∘ σ0 }}}; mauto 4.
Qed.

#[export]
Hint Resolve weakening_compose : mcpts.

Lemma weakening_id {P} : forall (Γ : ctx P),
    {{ ⊢ Γ }} ->
    {{ Γ ⊢w Id : Γ }}.
Proof. mauto. Qed.

Lemma weakening_wk {P} : forall (Γ : ctx P) A,
    {{ ⊢ Γ, A }} ->
    {{ Γ, A ⊢w Wk : Γ }}.
Proof.
  intros.
  eapply wk_p; mauto 3.
  econstructor; mauto 3.
Qed.

#[export]
Hint Resolve weakening_id weakening_wk : mcpts.



Lemma var_weaken_gen {P} : forall (Γ' : ctx P) (σ : sub P) (Γ : ctx P),
    {{ Γ' ⊢w σ : Γ }} ->
    forall Γ1 Γ2 A0,
      Γ = Γ1 ++ A0 :: Γ2 ->
      {{ Γ' ⊢ #(length Γ1)[σ] ≈ #(length Γ' - length Γ2 - 1) : ^(iter (S (length Γ1)) (fun A => {{{ A[Wk] }}}) A0)[σ] }}.
Proof.
  induction 1; intros; subst; gen_presups.
  - pose proof (app_ctx_vlookup _ _ _ _ ltac:(eassumption) eq_refl) as Hvar.
    pose proof (app_ctx_lookup Γ1 A0 Γ2 (length Γ1) ltac:(reflexivity)).
    assert {{ ⊢ ^ (app Γ1 {{{ Γ2, A0 }}}) }} by mauto.
    pose proof (presup_ctx_lookup_typ H1 H0).
    assert {{ ^(app Γ1 {{{ Γ2, A0 }}}) ⊢ ^(iter (S (length Γ1)) (fun T : exp P => {{{ T[Wk] }}}) A0) }} by (eapply presup_wf_exp; mauto).
    clear_dups.
    apply wf_sub_id_inversion in Hτ.
    pose proof (wf_ctx_subtyp_length Hτ).
    transitivity {{{ #(length Γ1)[^(@a_id P)] }}}; mauto 3.
    replace (length Γ) with (length (Γ1 ++ {{{ Γ2, A0 }}})) by lia.
    rewrite var_arith.
    eapply wf_exp_eq_conv'; [eapply wf_exp_eq_sub_id; mauto 3 |].
    transitivity {{{ ^(iter (S (length Γ1)) (fun T : exp P => {{{ T[Wk] }}}) A0)[Id] }}}; mauto.

  - pose proof (app_ctx_vlookup _ _ _ _ HΓ'0 eq_refl) as Hvar.
    pose proof (app_ctx_lookup Γ1 A0 Γ2 _ eq_refl).
    clear_dups.
    assert {{ ⊢ Γ', A }} by mauto 3.
    assert {{ Γ', A ⊢s Wk : ^(Γ1 ++ {{{ Γ2, A0 }}}) }} by mauto 3.
    transitivity {{{ #(length Γ1)[Wk∘τ] }}}; [mauto 4 |].
    assert {{ Γ ⊢ ^ (iter (S (length Γ1)) (fun A1 : exp P => {{{ A1[Wk] }}}) A0)[Wk∘τ] ≈ ^ (iter (S (length Γ1)) (fun A1 : exp P => {{{ A1[Wk] }}}) A0)[σ] }} by mauto 4.
    eapply wf_exp_eq_conv'; mauto 2.

    etransitivity; [eapply wf_exp_eq_sub_compose; mauto 3 |].
    pose proof (wf_ctx_subtyp_length H0).
    assert {{ Γ ⊢ ^ (iter (S (length Γ1)) (fun A1 : exp P => {{{ A1[Wk] }}}) A0)[Wk][τ] ≈ ^ (iter (S (length Γ1)) (fun A1 : exp P => {{{ A1[Wk] }}}) A0)[Wk∘τ] }} by mauto 4.
    eapply wf_exp_eq_conv'; mauto 2.

    deepexec (@wf_ctx_sub_ctx_lookup P) ltac:(fun H => destruct H as [Γ1' [? [Γ2' [? [-> [? [-> []]]]]]]]).
    repeat rewrite List.length_app in *.

    etransitivity.
    + assert {{ ⊢ ^ (app Γ1' {{{ Γ2',x }}}) }} by mauto 3.
      eapply wf_exp_eq_sub_cong; [| eapply wf_exp_eq_conv |mauto 3];
        mauto 3.
        
    + replace (length Γ1) with (length Γ1') in * by lia.
      clear_refl_eqs.
      replace (length Γ2) with (length Γ2') by (simpl in *; lia).
      eapply wf_exp_eq_conv.
      * eapply IHweakening with (Γ1 := A :: _).
        reflexivity.
      * assert {{ ^(app Γ1' {{{ Γ2', x }}}), A ⊢s Wk : ^(app Γ1' {{{ Γ2', x }}}) }} by mauto 3.
        mauto 4.
      * eapply wf_typ_subtyp_sub; mauto 3.
        eapply wf_typ_subtyp_sub; mauto 3.
Qed.
