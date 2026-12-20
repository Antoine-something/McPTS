From Stdlib Require Import RelationClasses.
From Sumatra Require Import Modes Multiplicity Contexts Semiring SemiringContext.

Class ZeroProduct R `{Semiring R} := {
  zero_product : forall r s, sr_mul r s = sr_zero -> r = sr_zero \/ s = sr_zero
  }.

Class NonSingular R `{Semiring R} := {
  non_singular : sr_one <> sr_zero
}.


Record PtsSig : Type :=
  mkPtsSig {
      St :> Set;
      (** Typing and subtyping axioms *)
      Ax_typ : St -> St -> Prop;
      Ax_sub : St -> St -> Prop;
      (** Rules for type constructors *)
      Ru_pi : St -> St -> St -> Set;
      Ru_nat : St -> Set;
      (** Resource algebra *)
      R : Set;
      SR : Semiring R;
      MO : Type;
      MS : ModeSystem MO;
      m : MO;
      (* Decidability and zero product *)
      DZ :: @DecZero R Scaling.MA;
      ZP :: @ZeroProduct R SR;
      NS :: @NonSingular R SR 
    }.

Existing Instance SR.
Existing Instance MS.
#[export] Instance MA_of_sig (P : PtsSig) : MultAlgebra (R P) := Scaling.MA.
#[export] Instance SR_of_sig (P : PtsSig) : Semiring (R P) := SR P.

(** Reflexive transitive close of Ax_sub *)
Inductive st_subtyp {P : PtsSig} : P -> P -> Prop :=
| st_subtyp_refl : forall s, st_subtyp s s
| st_subtyp_trans : forall s1 s2 s3, Ax_sub P s1 s2 -> st_subtyp s2 s3 ->
                                st_subtyp s1 s3.
#[export]
Hint Constructors st_subtyp : mcpts.

#[export]
Instance st_Subtyp_reflexive {P} : Reflexive (@st_subtyp P).
Proof.
  intros x; econstructor.
Qed.

#[export]
Instance st_subtyp_transtive {P} : Transitive (@st_subtyp P).
Proof.
  induction 1; intros; eauto.
  econstructor; eauto.
Qed.

(** Sort options, used in the soundness proof *)
(* We cannot use Rocq's option type because St is defined in Set and 'option' expects something in Type *)
Inductive SortOption (P : PtsSig) : Type :=
| so_None : SortOption P
| so_Some : P -> SortOption P.

Arguments so_None {P}.
Arguments so_Some {P} s.
