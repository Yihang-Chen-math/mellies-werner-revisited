(* Anti-vacuity guard: the polymorphic identity is typable in the ORIGINAL system typ0
   for System F, so F_SN0 is not about an empty relation. *)
From Stdlib Require Import List.
From MW Require Import Syntax Meta Generic ModelF.
Import ListNotations.

Definition polyId : term fsort := Lam (Srt Star) (Pi (Var 0) (Var 1)) (Lam (Var 0) (Var 1) (Var 0)).
Definition polyTy : term fsort := Pi (Srt Star) (Pi (Var 0) (Var 1)).

Lemma polyId_typed : typ0 fax frl [] polyId polyTy.
Proof.
  assert (H0 : typ0 fax frl [] (Srt Star) (Srt Box)) by (constructor; [constructor | split; reflexivity]).
  assert (W1 : wf0 fax frl [Srt Star]) by (econstructor; exact H0).
  assert (H1 : typ0 fax frl [Srt Star] (Var 0) (Srt Star)) by exact (o_var fax frl _ 0 (Srt Star) W1 eq_refl).
  assert (W2 : wf0 fax frl [Var 0; Srt Star]) by (econstructor; exact H1).
  assert (H2 : typ0 fax frl [Var 0; Srt Star] (Var 1) (Srt Star))
    by exact (o_var fax frl _ 1 (Srt Star) W2 eq_refl).
  assert (HP1 : typ0 fax frl [Srt Star] (Pi (Var 0) (Var 1)) (Srt Star))
    by (apply (o_pi fax frl _ _ _ Star Star Star); [split; reflexivity | exact H1 | exact H2]).
  assert (HP0 : typ0 fax frl [] polyTy (Srt Star))
    by (apply (o_pi fax frl _ _ _ Box Star Star); [split; reflexivity | exact H0 | exact HP1]).
  apply (o_lam fax frl _ _ _ _ Star HP0).
  apply (o_lam fax frl _ _ _ _ Star HP1).
  exact (o_var fax frl _ 0 (Var 0) W2 eq_refl).
Qed.

Lemma polyId_SN : SN polyId.
Proof. exact (F_SN0 _ _ _ polyId_typed). Qed.
