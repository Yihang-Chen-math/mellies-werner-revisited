(* The axioms behind the main results.  All of them are from Rocq's standard library:
   classical logic (classic), extensionality (functional / propositional), and description /
   choice (constructive_definite_description, constructive_indefinite_description).
   No axiom is declared in this development. *)
From MW Require Import Generic Loose Lift ModelF ModelCC ModelECC ModelECCw Final.

(* the repaired generic theorem (any model) and the lifting to ordinary PTS (any PTS) *)
Print Assumptions typed_SN.
Print Assumptions unlabeled_SN.

(* labeled systems *)
Print Assumptions F_SN.
Print Assumptions CC_SN.
Print Assumptions ECC_SN.
Print Assumptions ECCw_SN.

(* ordinary (unlabeled) systems *)
Print Assumptions F_SN_unlabeled.
Print Assumptions CC_SN_unlabeled.
Print Assumptions ECC_SN_unlabeled.
Print Assumptions ECCw_SN_unlabeled.
Print Assumptions s4_SN_unlabeled.

(* the counterexample to the paper's Lemma 15 without uniqueness of types *)
Print Assumptions lemma15_fails.
