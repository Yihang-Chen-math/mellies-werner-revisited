(* End-to-end results for ORDINARY (unlabeled) PTS:
   repaired generic theorem (Generic.v) + models (ModelF.v, ModelCC.v, ModelECC.v)
   + Section 7 (Loose.v, Lift.v), which holds for EVERY PTS (no uniqueness of types). *)
From Stdlib Require Import List Arith Lia.
From MW Require Import Syntax Meta Loose Lift Morph ModelF ModelCC ModelECC ModelECCw.
Import ListNotations.

(* every well-typed term of ordinary System F, and its type, is beta-SN *)
Theorem F_SN_unlabeled G t T : utyp fax frl G t T -> USN t /\ USN T.
Proof. exact (unlabeled_SN fax frl F_SN G t T). Qed.

(* every well-typed term of the ordinary Calculus of Constructions, and its type, is beta-SN *)
Theorem CC_SN_unlabeled G t T : utyp cax crl G t T -> USN t /\ USN T.
Proof. exact (unlabeled_SN cax crl CC_SN G t T). Qed.

(* ---------- anti-vacuity: the ordinary typing relations are inhabited ---------- *)

Definition polyIdU : uterm fsort := ULam (USrt Star) (ULam (UVar 0) (UVar 0)).
Definition polyIdTU : uterm fsort := UPi (USrt Star) (UPi (UVar 0) (UVar 1)).

Lemma polyIdU_typed : utyp fax frl [] polyIdU polyIdTU.
Proof.
  assert (H0 : utyp fax frl [] (USrt Star) (USrt Box)) by (constructor; [constructor | split; reflexivity]).
  assert (W1 : uwf fax frl [USrt Star]) by (econstructor; exact H0).
  assert (H1 : utyp fax frl [USrt Star] (UVar 0) (USrt Star))
    by (apply (u_var fax frl [USrt Star] 0 (USrt Star)); [exact W1 | reflexivity]).
  assert (W2 : uwf fax frl [UVar 0; USrt Star]) by (econstructor; exact H1).
  assert (H2 : utyp fax frl [UVar 0; USrt Star] (UVar 1) (USrt Star))
    by (apply (u_var fax frl [UVar 0; USrt Star] 1 (USrt Star)); [exact W2 | reflexivity]).
  assert (HP1 : utyp fax frl [USrt Star] (UPi (UVar 0) (UVar 1)) (USrt Star))
    by (apply (u_pi fax frl _ _ _ Star Star Star); [split; reflexivity | exact H1 | exact H2]).
  assert (HP : utyp fax frl [] polyIdTU (USrt Star))
    by (apply (u_pi fax frl _ _ _ Box Star Star); [split; reflexivity | exact H0 | exact HP1]).
  apply (u_lam fax frl _ _ _ _ Star); [exact HP|].
  apply (u_lam fax frl _ _ _ _ Star); [exact HP1|].
  apply (u_var fax frl [UVar 0; USrt Star] 0 (UVar 0)); [exact W2 | reflexivity].
Qed.

Corollary polyIdU_SN : USN polyIdU.
Proof. exact (proj1 (F_SN_unlabeled _ _ _ polyIdU_typed)). Qed.

(* a type-level beta-redex of ordinary CC: (lambda X:*. X) (Pi Y:*. Y) : * *)
Definition idK : uterm csort := ULam (USrt CStar) (UVar 0).
Definition botT : uterm csort := UPi (USrt CStar) (UVar 0).
Definition redexU : uterm csort := UApp idK botT.

Lemma redexU_typed : utyp cax crl [] redexU (USrt CStar).
Proof.
  assert (H0 : utyp cax crl [] (USrt CStar) (USrt CBox)) by (constructor; [constructor | split; reflexivity]).
  assert (W1 : uwf cax crl [USrt CStar]) by (econstructor; exact H0).
  assert (H1 : utyp cax crl [USrt CStar] (USrt CStar) (USrt CBox)) by (constructor; [exact W1 | split; reflexivity]).
  assert (HV : utyp cax crl [USrt CStar] (UVar 0) (USrt CStar))
    by (apply (u_var cax crl [USrt CStar] 0 (USrt CStar)); [exact W1 | reflexivity]).
  assert (HK : utyp cax crl [] (UPi (USrt CStar) (USrt CStar)) (USrt CBox))
    by (apply (u_pi cax crl _ _ _ CBox CBox CBox); [reflexivity | exact H0 | exact H1]).
  assert (HB : utyp cax crl [] botT (USrt CStar))
    by (apply (u_pi cax crl _ _ _ CBox CStar CStar); [reflexivity | exact H0 | exact HV]).
  apply (u_app cax crl [] (USrt CStar) (USrt CStar) idK botT); [| exact HB].
  apply (u_lam cax crl _ _ _ _ CBox); [exact HK | exact HV].
Qed.

Lemma redexU_steps : ustep redexU botT.
Proof. exact (us_beta (USrt CStar) (UVar 0) botT). Qed.

Corollary redexU_SN : USN redexU.
Proof. exact (proj1 (CC_SN_unlabeled _ _ _ redexU_typed)). Qed.

(* ---------- ECC_3 : sorts *, []1, []2, []3 (ModelECC.v) ---------- *)

(* every well-typed term of ordinary ECC_3, and its type, is beta-SN *)
Theorem ECC_SN_unlabeled G t T : utyp eax erl G t T -> USN t /\ USN T.
Proof. exact (unlabeled_SN eax erl ECC_SN G t T). Qed.

(* anti-vacuity: the polymorphic identity over a universe,  Lam A:s. Lam x:A. x : Pi A:s. A -> A,
   typed with the universe-quantifying rules ([]2,[]1,[]2) and ([]3,[]2,[]3) *)
Definition uId (s : esort) : uterm esort := ULam (USrt s) (ULam (UVar 0) (UVar 0)).
Definition uIdT (s : esort) : uterm esort := UPi (USrt s) (UPi (UVar 0) (UVar 1)).

Lemma uId_typed s s' : eax s s' -> erl s s s -> erl s' s s' -> utyp eax erl [] (uId s) (uIdT s).
Proof.
  intros Ha Hr1 Hr2.
  assert (H0 : utyp eax erl [] (USrt s) (USrt s')) by (constructor; [constructor | exact Ha]).
  assert (W1 : uwf eax erl [USrt s]) by (econstructor; exact H0).
  assert (H1 : utyp eax erl [USrt s] (UVar 0) (USrt s))
    by (apply (u_var eax erl [USrt s] 0 (USrt s)); [exact W1 | reflexivity]).
  assert (W2 : uwf eax erl [UVar 0; USrt s]) by (econstructor; exact H1).
  assert (H2 : utyp eax erl [UVar 0; USrt s] (UVar 1) (USrt s))
    by (apply (u_var eax erl [UVar 0; USrt s] 1 (USrt s)); [exact W2 | reflexivity]).
  assert (HP1 : utyp eax erl [USrt s] (UPi (UVar 0) (UVar 1)) (USrt s))
    by (apply (u_pi eax erl _ _ _ s s s); [exact Hr1 | exact H1 | exact H2]).
  assert (HP : utyp eax erl [] (uIdT s) (USrt s'))
    by (apply (u_pi eax erl _ _ _ s' s s'); [exact Hr2 | exact H0 | exact HP1]).
  apply (u_lam eax erl _ _ _ _ s'); [exact HP|].
  apply (u_lam eax erl _ _ _ _ s); [exact HP1|].
  apply (u_var eax erl [UVar 0; USrt s] 0 (UVar 0)); [exact W2 | reflexivity].
Qed.

Lemma uId1_typed : utyp eax erl [] (uId EB1) (uIdT EB1).
Proof. apply (uId_typed EB1 EB2); reflexivity. Qed.
Lemma uId2_typed : utyp eax erl [] (uId EB2) (uIdT EB2).
Proof. apply (uId_typed EB2 EB3); reflexivity. Qed.

(* (Lam A:[]1. Lam x:A. x) *   and   (Lam K:[]2. Lam x:K. x) []1 : well-typed beta-redexes *)
Definition uRedex1 : uterm esort := UApp (uId EB1) (USrt EStar).
Definition uRedex2 : uterm esort := UApp (uId EB2) (USrt EB1).

Lemma uRedex1_typed : utyp eax erl [] uRedex1 (UPi (USrt EStar) (USrt EStar)).
Proof.
  exact (u_app eax erl [] _ _ _ _ uId1_typed (u_sort eax erl [] EStar EB1 (uwf_nil eax erl) Logic.I)).
Qed.
Lemma uRedex2_typed : utyp eax erl [] uRedex2 (UPi (USrt EB1) (USrt EB1)).
Proof.
  exact (u_app eax erl [] _ _ _ _ uId2_typed (u_sort eax erl [] EB1 EB2 (uwf_nil eax erl) Logic.I)).
Qed.

Lemma uRedex1_steps : ustep uRedex1 (ULam (USrt EStar) (UVar 0)).
Proof. exact (us_beta (USrt EB1) (ULam (UVar 0) (UVar 0)) (USrt EStar)). Qed.
Lemma uRedex2_steps : ustep uRedex2 (ULam (USrt EB1) (UVar 0)).
Proof. exact (us_beta (USrt EB2) (ULam (UVar 0) (UVar 0)) (USrt EB1)). Qed.

Corollary uRedex1_SN : USN uRedex1.
Proof. exact (proj1 (ECC_SN_unlabeled _ _ _ uRedex1_typed)). Qed.
Corollary uRedex2_SN : USN uRedex2.
Proof. exact (proj1 (ECC_SN_unlabeled _ _ _ uRedex2_typed)). Qed.

(* ---------- a NON-functional PTS violating the paper's Assumption (Lift.v: s4) ----------
   sorts {*, []1, []2, Tri},  * : []1,  * : []2,  []1 : Tri,  []2 : Tri,  rule ([]1, Tri, Tri).
   Uniqueness of types fails ([uniq_fails]) and the paper's Lemma 15 is false ([lemma15_fails]),
   so the paper's Corollary 2 does not apply.  Labeled SN comes from the morphism into full ECC
   ([]1, []2 |-> []_1,  Tri |-> []_2); unlabeled SN then from the uniqueness-free lifting. *)

Definition phi4 (s : s4) : wsort :=
  match s with Star4 => WStar | Box1 => WBox 0 | Box2 => WBox 0 | Tri => WBox 1 end.
Lemma phi4_ax s1 s2 : ax4 s1 s2 -> wax (phi4 s1) (phi4 s2).
Proof. destruct 1; cbn; first [exact Logic.I | reflexivity]. Qed.
Lemma phi4_rl s1 s2 s3 : rl4 s1 s2 s3 -> wrl (phi4 s1) (phi4 s2) (phi4 s3).
Proof. destruct 1; reflexivity. Qed.

Theorem s4_SN : forall G a T, typ ax4 rl4 G a T -> SN a.
Proof. exact (SN_morph phi4 ax4 rl4 wax wrl phi4_ax phi4_rl ECCw_SN). Qed.

Theorem s4_SN_unlabeled G t T : utyp ax4 rl4 G t T -> USN t /\ USN T.
Proof. exact (unlabeled_SN ax4 rl4 s4_SN G t T). Qed.

(* anti-vacuity: one unlabeled term with two non-convertible types, covered by the theorem *)
Definition k4 : uterm s4 := ULam (USrt Star4) (USrt Star4).

Lemma k4_two_types : utyp ax4 rl4 [] k4 (UPi (USrt Star4) (USrt Box1)) /\
  utyp ax4 rl4 [] k4 (UPi (USrt Star4) (USrt Box2)) /\
  ~ uconv (UPi (USrt Star4) (USrt Box1)) (UPi (USrt Star4) (USrt Box2)).
Proof.
  assert (H0 : utyp ax4 rl4 [] (USrt Star4) (USrt Box1)) by (constructor; constructor).
  assert (W1 : uwf ax4 rl4 [USrt Star4]) by (econstructor; exact H0).
  split; [|split].
  - apply (u_lam ax4 rl4 _ _ _ _ Tri).
    + apply (u_pi ax4 rl4 _ _ _ Box1 Tri Tri); [constructor | exact H0 | constructor; [exact W1 | constructor]].
    + constructor; [exact W1 | constructor].
  - apply (u_lam ax4 rl4 _ _ _ _ Tri).
    + apply (u_pi ax4 rl4 _ _ _ Box1 Tri Tri); [constructor | exact H0 | constructor; [exact W1 | constructor]].
    + constructor; [exact W1 | constructor].
  - intro H. apply upi_inj in H. destruct H as [_ H]. apply usrt_inj in H. discriminate.
Qed.

Corollary k4_SN : USN k4.
Proof. exact (proj1 (s4_SN_unlabeled _ _ _ (proj1 k4_two_types))). Qed.

(* ---------- full ECC: all levels, one Rocq universe (ModelECCw.v) ---------- *)

(* every well-typed term of ordinary ECC_omega (sorts *, []_1, []_2, ...), and its type, is beta-SN *)
Theorem ECCw_SN_unlabeled G t T : utyp wax wrl G t T -> USN t /\ USN T.
Proof. exact (unlabeled_SN wax wrl ECCw_SN G t T). Qed.

(* anti-vacuity at an arbitrary level: Lam K:[]_{n+1}. Lam x:K. x : Pi K:[]_{n+1}. K -> K,
   typed with the rule ([]_{n+2}, []_{n+1}, []_{n+2}), and its application to []_n *)
Definition wId (s : wsort) : uterm wsort := ULam (USrt s) (ULam (UVar 0) (UVar 0)).
Definition wIdT (s : wsort) : uterm wsort := UPi (USrt s) (UPi (UVar 0) (UVar 1)).

Lemma wId_typed n : utyp wax wrl [] (wId (WBox n)) (wIdT (WBox n)).
Proof.
  assert (Hr1 : wrl (WBox n) (WBox n) (WBox n)) by (unfold wrl; f_equal; lia).
  assert (Hr2 : wrl (WBox (S n)) (WBox n) (WBox (S n))).
  { unfold wrl. f_equal. lia. }
  assert (H0 : utyp wax wrl [] (USrt (WBox n)) (USrt (WBox (S n)))) by (constructor; [constructor | reflexivity]).
  assert (W1 : uwf wax wrl [USrt (WBox n)]) by (econstructor; exact H0).
  assert (H1 : utyp wax wrl [USrt (WBox n)] (UVar 0) (USrt (WBox n)))
    by (apply (u_var wax wrl [USrt (WBox n)] 0 (USrt (WBox n))); [exact W1 | reflexivity]).
  assert (W2 : uwf wax wrl [UVar 0; USrt (WBox n)]) by (econstructor; exact H1).
  assert (H2 : utyp wax wrl [UVar 0; USrt (WBox n)] (UVar 1) (USrt (WBox n)))
    by (apply (u_var wax wrl [UVar 0; USrt (WBox n)] 1 (USrt (WBox n))); [exact W2 | reflexivity]).
  assert (HP1 : utyp wax wrl [USrt (WBox n)] (UPi (UVar 0) (UVar 1)) (USrt (WBox n)))
    by (apply (u_pi wax wrl _ _ _ (WBox n) (WBox n) (WBox n)); [exact Hr1 | exact H1 | exact H2]).
  assert (HP : utyp wax wrl [] (wIdT (WBox n)) (USrt (WBox (S n))))
    by (apply (u_pi wax wrl _ _ _ (WBox (S n)) (WBox n) (WBox (S n))); [exact Hr2 | exact H0 | exact HP1]).
  apply (u_lam wax wrl _ _ _ _ (WBox (S n))); [exact HP|].
  apply (u_lam wax wrl _ _ _ _ (WBox n)); [exact HP1|].
  apply (u_var wax wrl [UVar 0; USrt (WBox n)] 0 (UVar 0)); [exact W2 | reflexivity].
Qed.

(* (Lam K:[]_{n+2}. Lam x:K. x) []_{n+1} : a beta-redex at level n+3, for every n *)
Definition wRedex (n : nat) : uterm wsort := UApp (wId (WBox (S n))) (USrt (WBox n)).

Lemma wRedex_typed n : utyp wax wrl [] (wRedex n) (UPi (USrt (WBox n)) (USrt (WBox n))).
Proof.
  exact (u_app wax wrl [] _ _ _ _ (wId_typed (S n))
           (u_sort wax wrl [] (WBox n) (WBox (S n)) (uwf_nil wax wrl) eq_refl)).
Qed.

Lemma wRedex_steps n : ustep (wRedex n) (ULam (USrt (WBox n)) (UVar 0)).
Proof. exact (us_beta (USrt (WBox (S n))) (ULam (UVar 0) (UVar 0)) (USrt (WBox n))). Qed.

Corollary wRedex_SN n : USN (wRedex n).
Proof. exact (proj1 (ECCw_SN_unlabeled _ _ _ (wRedex_typed n))). Qed.

