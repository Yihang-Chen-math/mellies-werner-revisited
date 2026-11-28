(* Labeled PTS with tight beta-reduction, de Bruijn indices. *)
From Stdlib Require Import Arith Lia List FunctionalExtensionality.
Import ListNotations.

Section Syntax.
Context {sort : Type}.

Inductive term : Type :=
| Srt (s : sort)
| Var (n : nat)
| Pi (A B : term)            (* B binds one variable *)
| Lam (A B b : term)         (* label Pi A B ; B and b bind one variable *)
| App (A B a c : term).      (* label Pi A B ; B binds one variable *)

Definition scons {X : Type} (x : X) (f : nat -> X) : nat -> X :=
  fun n => match n with 0 => x | S m => f m end.

Definition upren (xi : nat -> nat) : nat -> nat := scons 0 (fun n => S (xi n)).

Fixpoint ren (xi : nat -> nat) (t : term) : term :=
  match t with
  | Srt s => Srt s
  | Var n => Var (xi n)
  | Pi A B => Pi (ren xi A) (ren (upren xi) B)
  | Lam A B b => Lam (ren xi A) (ren (upren xi) B) (ren (upren xi) b)
  | App A B a c => App (ren xi A) (ren (upren xi) B) (ren xi a) (ren xi c)
  end.

Definition up (sg : nat -> term) : nat -> term := scons (Var 0) (fun n => ren S (sg n)).

Fixpoint subst (sg : nat -> term) (t : term) : term :=
  match t with
  | Srt s => Srt s
  | Var n => sg n
  | Pi A B => Pi (subst sg A) (subst (up sg) B)
  | Lam A B b => Lam (subst sg A) (subst (up sg) B) (subst (up sg) b)
  | App A B a c => App (subst sg A) (subst (up sg) B) (subst sg a) (subst sg c)
  end.

Definition beta (c : term) : nat -> term := scons c Var.
Definition lift (k : nat) : term -> term := ren (fun n => k + n).

(* ---------- substitution algebra ---------- *)

Lemma upren_comp xi zeta :
  (fun n => upren xi (upren zeta n)) = upren (fun n => xi (zeta n)).
Proof. apply functional_extensionality; intros [|n]; reflexivity. Qed.

Lemma ren_ren t : forall xi zeta, ren xi (ren zeta t) = ren (fun n => xi (zeta n)) t.
Proof.
  induction t; intros; cbn;
    try rewrite IHt1; try rewrite IHt2; try rewrite IHt3; try rewrite IHt4;
    try rewrite upren_comp; reflexivity.
Qed.

Lemma up_ren xi sg :
  (fun n => ren (upren xi) (up sg n)) = up (fun n => ren xi (sg n)).
Proof.
  apply functional_extensionality; intros [|n]; cbn; [reflexivity|].
  rewrite !ren_ren. reflexivity.
Qed.

Lemma ren_subst t : forall xi sg, ren xi (subst sg t) = subst (fun n => ren xi (sg n)) t.
Proof.
  induction t; intros; cbn;
    try rewrite IHt1; try rewrite IHt2; try rewrite IHt3; try rewrite IHt4;
    try rewrite up_ren; reflexivity.
Qed.

Lemma up_upren sg xi :
  (fun n => up sg (upren xi n)) = up (fun n => sg (xi n)).
Proof. apply functional_extensionality; intros [|n]; reflexivity. Qed.

Lemma subst_ren t : forall sg xi, subst sg (ren xi t) = subst (fun n => sg (xi n)) t.
Proof.
  induction t; intros; cbn;
    try rewrite IHt1; try rewrite IHt2; try rewrite IHt3; try rewrite IHt4;
    try rewrite up_upren; reflexivity.
Qed.

Lemma up_subst sg tau :
  (fun n => subst (up sg) (up tau n)) = up (fun n => subst sg (tau n)).
Proof.
  apply functional_extensionality; intros [|n]; cbn; [reflexivity|].
  rewrite subst_ren, ren_subst. reflexivity.
Qed.

Lemma subst_subst t : forall sg tau,
  subst sg (subst tau t) = subst (fun n => subst sg (tau n)) t.
Proof.
  induction t; intros; cbn;
    try rewrite IHt1; try rewrite IHt2; try rewrite IHt3; try rewrite IHt4;
    try rewrite up_subst; reflexivity.
Qed.

Lemma up_var : up Var = Var.
Proof. apply functional_extensionality; intros [|n]; reflexivity. Qed.

Lemma subst_id t : subst Var t = t.
Proof.
  induction t; cbn; rewrite ?up_var;
    try rewrite IHt1; try rewrite IHt2; try rewrite IHt3; try rewrite IHt4; reflexivity.
Qed.

Lemma subst_beta_shift x u : subst (beta x) (ren S u) = u.
Proof. rewrite subst_ren. apply subst_id. Qed.

Lemma beta_comm sg c b :
  subst sg (subst (beta c) b) = subst (beta (subst sg c)) (subst (up sg) b).
Proof.
  rewrite !subst_subst. f_equal.
  apply functional_extensionality; intros [|n]; cbn; [reflexivity|].
  symmetry. apply subst_beta_shift.
Qed.

Lemma beta_up c sg b : subst (beta c) (subst (up sg) b) = subst (scons c sg) b.
Proof.
  rewrite subst_subst. f_equal.
  apply functional_extensionality; intros [|n]; cbn; [reflexivity|].
  apply subst_beta_shift.
Qed.

(* ---------- tight reduction ---------- *)

Inductive step : term -> term -> Prop :=
| st_beta A B b c : step (App A B (Lam A B b) c) (subst (beta c) b)
| st_pi1 A A' B : step A A' -> step (Pi A B) (Pi A' B)
| st_pi2 A B B' : step B B' -> step (Pi A B) (Pi A B')
| st_lam1 A A' B b : step A A' -> step (Lam A B b) (Lam A' B b)
| st_lam2 A B B' b : step B B' -> step (Lam A B b) (Lam A B' b)
| st_lam3 A B b b' : step b b' -> step (Lam A B b) (Lam A B b')
| st_app1 A A' B a c : step A A' -> step (App A B a c) (App A' B a c)
| st_app2 A B B' a c : step B B' -> step (App A B a c) (App A B' a c)
| st_app3 A B a a' c : step a a' -> step (App A B a c) (App A B a' c)
| st_app4 A B a c c' : step c c' -> step (App A B a c) (App A B a c').

Inductive red : term -> term -> Prop :=
| red_refl t : red t t
| red_step t u v : step t u -> red u v -> red t v.

Inductive SN (t : term) : Prop :=
| SNi : (forall u, step t u -> SN u) -> SN t.

Lemma step_subst t u : step t u -> forall sg, step (subst sg t) (subst sg u).
Proof.
  induction 1; intros; cbn; try (constructor; auto; fail).
  rewrite beta_comm. constructor.
Qed.

Lemma SN_subst_inv sg t : SN (subst sg t) -> SN t.
Proof.
  intro H. remember (subst sg t) as u eqn:E. revert t E.
  induction H as [u _ IH]; intros t ->.
  constructor; intros t' Hs. eapply IH; [apply step_subst; exact Hs | reflexivity].
Qed.

Lemma SN_Pi_inv A B : SN (Pi A B) -> SN A /\ SN B.
Proof.
  intro H. remember (Pi A B) as u eqn:E. revert A B E.
  induction H as [u _ IH]; intros A B ->. split; constructor; intros t Hs.
  - eapply (proj1 (IH _ (st_pi1 _ _ B Hs) _ _ eq_refl)).
  - eapply (proj2 (IH _ (st_pi2 A _ _ Hs) _ _ eq_refl)).
Qed.

Lemma SN_Pi A B : SN A -> SN B -> SN (Pi A B).
Proof.
  intro HA; revert B. induction HA as [A HA IHA]; intros B HB.
  induction HB as [B HB IHB]. constructor; intros u Hs; inversion Hs; subst.
  - apply IHA; [assumption | constructor; exact HB].
  - apply IHB; assumption.
Qed.

(* ---------- typing (system |-+ : application carries a well-formedness premise) ---------- *)

Variable ax : sort -> sort -> Prop.
Variable rl : sort -> sort -> sort -> Prop.

Inductive typ : list term -> term -> term -> Prop :=
| t_sort G s1 s2 : wf G -> ax s1 s2 -> typ G (Srt s1) (Srt s2)
| t_var G n A : wf G -> nth_error G n = Some A -> typ G (Var n) (lift (S n) A)
| t_pi G A B s1 s2 s3 : rl s1 s2 s3 -> typ G A (Srt s1) -> typ (A :: G) B (Srt s2) ->
    typ G (Pi A B) (Srt s3)
| t_lam G A B b s : typ G (Pi A B) (Srt s) -> typ (A :: G) b B -> typ G (Lam A B b) (Pi A B)
| t_app G A B a c s : typ G a (Pi A B) -> typ G c A -> typ G (Pi A B) (Srt s) ->
    typ G (App A B a c) (subst (beta c) B)
| t_conv G a A B s : typ G a A -> typ G B (Srt s) -> red A B \/ red B A -> typ G a B
with wf : list term -> Prop :=
| wf_nil : wf []
| wf_cons G A s : typ G A (Srt s) -> wf (A :: G).

Scheme typ_mut := Minimality for typ Sort Prop
with wf_mut := Minimality for wf Sort Prop.

End Syntax.

Arguments term : clear implicits.
