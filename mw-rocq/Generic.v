(* Generic SN theorem for labeled PTS from a (repaired) Mellies-Werner model. *)
From Stdlib Require Import Arith Lia List FunctionalExtensionality ClassicalDescription.
From MW Require Import Syntax Meta.
Import ListNotations.

Section Generic.
Context {sort : Type} (ax : sort -> sort -> Prop) (rl : sort -> sort -> sort -> Prop).
Local Abbreviation term := (term sort).

(* ================= reducibility candidates ================= *)

Definition neutral (t : term) : Prop := match t with Lam _ _ _ => False | _ => True end.

Record CR (P : term -> Prop) : Prop := {
  cr1 : forall t, P t -> SN t;
  cr2 : forall t u, P t -> step t u -> P u;
  cr3 : forall t, neutral t -> (forall u, step t u -> P u) -> P t }.

Lemma CR_var P n : CR P -> P (Var n).
Proof. intro H. apply (cr3 _ H); [exact I|]. intros u Hs; inversion Hs. Qed.

Lemma CR_SN : CR (@SN sort).
Proof.
  split.
  - auto.
  - intros t u [H] Hs. auto.
  - intros t _ H. constructor. exact H.
Qed.

(* ================= model data and conditions ================= *)

Variable Idx : Type.
Variable V : Type.
Variable vd : V.

Record LSet := mkL { car : V -> Prop; rlz : term -> V -> Prop }.
Definition LDummy : LSet := mkL (fun _ => False) (fun _ _ => False).
Definition Sat (X : LSet) : Prop :=
  (exists a, car X a) /\ forall a, car X a -> CR (fun t => rlz X t a).

Variable Up : sort -> LSet -> Prop.
Variable Down : sort -> LSet.
Variable cong : Idx -> sort -> LSet -> LSet -> Prop.
Variable eqv : Idx -> sort -> V -> V -> Prop.
Variable up : V -> LSet.
Variable down : LSet -> V.
Variable PiD : LSet -> (V -> LSet) -> LSet.
Variable lamD : LSet -> (V -> LSet) -> (V -> V) -> V.
Variable appU : LSet -> (V -> LSet) -> V -> V -> V.

Definition inU X := exists s, Up s X.
Definition inD a := exists s, car (Down s) a.
Definition geqv i a a' :=
  exists s X X', Up s X /\ Up s X' /\ car X a /\ car X' a' /\ eqv i s a a'.
Definition Adm s1 s2 X (Y : V -> LSet) :=
  Up s1 X /\ (forall a, car X a -> Up s2 (Y a)) /\
  (forall i a a', car X a -> car X a' -> eqv i s1 a a' -> cong i s2 (Y a) (Y a')).
Definition Admissible X Y := exists s1 s2 s3, rl s1 s2 s3 /\ Adm s1 s2 X Y.
Definition PiCar X (Y : V -> LSet) (F : V -> V) :=
  (forall a, car X a -> car (Y a) (F a)) /\
  (forall i a a', car X a -> car X a' -> geqv i a a' -> geqv i (F a) (F a')).
Definition PiReal X (Y : V -> LSet) (t : term) (F : V -> V) :=
  forall a b A' B', car X a -> rlz X b a -> SN A' -> SN B' ->
    rlz (Y a) (App A' B' t b) (F a).
Definition PairCong i s1 s2 X (Y : V -> LSet) X' (Y' : V -> LSet) :=
  cong i s1 X X' /\
  forall a a', car X a -> car X' a' -> eqv i s1 a a' -> cong i s2 (Y a) (Y' a').
Definition FunEqv i s1 s2 X X' (f g : V -> V) :=
  forall a a', car X a -> car X' a' -> eqv i s1 a a' -> eqv i s2 (f a) (g a').

(* (1.1) *)
Hypothesis C11 : forall s X, Up s X -> Sat X.
Hypothesis C11D : forall s a t, car (Down s) a -> (rlz (Down s) t a <-> SN t).
(* (1.2) *)
Hypothesis C12 : forall s1 s2, ax s1 s2 -> Up s2 (Down s1).
(* global up/down, equivalent to per-sort bijections + (4.1)(4.2) *)
Hypothesis up_Up : forall s a, car (Down s) a -> Up s (up a).
Hypothesis down_Down : forall s X, Up s X -> car (Down s) (down X).
Hypothesis up_down : forall X, inU X -> up (down X) = X.
Hypothesis down_up : forall a, inD a -> down (up a) = a.
(* (1.3) with functionality: PiD/lamD/appU are functions of (X,Y) *)
Hypothesis C13 : forall s1 s2 s3 X Y, rl s1 s2 s3 -> Adm s1 s2 X Y -> Up s3 (PiD X Y).
(* lamD : Pi(X,Y) -> PiD X Y is a Lambda-iso with inverse appU *)
Hypothesis Pi_lam_car : forall X Y F,
  Admissible X Y -> PiCar X Y F -> car (PiD X Y) (lamD X Y F).
Hypothesis Pi_beta : forall X Y F a,
  Admissible X Y -> PiCar X Y F -> car X a -> appU X Y (lamD X Y F) a = F a.
Hypothesis Pi_app_car : forall X Y b,
  Admissible X Y -> car (PiD X Y) b -> PiCar X Y (appU X Y b).
Hypothesis Pi_lam_rlz : forall X Y F t,
  Admissible X Y -> PiCar X Y F -> PiReal X Y t F -> rlz (PiD X Y) t (lamD X Y F).
Hypothesis Pi_app_rlz : forall X Y b t,
  Admissible X Y -> car (PiD X Y) b -> rlz (PiD X Y) t b -> PiReal X Y t (appU X Y b).
(* (2.1) (2.2) *)
Hypothesis C21 : forall i s1 s2 X X', Up s1 X -> Up s1 X' -> Up s2 (Down s1) ->
  (cong i s1 X X' <-> eqv i s2 (down X) (down X')).
Hypothesis C22 : forall i s1 s2 X1 X1' X2 X2' a a',
  Up s1 X1 -> Up s1 X1' -> Up s2 X2 -> Up s2 X2' ->
  car X1 a -> car X2 a -> car X1' a' -> car X2' a' -> (eqv i s1 a a' <-> eqv i s2 a a').
(* (3.1) (3.2), stated on pairs *)
Hypothesis C31 : forall i s1 s2 s3 X Y X' Y', rl s1 s2 s3 -> Adm s1 s2 X Y -> Adm s1 s2 X' Y' ->
  PairCong i s1 s2 X Y X' Y' -> cong i s3 (PiD X Y) (PiD X' Y').
Hypothesis C32 : forall i s1 s2 s3 X Y X' Y' b b',
  rl s1 s2 s3 -> Adm s1 s2 X Y -> Adm s1 s2 X' Y' -> PairCong i s1 s2 X Y X' Y' ->
  car (PiD X Y) b -> car (PiD X' Y') b' ->
  (eqv i s3 b b' <-> FunEqv i s1 s2 X X' (appU X Y b) (appU X' Y' b')).
(* reflexivity of the equivalences *)
Hypothesis cong_refl : forall i s X, Up s X -> cong i s X X.
Hypothesis eqv_refl : forall i s X a, Up s X -> car X a -> eqv i s a a.
(* (0) hygiene: Down is injective on top sorts *)
Hypothesis C0 : forall s s', ~ inU (Down s) -> Down s = Down s' -> s = s'.

Lemma geqv_ext i a a' t Z Z' :
  geqv i a a' -> Up t Z -> Up t Z' -> car Z a -> car Z' a' -> eqv i t a a'.
Proof.
  intros [s [X [X' [HX [HX' [Ha [Ha' He]]]]]]] HZ HZ' Hza Hza'.
  exact (proj1 (C22 i s t X X' Z Z' a a' HX HX' HZ HZ' Ha Hza Ha' Hza') He).
Qed.

Lemma geqv_intro i a a' t Z Z' :
  Up t Z -> Up t Z' -> car Z a -> car Z' a' -> eqv i t a a' -> geqv i a a'.
Proof. intros. exists t, Z, Z'. auto. Qed.

(* ================= the interpretation ================= *)

Definition dec (P : Prop) : {P} + {~ P} := excluded_middle_informative P.
Definition oget {A : Type} (d : A) (o : option A) : A :=
  match o with Some x => x | None => d end.

Definition Yof (X : LSet) (rB : V -> option LSet) : V -> LSet :=
  fun a => if dec (car X a) then oget LDummy (rB a) else LDummy.
Definition Fof (X : LSet) (rb : V -> option V) : V -> V :=
  fun a => if dec (car X a) then oget vd (rb a) else vd.
Definition PiOK X rB := (forall a, car X a -> rB a <> None) /\ Admissible X (Yof X rB).
Definition LamOK X rB rb :=
  PiOK X rB /\ (forall a, car X a -> rb a <> None) /\ PiCar X (Yof X rB) (Fof X rb).
Definition AppOK X rB va vc := PiOK X rB /\ car (PiD X (Yof X rB)) va /\ car X vc.

Definition tyPi (oX : option LSet) (rB : V -> option LSet) : option LSet :=
  match oX with
  | Some X => if dec (PiOK X rB) then Some (PiD X (Yof X rB)) else None
  | None => None end.
Definition tmLam oX rB rb : option V :=
  match oX with
  | Some X => if dec (LamOK X rB rb) then Some (lamD X (Yof X rB) (Fof X rb)) else None
  | None => None end.
Definition tmApp oX rB (oa oc : option V) : option V :=
  match oX, oa, oc with
  | Some X, Some va, Some vc =>
      if dec (AppOK X rB va vc) then Some (appU X (Yof X rB) va vc) else None
  | _, _, _ => None end.
Definition upO (ov : option V) : option LSet :=
  match ov with Some v => if dec (inD v) then Some (up v) else None | None => None end.
Definition downO (oX : option LSet) : option V :=
  match oX with Some X => if dec (inU X) then Some (down X) else None | None => None end.

Fixpoint I (t : term) (r : nat -> V) {struct t} : option LSet * option V :=
  match t with
  | Srt s => (Some (Down s), downO (Some (Down s)))
  | Var n => (upO (Some (r n)), Some (r n))
  | Pi A B =>
      let T := tyPi (fst (I A r)) (fun a => fst (I B (scons a r))) in (T, downO T)
  | Lam A B b =>
      let v := tmLam (fst (I A r)) (fun a => fst (I B (scons a r)))
                     (fun a => snd (I b (scons a r))) in (upO v, v)
  | App A B a c =>
      let v := tmApp (fst (I A r)) (fun x => fst (I B (scons x r)))
                     (snd (I a r)) (snd (I c r)) in (upO v, v)
  end.

Definition T_ t r := fst (I t r).
Definition E_ t r := snd (I t r).

Lemma T_Srt s r : T_ (Srt s) r = Some (Down s). Proof. reflexivity. Qed.
Lemma E_Srt s r : E_ (Srt s) r = downO (Some (Down s)). Proof. reflexivity. Qed.
Lemma T_Var n r : T_ (Var n) r = upO (Some (r n)). Proof. reflexivity. Qed.
Lemma E_Var n r : E_ (Var n) r = Some (r n). Proof. reflexivity. Qed.
Lemma T_Pi A B r : T_ (Pi A B) r = tyPi (T_ A r) (fun a => T_ B (scons a r)).
Proof. reflexivity. Qed.
Lemma E_Pi A B r : E_ (Pi A B) r = downO (T_ (Pi A B) r). Proof. reflexivity. Qed.
Lemma E_Lam A B b r : E_ (Lam A B b) r =
  tmLam (T_ A r) (fun a => T_ B (scons a r)) (fun a => E_ b (scons a r)).
Proof. reflexivity. Qed.
Lemma T_Lam A B b r : T_ (Lam A B b) r = upO (E_ (Lam A B b) r). Proof. reflexivity. Qed.
Lemma E_App A B a c r : E_ (App A B a c) r =
  tmApp (T_ A r) (fun x => T_ B (scons x r)) (E_ a r) (E_ c r).
Proof. reflexivity. Qed.
Lemma T_App A B a c r : T_ (App A B a c) r = upO (E_ (App A B a c) r). Proof. reflexivity. Qed.

(* ---- inversion lemmas for the combinators ---- *)

Lemma downO_some oX v : downO oX = Some v -> exists X, oX = Some X /\ inU X /\ v = down X.
Proof.
  unfold downO; destruct oX as [X|]; [|discriminate].
  destruct (dec (inU X)); [|discriminate]. intro H; injection H; intros; subst; eauto.
Qed.

Lemma upO_down X : inU X -> upO (Some (down X)) = Some X.
Proof.
  intro H. unfold upO. destruct (dec (inD (down X))) as [_|n].
  - rewrite up_down; auto.
  - exfalso; apply n. destruct H as [s Hs]. exists s. apply down_Down; auto.
Qed.

Lemma downO_up_some X : inU X -> downO (Some X) = Some (down X).
Proof. intro H. unfold downO. destruct (dec (inU X)); [reflexivity | contradiction]. Qed.

Lemma upO_inD v : inD v -> upO (Some v) = Some (up v).
Proof. intro H. unfold upO. destruct (dec (inD v)); [reflexivity | contradiction]. Qed.

Lemma tyPi_some oX rB P :
  tyPi oX rB = Some P -> exists X, oX = Some X /\ PiOK X rB /\ P = PiD X (Yof X rB).
Proof.
  unfold tyPi; destruct oX as [X|]; [|discriminate].
  destruct (dec (PiOK X rB)); [|discriminate]. intro H; injection H; intros; subst; eauto.
Qed.

Lemma tmLam_some oX rB rb v :
  tmLam oX rB rb = Some v ->
  exists X, oX = Some X /\ LamOK X rB rb /\ v = lamD X (Yof X rB) (Fof X rb).
Proof.
  unfold tmLam; destruct oX as [X|]; [|discriminate].
  destruct (dec (LamOK X rB rb)); [|discriminate]. intro H; injection H; intros; subst; eauto.
Qed.

Lemma tmApp_some oX rB oa oc v :
  tmApp oX rB oa oc = Some v ->
  exists X va vc, oX = Some X /\ oa = Some va /\ oc = Some vc /\ AppOK X rB va vc /\
    v = appU X (Yof X rB) va vc.
Proof.
  unfold tmApp; destruct oX as [X|], oa as [va|], oc as [vc|]; try discriminate.
  destruct (dec (AppOK X rB va vc)); [|discriminate].
  intro H; injection H; intros; subst. exists X, va, vc; auto.
Qed.

Lemma tyPi_eq X rB : PiOK X rB -> tyPi (Some X) rB = Some (PiD X (Yof X rB)).
Proof. intro H. unfold tyPi. destruct (dec (PiOK X rB)); [reflexivity|contradiction]. Qed.
Lemma tmLam_eq X rB rb :
  LamOK X rB rb -> tmLam (Some X) rB rb = Some (lamD X (Yof X rB) (Fof X rb)).
Proof. intro H. unfold tmLam. destruct (dec (LamOK X rB rb)); [reflexivity|contradiction]. Qed.
Lemma tmApp_eq X rB va vc :
  AppOK X rB va vc -> tmApp (Some X) rB (Some va) (Some vc) = Some (appU X (Yof X rB) va vc).
Proof. intro H. unfold tmApp. destruct (dec (AppOK X rB va vc)); [reflexivity|contradiction]. Qed.

Lemma Yof_in X rB a Y : car X a -> rB a = Some Y -> Yof X rB a = Y.
Proof. intros H E. unfold Yof. destruct (dec (car X a)); [rewrite E; reflexivity|contradiction]. Qed.
Lemma Fof_in X rb a v : car X a -> rb a = Some v -> Fof X rb a = v.
Proof. intros H E. unfold Fof. destruct (dec (car X a)); [rewrite E; reflexivity|contradiction]. Qed.

(* ---- extensionality on X ---- *)

Lemma Yof_ext X rB rB' : (forall a, car X a -> rB a = rB' a) -> Yof X rB = Yof X rB'.
Proof.
  intro H; apply functional_extensionality; intro a; unfold Yof.
  destruct (dec (car X a)); [rewrite H|]; auto.
Qed.
Lemma Fof_ext X rb rb' : (forall a, car X a -> rb a = rb' a) -> Fof X rb = Fof X rb'.
Proof.
  intro H; apply functional_extensionality; intro a; unfold Fof.
  destruct (dec (car X a)); [rewrite H|]; auto.
Qed.
Lemma PiOK_ext X rB rB' : (forall a, car X a -> rB a = rB' a) -> (PiOK X rB <-> PiOK X rB').
Proof.
  intro H. unfold PiOK. rewrite (Yof_ext X rB rB' H).
  split; intros [H1 H2]; split; auto; intros a Ha; [rewrite <- H | rewrite H]; auto.
Qed.
Lemma LamOK_ext X rB rB' rb rb' : (forall a, car X a -> rB a = rB' a) ->
  (forall a, car X a -> rb a = rb' a) -> (LamOK X rB rb <-> LamOK X rB' rb').
Proof.
  intros H H'. unfold LamOK. rewrite (PiOK_ext X rB rB' H), (Yof_ext X rB rB' H), (Fof_ext X rb rb' H').
  split; intros [H1 [H2 H3]]; (split; [exact H1 | split; [| exact H3]]);
    intros a Ha; [rewrite <- H' | rewrite H']; auto.
Qed.
Lemma tyPi_ext X rB rB' :
  (forall a, car X a -> rB a = rB' a) -> tyPi (Some X) rB = tyPi (Some X) rB'.
Proof.
  intro H. pose proof (PiOK_ext X rB rB' H) as HP. unfold tyPi. rewrite (Yof_ext X rB rB' H).
  destruct (dec (PiOK X rB)), (dec (PiOK X rB')); auto; exfalso; tauto.
Qed.
Lemma tmLam_ext X rB rB' rb rb' : (forall a, car X a -> rB a = rB' a) ->
  (forall a, car X a -> rb a = rb' a) -> tmLam (Some X) rB rb = tmLam (Some X) rB' rb'.
Proof.
  intros H H'. pose proof (LamOK_ext X rB rB' rb rb' H H') as HP. unfold tmLam.
  rewrite (Yof_ext X rB rB' H), (Fof_ext X rb rb' H').
  destruct (dec (LamOK X rB rb)), (dec (LamOK X rB' rb')); auto; exfalso; tauto.
Qed.
Lemma tmApp_ext X rB rB' oa oc : (forall a, car X a -> rB a = rB' a) ->
  tmApp (Some X) rB oa oc = tmApp (Some X) rB' oa oc.
Proof.
  intro H. unfold tmApp. destruct oa as [va|], oc as [vc|]; auto.
  assert (HP : AppOK X rB va vc <-> AppOK X rB' va vc).
  { unfold AppOK. rewrite (PiOK_ext X rB rB' H), (Yof_ext X rB rB' H). tauto. }
  rewrite (Yof_ext X rB rB' H).
  destruct (dec (AppOK X rB va vc)), (dec (AppOK X rB' va vc)); auto; exfalso; tauto.
Qed.

(* ================= basic semantic lemmas ================= *)

Lemma scons_upren a (r : nat -> V) xi :
  (fun n => scons a r (upren xi n)) = scons a (fun n => r (xi n)).
Proof. apply functional_extensionality; intros [|n]; reflexivity. Qed.

Lemma I_ren t : forall xi r,
  T_ (ren xi t) r = T_ t (fun n => r (xi n)) /\ E_ (ren xi t) r = E_ t (fun n => r (xi n)).
Proof.
  induction t; intros xi r; cbn [ren].
  - split; reflexivity.
  - split; reflexivity.
  - assert (E1 : T_ (ren xi t1) r = T_ t1 (fun n => r (xi n))) by apply IHt1.
    assert (E2 : (fun a => T_ (ren (upren xi) t2) (scons a r)) =
                 (fun a => T_ t2 (scons a (fun n => r (xi n))))).
    { apply functional_extensionality; intro a. rewrite (proj1 (IHt2 _ _)), scons_upren. reflexivity. }
    assert (ET : T_ (Pi (ren xi t1) (ren (upren xi) t2)) r = T_ (Pi t1 t2) (fun n => r (xi n))).
    { rewrite !T_Pi, E1, E2. reflexivity. }
    split; [exact ET | rewrite !E_Pi, ET; reflexivity].
  - assert (E1 : T_ (ren xi t1) r = T_ t1 (fun n => r (xi n))) by apply IHt1.
    assert (E2 : (fun a => T_ (ren (upren xi) t2) (scons a r)) =
                 (fun a => T_ t2 (scons a (fun n => r (xi n))))).
    { apply functional_extensionality; intro a. rewrite (proj1 (IHt2 _ _)), scons_upren. reflexivity. }
    assert (E3 : (fun a => E_ (ren (upren xi) t3) (scons a r)) =
                 (fun a => E_ t3 (scons a (fun n => r (xi n))))).
    { apply functional_extensionality; intro a. rewrite (proj2 (IHt3 _ _)), scons_upren. reflexivity. }
    assert (EE : E_ (Lam (ren xi t1) (ren (upren xi) t2) (ren (upren xi) t3)) r =
                 E_ (Lam t1 t2 t3) (fun n => r (xi n))).
    { rewrite !E_Lam, E1, E2, E3. reflexivity. }
    split; [rewrite !T_Lam, EE; reflexivity | exact EE].
  - assert (E1 : T_ (ren xi t1) r = T_ t1 (fun n => r (xi n))) by apply IHt1.
    assert (E2 : (fun a => T_ (ren (upren xi) t2) (scons a r)) =
                 (fun a => T_ t2 (scons a (fun n => r (xi n))))).
    { apply functional_extensionality; intro a. rewrite (proj1 (IHt2 _ _)), scons_upren. reflexivity. }
    assert (EE : E_ (App (ren xi t1) (ren (upren xi) t2) (ren xi t3) (ren xi t4)) r =
                 E_ (App t1 t2 t3 t4) (fun n => r (xi n))).
    { rewrite !E_App, E1, E2, (proj2 (IHt3 _ _)), (proj2 (IHt4 _ _)). reflexivity. }
    split; [rewrite !T_App, EE; reflexivity | exact EE].
Qed.

Lemma T_ren t xi r : T_ (ren xi t) r = T_ t (fun n => r (xi n)).
Proof. apply I_ren. Qed.
Lemma E_ren t xi r : E_ (ren xi t) r = E_ t (fun n => r (xi n)).
Proof. apply I_ren. Qed.

(* (Coh) *)
Lemma Coh t r v : E_ t r = Some v -> T_ t r = upO (Some v).
Proof.
  destruct t; intro H.
  - rewrite E_Srt in H. apply downO_some in H as [X [HX [HU ->]]]. injection HX; intros <-.
    rewrite T_Srt, upO_down; auto.
  - rewrite E_Var in H. injection H; intros <-. apply T_Var.
  - rewrite E_Pi in H. apply downO_some in H as [X [HX [HU ->]]]. rewrite HX, upO_down; auto.
  - rewrite T_Lam, H. reflexivity.
  - rewrite T_App, H. reflexivity.
Qed.

Definition Defd (sg : nat -> term) r := forall n, E_ (sg n) r <> None.
Definition sval (sg : nat -> term) r : nat -> V := fun n => oget vd (E_ (sg n) r).

Lemma Defd_up sg r a : Defd sg r -> Defd (Syntax.up sg) (scons a r).
Proof.
  intros H [|n].
  - change (E_ (Var 0) (scons a r) <> None). rewrite E_Var. discriminate.
  - change (E_ (ren S (sg n)) (scons a r) <> None). rewrite E_ren. apply H.
Qed.

Lemma sval_up sg r a : Defd sg r -> sval (Syntax.up sg) (scons a r) = scons a (sval sg r).
Proof.
  intro H. apply functional_extensionality; intros [|n]; [reflexivity|].
  change (oget vd (E_ (ren S (sg n)) (scons a r)) = sval sg r n). rewrite E_ren. reflexivity.
Qed.

(* (SubstSem) *)
Lemma I_subst t : forall sg r, Defd sg r ->
  T_ (subst sg t) r = T_ t (sval sg r) /\ E_ (subst sg t) r = E_ t (sval sg r).
Proof.
  induction t; intros sg r Hd; cbn [subst].
  - split; reflexivity.
  - destruct (E_ (sg n) r) as [v|] eqn:Ev; [| exfalso; exact (Hd n Ev)].
    assert (Hs : sval sg r n = v) by (unfold sval; rewrite Ev; reflexivity).
    split.
    + rewrite T_Var, Hs. apply Coh. exact Ev.
    + rewrite E_Var, Hs. reflexivity.
  - assert (E1 : T_ (subst sg t1) r = T_ t1 (sval sg r)) by (apply IHt1; auto).
    assert (E2 : (fun a => T_ (subst (Syntax.up sg) t2) (scons a r)) =
                 (fun a => T_ t2 (scons a (sval sg r)))).
    { apply functional_extensionality; intro a.
      rewrite (proj1 (IHt2 _ _ (Defd_up sg r a Hd))), sval_up; auto. }
    assert (ET : T_ (Pi (subst sg t1) (subst (Syntax.up sg) t2)) r = T_ (Pi t1 t2) (sval sg r)).
    { rewrite !T_Pi, E1, E2. reflexivity. }
    split; [exact ET | rewrite !E_Pi, ET; reflexivity].
  - assert (E1 : T_ (subst sg t1) r = T_ t1 (sval sg r)) by (apply IHt1; auto).
    assert (E2 : (fun a => T_ (subst (Syntax.up sg) t2) (scons a r)) =
                 (fun a => T_ t2 (scons a (sval sg r)))).
    { apply functional_extensionality; intro a.
      rewrite (proj1 (IHt2 _ _ (Defd_up sg r a Hd))), sval_up; auto. }
    assert (E3 : (fun a => E_ (subst (Syntax.up sg) t3) (scons a r)) =
                 (fun a => E_ t3 (scons a (sval sg r)))).
    { apply functional_extensionality; intro a.
      rewrite (proj2 (IHt3 _ _ (Defd_up sg r a Hd))), sval_up; auto. }
    assert (EE : E_ (Lam (subst sg t1) (subst (Syntax.up sg) t2) (subst (Syntax.up sg) t3)) r =
                 E_ (Lam t1 t2 t3) (sval sg r)).
    { rewrite !E_Lam, E1, E2, E3. reflexivity. }
    split; [rewrite !T_Lam, EE; reflexivity | exact EE].
  - assert (E1 : T_ (subst sg t1) r = T_ t1 (sval sg r)) by (apply IHt1; auto).
    assert (E2 : (fun a => T_ (subst (Syntax.up sg) t2) (scons a r)) =
                 (fun a => T_ t2 (scons a (sval sg r)))).
    { apply functional_extensionality; intro a.
      rewrite (proj1 (IHt2 _ _ (Defd_up sg r a Hd))), sval_up; auto. }
    assert (EE : E_ (App (subst sg t1) (subst (Syntax.up sg) t2) (subst sg t3) (subst sg t4)) r =
                 E_ (App t1 t2 t3 t4) (sval sg r)).
    { rewrite !E_App, E1, E2, (proj2 (IHt3 _ _ Hd)), (proj2 (IHt4 _ _ Hd)). reflexivity. }
    split; [rewrite !T_App, EE; reflexivity | exact EE].
Qed.

Lemma Defd_beta c r v : E_ c r = Some v -> Defd (beta c) r.
Proof.
  intros H [|n].
  - change (E_ c r <> None). rewrite H. discriminate.
  - change (E_ (Var n) r <> None). rewrite E_Var. discriminate.
Qed.

Lemma sval_beta c r v : E_ c r = Some v -> sval (beta c) r = scons v r.
Proof.
  intro H. apply functional_extensionality; intros [|n].
  - change (oget vd (E_ c r) = v). rewrite H. reflexivity.
  - change (oget vd (E_ (Var n) r) = r n). rewrite E_Var. reflexivity.
Qed.

Lemma I_beta c b r v : E_ c r = Some v ->
  T_ (subst (beta c) b) r = T_ b (scons v r) /\ E_ (subst (beta c) b) r = E_ b (scons v r).
Proof.
  intro H. rewrite <- (sval_beta c r v H). apply I_subst. eapply Defd_beta; eauto.
Qed.

(* (BetaSem): one-directional beta lemma, no typing hypothesis *)
Lemma BetaSem A B b c r v :
  E_ (App A B (Lam A B b) c) r = Some v -> E_ (subst (beta c) b) r = Some v.
Proof.
  rewrite E_App. intro H.
  apply tmApp_some in H as [X [va [vc [HX [Ha [Hc [Hok ->]]]]]]].
  rewrite E_Lam, HX in Ha. apply tmLam_some in Ha as [X' [HX' [Hl ->]]].
  injection HX'; intros <-.
  destruct Hok as [Hp [_ Hcar]]. destruct Hl as [Hp' [Hrb Hpc]].
  rewrite Pi_beta; [| apply Hp | exact Hpc | exact Hcar].
  rewrite (proj2 (I_beta c b r vc Hc)).
  destruct (E_ b (scons vc r)) as [w|] eqn:Ew; [| exfalso; exact (Hrb vc Hcar Ew)].
  rewrite (Fof_in X _ vc w Hcar Ew). reflexivity.
Qed.

(* (Pres): definedness is preserved by tight reduction *)
Definition Def t r := T_ t r <> None \/ E_ t r <> None.

Lemma Def_T t r X : T_ t r = Some X -> Def t r.
Proof. intro H; left; rewrite H; discriminate. Qed.
Lemma Def_E t r v : E_ t r = Some v -> Def t r.
Proof. intro H; right; rewrite H; discriminate. Qed.

Lemma Def_Pi A B r : Def (Pi A B) r -> exists P, T_ (Pi A B) r = Some P.
Proof.
  intros [H|H]; [destruct (T_ (Pi A B) r) eqn:E; [eauto | contradiction]|].
  rewrite E_Pi in H. destruct (T_ (Pi A B) r) eqn:E; [eauto|]. contradiction.
Qed.

Lemma Def_LA t r : T_ t r = upO (E_ t r) -> Def t r -> exists v, E_ t r = Some v.
Proof.
  intros HT [H|H]; destruct (E_ t r) eqn:E; eauto; [rewrite HT in H|]; contradiction.
Qed.

Lemma Def_Lam A B b r : Def (Lam A B b) r -> exists v, E_ (Lam A B b) r = Some v.
Proof. apply Def_LA. apply T_Lam. Qed.
Lemma Def_App A B a c r : Def (App A B a c) r -> exists v, E_ (App A B a c) r = Some v.
Proof. apply Def_LA. apply T_App. Qed.

Lemma Pres t u : step t u -> forall r, Def t r -> T_ u r = T_ t r /\ E_ u r = E_ t r.
Proof.
  induction 1; intros r HD.
  - (* beta *)
    destruct (Def_App _ _ _ _ _ HD) as [v Hv].
    pose proof (BetaSem _ _ _ _ _ _ Hv) as Hb.
    split; [rewrite (Coh _ _ _ Hb), T_App, Hv; reflexivity | rewrite Hb, Hv; reflexivity].
  - (* pi1 *)
    destruct (Def_Pi _ _ _ HD) as [P HP]. rewrite T_Pi in HP.
    apply tyPi_some in HP as [X [HX _]].
    destruct (IHstep r (Def_T _ _ _ HX)) as [E1 _].
    assert (ET : T_ (Pi A' B) r = T_ (Pi A B) r) by (rewrite !T_Pi, E1; reflexivity).
    split; [exact ET | rewrite !E_Pi, ET; reflexivity].
  - (* pi2 *)
    destruct (Def_Pi _ _ _ HD) as [P HP]. rewrite T_Pi in HP.
    apply tyPi_some in HP as [X [HX [[Hd _] _]]].
    assert (ET : T_ (Pi A B') r = T_ (Pi A B) r).
    { rewrite !T_Pi, HX. apply tyPi_ext. intros a Ha.
      destruct (T_ B (scons a r)) as [Y|] eqn:EY; [| exfalso; exact (Hd a Ha EY)].
      rewrite <- EY. apply (IHstep (scons a r)). eapply Def_T; eauto. }
    split; [exact ET | rewrite !E_Pi, ET; reflexivity].
  - (* lam1 *)
    destruct (Def_Lam _ _ _ _ HD) as [v Hv]. rewrite E_Lam in Hv.
    apply tmLam_some in Hv as [X [HX _]].
    destruct (IHstep r (Def_T _ _ _ HX)) as [E1 _].
    assert (EE : E_ (Lam A' B b) r = E_ (Lam A B b) r) by (rewrite !E_Lam, E1; reflexivity).
    split; [rewrite !T_Lam, EE; reflexivity | exact EE].
  - (* lam2 *)
    destruct (Def_Lam _ _ _ _ HD) as [v Hv]. rewrite E_Lam in Hv.
    apply tmLam_some in Hv as [X [HX [[[Hd _] _] _]]].
    assert (EE : E_ (Lam A B' b) r = E_ (Lam A B b) r).
    { rewrite !E_Lam, HX. apply tmLam_ext; [|reflexivity]. intros a Ha.
      destruct (T_ B (scons a r)) as [Y|] eqn:EY; [| exfalso; exact (Hd a Ha EY)].
      rewrite <- EY. apply (IHstep (scons a r)). eapply Def_T; eauto. }
    split; [rewrite !T_Lam, EE; reflexivity | exact EE].
  - (* lam3 *)
    destruct (Def_Lam _ _ _ _ HD) as [v Hv]. rewrite E_Lam in Hv.
    apply tmLam_some in Hv as [X [HX [[_ [Hd _]] _]]].
    assert (EE : E_ (Lam A B b') r = E_ (Lam A B b) r).
    { rewrite !E_Lam, HX. apply tmLam_ext; [reflexivity|]. intros a Ha.
      destruct (E_ b (scons a r)) as [w|] eqn:Ew; [| exfalso; exact (Hd a Ha Ew)].
      rewrite <- Ew. apply (IHstep (scons a r)). eapply Def_E; eauto. }
    split; [rewrite !T_Lam, EE; reflexivity | exact EE].
  - (* app1 *)
    destruct (Def_App _ _ _ _ _ HD) as [v Hv]. rewrite E_App in Hv.
    apply tmApp_some in Hv as [X [va [vc [HX _]]]].
    destruct (IHstep r (Def_T _ _ _ HX)) as [E1 _].
    assert (EE : E_ (App A' B a c) r = E_ (App A B a c) r) by (rewrite !E_App, E1; reflexivity).
    split; [rewrite !T_App, EE; reflexivity | exact EE].
  - (* app2 *)
    destruct (Def_App _ _ _ _ _ HD) as [v Hv]. rewrite E_App in Hv.
    apply tmApp_some in Hv as [X [va [vc [HX [_ [_ [[[Hd _] _] _]]]]]]].
    assert (EE : E_ (App A B' a c) r = E_ (App A B a c) r).
    { rewrite !E_App, HX. apply tmApp_ext. intros x Hx.
      destruct (T_ B (scons x r)) as [Y|] eqn:EY; [| exfalso; exact (Hd x Hx EY)].
      rewrite <- EY. apply (IHstep (scons x r)). eapply Def_T; eauto. }
    split; [rewrite !T_App, EE; reflexivity | exact EE].
  - (* app3 *)
    destruct (Def_App _ _ _ _ _ HD) as [v Hv]. rewrite E_App in Hv.
    apply tmApp_some in Hv as [X [va [vc [_ [Ha _]]]]].
    destruct (IHstep r (Def_E _ _ _ Ha)) as [_ E1].
    assert (EE : E_ (App A B a' c) r = E_ (App A B a c) r) by (rewrite !E_App, E1; reflexivity).
    split; [rewrite !T_App, EE; reflexivity | exact EE].
  - (* app4 *)
    destruct (Def_App _ _ _ _ _ HD) as [v Hv]. rewrite E_App in Hv.
    apply tmApp_some in Hv as [X [va [vc [_ [_ [Hc _]]]]]].
    destruct (IHstep r (Def_E _ _ _ Hc)) as [_ E1].
    assert (EE : E_ (App A B a c') r = E_ (App A B a c) r) by (rewrite !E_App, E1; reflexivity).
    split; [rewrite !T_App, EE; reflexivity | exact EE].
Qed.

Lemma Pres_red t u : red t u -> forall r, Def t r -> T_ u r = T_ t r /\ E_ u r = E_ t r.
Proof.
  induction 1; intros r HD; [auto|].
  destruct (Pres _ _ H r HD) as [E1 E2].
  assert (HD' : Def u r) by (unfold Def in *; rewrite E1, E2; exact HD).
  destruct (IHred r HD') as [E3 E4]. rewrite E3, E4, E1, E2. auto.
Qed.

(* ================= soundness ================= *)

Fixpoint CtxSem (G : list term) (r : nat -> V) : Prop :=
  match G with
  | [] => True
  | A :: G' => CtxSem G' (fun n => r (S n)) /\
      exists s X, T_ A (fun n => r (S n)) = Some X /\ Up s X /\ car X (r 0)
  end.

Definition CtxRel i (G : list term) (r r' : nat -> V) :=
  forall n, n < length G -> geqv i (r n) (r' n).

Lemma ctx_nth G : forall r n A, CtxSem G r -> nth_error G n = Some A ->
  exists s X, T_ (lift (S n) A) r = Some X /\ Up s X /\ car X (r n).
Proof.
  induction G as [|A' G IH]; intros r n A H E; [destruct n; discriminate|].
  destruct H as [HG [s [X [HX [HU Hc]]]]]. destruct n as [|n].
  - injection E; intros <-. exists s, X. unfold lift. rewrite T_ren. split; [exact HX | auto].
  - destruct (IH (fun k => r (S k)) n A HG E) as [s' [X' [HX' [HU' Hc']]]].
    exists s', X'. split; [|auto]. unfold lift in *. rewrite T_ren in *. exact HX'.
Qed.

Lemma ctx_len G : forall r n, CtxSem G r -> n < length G -> exists s X, Up s X /\ car X (r n).
Proof.
  induction G as [|A G IH]; intros r n H Hn; [cbn in Hn; lia|].
  destruct H as [HG [s [X [_ [HU Hc]]]]]. destruct n as [|n]; [eauto|].
  apply (IH (fun k => r (S k)) n HG). cbn in Hn. lia.
Qed.

Lemma ctx_refl i G r : CtxSem G r -> CtxRel i G r r.
Proof.
  intros H n Hn. destruct (ctx_len G r n H Hn) as [s [X [HU Hc]]].
  exists s, X, X. repeat (split; [assumption|]). eapply eqv_refl; eauto.
Qed.

Lemma ctx_rel_cons i G A r r' a a' :
  CtxRel i G r r' -> geqv i a a' -> CtxRel i (A :: G) (scons a r) (scons a' r').
Proof. intros H Ha [|n] Hn; [exact Ha|]. apply H. cbn in Hn. lia. Qed.

Lemma ctx_sem_cons G A r X s a :
  CtxSem G r -> T_ A r = Some X -> Up s X -> car X a -> CtxSem (A :: G) (scons a r).
Proof. intros H HX HU Ha. split; [exact H | exists s, X; auto]. Qed.

Definition inT X := inU X \/ exists s, X = Down s.
Definition R i X X' v v' :=
  (inU X /\ inU X' /\ geqv i v v') \/
  (exists s, X = Down s /\ X' = Down s /\ ~ inU (Down s) /\ cong i s (up v) (up v')).

Definition Sem G a T := forall r, CtxSem G r ->
  exists X v, T_ T r = Some X /\ inT X /\ E_ a r = Some v /\ car X v.
Definition Unif G a T := forall i r r', CtxSem G r -> CtxSem G r' -> CtxRel i G r r' ->
  exists X X' v v', T_ T r = Some X /\ T_ T r' = Some X' /\ E_ a r = Some v /\
    E_ a r' = Some v' /\ R i X X' v v'.
Definition SS G a T := Sem G a T /\ Unif G a T.
Definition PiInfo G A B :=
  exists s1 s2 s3, rl s1 s2 s3 /\ SS G A (Srt s1) /\ SS (A :: G) B (Srt s2).
Definition WfS G := exists r, CtxSem G r.
Definition Mot G a T := WfS G /\ SS G a T /\ (forall A B, a = Pi A B -> PiInfo G A B).

Lemma sort_sem G a s : SS G a (Srt s) ->
  forall r, CtxSem G r -> exists X, T_ a r = Some X /\ Up s X.
Proof.
  intros [HS _] r Hr. destruct (HS r Hr) as [X [v [HT [_ [Hv Hc]]]]].
  rewrite T_Srt in HT. injection HT; intros <-.
  exists (up v). split.
  - rewrite (Coh _ _ _ Hv). apply upO_inD. exists s; exact Hc.
  - eapply up_Up; eauto.
Qed.

Lemma R_down i s v v' : car (Down s) v -> car (Down s) v' ->
  R i (Down s) (Down s) v v' -> cong i s (up v) (up v').
Proof.
  intros Hv Hv' [[[t Ht] [_ Hg]] | [s0 [E1 [_ [Hn Hc]]]]].
  - pose proof (geqv_ext _ _ _ _ _ _ Hg Ht Ht Hv Hv') as He.
    assert (H1 : Up s (up v)) by (eapply up_Up; eauto).
    assert (H2 : Up s (up v')) by (eapply up_Up; eauto).
    apply (proj2 (C21 i s t (up v) (up v') H1 H2 Ht)).
    rewrite !down_up; [exact He | exists s; auto | exists s; auto].
  - assert (s0 = s) by (apply C0; [exact Hn | symmetry; exact E1]). subst. exact Hc.
Qed.

Lemma sort_unif G a s : SS G a (Srt s) -> forall i r r', CtxSem G r -> CtxSem G r' ->
  CtxRel i G r r' -> exists X X', T_ a r = Some X /\ T_ a r' = Some X' /\ cong i s X X'.
Proof.
  intros [HS HU] i r r' Hr Hr' Hrr.
  destruct (HU i r r' Hr Hr' Hrr) as [X [X' [v [v' [HT [HT' [Hv [Hv' HR]]]]]]]].
  rewrite T_Srt in HT, HT'. injection HT; intros <-. injection HT'; intros <-.
  destruct (HS r Hr) as [X0 [w [HT0 [_ [Hw Hc]]]]].
  rewrite T_Srt in HT0. injection HT0; intros <-. rewrite Hv in Hw; injection Hw; intros <-.
  destruct (HS r' Hr') as [X1 [w' [HT1 [_ [Hw' Hc']]]]].
  rewrite T_Srt in HT1. injection HT1; intros <-. rewrite Hv' in Hw'; injection Hw'; intros <-.
  exists (up v), (up v'). split; [|split].
  - rewrite (Coh _ _ _ Hv). apply upO_inD. exists s; auto.
  - rewrite (Coh _ _ _ Hv'). apply upO_inD. exists s; auto.
  - apply R_down; auto.
Qed.

Lemma R_sort i s X X' : Up s X -> Up s X' -> cong i s X X' ->
  R i (Down s) (Down s) (down X) (down X').
Proof.
  intros HX HX' Hc. destruct (dec (inU (Down s))) as [[t Ht] | Hn].
  - left. split; [exists t; exact Ht | split; [exists t; exact Ht |]].
    apply (geqv_intro i _ _ t (Down s) (Down s) Ht Ht);
      [apply down_Down; auto | apply down_Down; auto |].
    exact (proj1 (C21 i s t X X' HX HX' Ht) Hc).
  - right. exists s. split; [reflexivity | split; [reflexivity | split; [exact Hn |]]].
    rewrite !up_down; [exact Hc | exists s; auto | exists s; auto].
Qed.

Lemma PiSem G A B s1 s2 s3 r : rl s1 s2 s3 -> SS G A (Srt s1) -> SS (A :: G) B (Srt s2) ->
  CtxSem G r ->
  exists X, T_ A r = Some X /\ Up s1 X /\ Adm s1 s2 X (Yof X (fun a => T_ B (scons a r))) /\
   PiOK X (fun a => T_ B (scons a r)) /\
   T_ (Pi A B) r = Some (PiD X (Yof X (fun a => T_ B (scons a r)))) /\
   Up s3 (PiD X (Yof X (fun a => T_ B (scons a r)))) /\
   (forall a, car X a -> T_ B (scons a r) = Some (Yof X (fun a => T_ B (scons a r)) a)).
Proof.
  intros Hrl HA HB Hc.
  destruct (sort_sem _ _ _ HA r Hc) as [X [HX HU]].
  assert (HY : forall a, car X a -> exists Y, T_ B (scons a r) = Some Y /\ Up s2 Y).
  { intros a Ha. apply (sort_sem _ _ _ HB). eapply ctx_sem_cons; eauto. }
  assert (HYe : forall a, car X a ->
            T_ B (scons a r) = Some (Yof X (fun a => T_ B (scons a r)) a)).
  { intros a Ha. destruct (HY a Ha) as [Y [E _]]. rewrite (Yof_in X _ a Y Ha E). exact E. }
  assert (Had : Adm s1 s2 X (Yof X (fun a => T_ B (scons a r)))).
  { split; [exact HU | split].
    - intros a Ha. destruct (HY a Ha) as [Y [E HY2]]. rewrite (Yof_in X _ a Y Ha E). exact HY2.
    - intros i a a' Ha Ha' He.
      destruct (sort_unif _ _ _ HB i (scons a r) (scons a' r)) as [Y [Y' [E [E' Hc']]]].
      + eapply ctx_sem_cons; eauto.
      + eapply ctx_sem_cons; eauto.
      + apply ctx_rel_cons; [apply ctx_refl; exact Hc |].
        exact (geqv_intro i a a' s1 X X HU HU Ha Ha' He).
      + rewrite (Yof_in X _ a Y Ha E), (Yof_in X _ a' Y' Ha' E'). exact Hc'. }
  assert (Hok : PiOK X (fun a => T_ B (scons a r))).
  { split; [intros a Ha; rewrite (HYe a Ha); discriminate | exists s1, s2, s3; split; auto]. }
  exists X. split; [exact HX|]. split; [exact HU|]. split; [exact Had|]. split; [exact Hok|].
  split; [rewrite T_Pi, HX; apply tyPi_eq; exact Hok|].
  split; [eapply C13; eauto | exact HYe].
Qed.

Lemma PiCong G A B s1 s2 s3 i r r' X X' : rl s1 s2 s3 -> SS G A (Srt s1) ->
  SS (A :: G) B (Srt s2) -> CtxSem G r -> CtxSem G r' -> CtxRel i G r r' ->
  T_ A r = Some X -> T_ A r' = Some X' ->
  PairCong i s1 s2 X (Yof X (fun a => T_ B (scons a r))) X' (Yof X' (fun a => T_ B (scons a r'))).
Proof.
  intros Hrl HA HB Hc Hc' Hrr HX HX'.
  destruct (PiSem G A B s1 s2 s3 r Hrl HA HB Hc) as [X0 [HX0 [HU [_ [_ [_ [_ HYe]]]]]]].
  rewrite HX in HX0; injection HX0; intros <-.
  destruct (PiSem G A B s1 s2 s3 r' Hrl HA HB Hc') as [X1 [HX1 [HU' [_ [_ [_ [_ HYe']]]]]]].
  rewrite HX' in HX1; injection HX1; intros <-.
  split.
  - destruct (sort_unif _ _ _ HA i r r' Hc Hc' Hrr) as [Z [Z' [E [E' Hz]]]].
    rewrite HX in E; injection E; intros <-. rewrite HX' in E'; injection E'; intros <-. exact Hz.
  - intros a a' Ha Ha' He.
    destruct (sort_unif _ _ _ HB i (scons a r) (scons a' r')) as [Y [Y' [E [E' Hz]]]].
    + eapply ctx_sem_cons; eauto.
    + eapply ctx_sem_cons; eauto.
    + apply ctx_rel_cons; [exact Hrr | exact (geqv_intro i a a' s1 X X' HU HU' Ha Ha' He)].
    + rewrite (HYe a Ha) in E. rewrite (HYe' a' Ha') in E'.
      injection E; intros <-. injection E'; intros <-. exact Hz.
Qed.

(* ---- the cases ---- *)

Lemma case_sort G s1 s2 : WfS G -> ax s1 s2 -> Mot G (Srt s1) (Srt s2).
Proof.
  intros HW Hax. pose proof (C12 _ _ Hax) as HU.
  assert (HE : forall r, E_ (Srt s1) r = Some (down (Down s1))).
  { intro r. rewrite E_Srt. apply downO_up_some. exists s2; exact HU. }
  split; [exact HW|]. split; [split|].
  - intros r _. exists (Down s2), (down (Down s1)). split; [apply T_Srt|].
    split; [right; exists s2; reflexivity|]. split; [apply HE | apply down_Down; exact HU].
  - intros i r r' _ _ _. exists (Down s2), (Down s2), (down (Down s1)), (down (Down s1)).
    split; [apply T_Srt|]. split; [apply T_Srt|]. split; [apply HE|]. split; [apply HE|].
    apply R_sort; [exact HU | exact HU | apply cong_refl; exact HU].
  - intros A B E; discriminate.
Qed.

Lemma case_var G n A : WfS G -> nth_error G n = Some A -> Mot G (Var n) (lift (S n) A).
Proof.
  intros HW Hn. split; [exact HW|]. split; [split|].
  - intros r Hr. destruct (ctx_nth G r n A Hr Hn) as [s [X [HX [HU Hc]]]].
    exists X, (r n). split; [exact HX|]. split; [left; exists s; exact HU|].
    split; [apply E_Var | exact Hc].
  - intros i r r' Hr Hr' Hrr.
    destruct (ctx_nth G r n A Hr Hn) as [s [X [HX [HU Hc]]]].
    destruct (ctx_nth G r' n A Hr' Hn) as [s' [X' [HX' [HU' Hc']]]].
    exists X, X', (r n), (r' n). split; [exact HX|]. split; [exact HX'|].
    split; [apply E_Var|]. split; [apply E_Var|].
    left. split; [exists s; exact HU|]. split; [exists s'; exact HU'|].
    apply Hrr. apply nth_error_Some. rewrite Hn. discriminate.
  - intros A' B E; discriminate.
Qed.

Lemma case_pi G A B s1 s2 s3 : rl s1 s2 s3 -> Mot G A (Srt s1) -> Mot (A :: G) B (Srt s2) ->
  Mot G (Pi A B) (Srt s3).
Proof.
  intros Hrl [HW [HA _]] [_ [HB _]]. split; [exact HW|]. split; [split|].
  - intros r Hr.
    destruct (PiSem G A B s1 s2 s3 r Hrl HA HB Hr) as [X [HX [HU [Had [Hok [HT [HU3 _]]]]]]].
    eexists; eexists. split; [apply T_Srt|]. split; [right; exists s3; reflexivity|].
    split; [rewrite E_Pi, HT; apply downO_up_some; exists s3; exact HU3 |].
    apply down_Down; exact HU3.
  - intros i r r' Hr Hr' Hrr.
    destruct (PiSem G A B s1 s2 s3 r Hrl HA HB Hr) as [X [HX [HU [Had [Hok [HT [HU3 _]]]]]]].
    destruct (PiSem G A B s1 s2 s3 r' Hrl HA HB Hr') as [X' [HX' [HU' [Had' [Hok' [HT' [HU3' _]]]]]]].
    do 4 eexists. split; [apply T_Srt|]. split; [apply T_Srt|].
    split; [rewrite E_Pi, HT; apply downO_up_some; exists s3; exact HU3|].
    split; [rewrite E_Pi, HT'; apply downO_up_some; exists s3; exact HU3'|].
    apply R_sort; [exact HU3 | exact HU3' |].
    eapply C31; [exact Hrl | exact Had | exact Had' |].
    eapply PiCong; eauto.
  - intros A' B' E. injection E; intros <- <-. exists s1, s2, s3. auto.
Qed.

Lemma case_lam G A B b s : Mot G (Pi A B) (Srt s) -> Mot (A :: G) b B ->
  Mot G (Lam A B b) (Pi A B).
Proof.
  intros [HW [_ HP]] [_ [[HbS HbU] _]].
  destruct (HP A B eq_refl) as [s1 [s2 [s3 [Hrl [HA HB]]]]].
  assert (Key : forall r, CtxSem G r -> exists X, T_ A r = Some X /\ Up s1 X /\
     Adm s1 s2 X (Yof X (fun a => T_ B (scons a r))) /\
     LamOK X (fun a => T_ B (scons a r)) (fun a => E_ b (scons a r)) /\
     T_ (Pi A B) r = Some (PiD X (Yof X (fun a => T_ B (scons a r)))) /\
     Up s3 (PiD X (Yof X (fun a => T_ B (scons a r)))) /\
     E_ (Lam A B b) r = Some (lamD X (Yof X (fun a => T_ B (scons a r)))
                                       (Fof X (fun a => E_ b (scons a r)))) /\
     (forall a, car X a -> T_ B (scons a r) = Some (Yof X (fun a => T_ B (scons a r)) a)) /\
     (forall a, car X a -> E_ b (scons a r) = Some (Fof X (fun a => E_ b (scons a r)) a))).
  { intros r Hr.
    destruct (PiSem G A B s1 s2 s3 r Hrl HA HB Hr) as [X [HX [HU [Had [Hok [HT [HU3 HYe]]]]]]].
    assert (Hb : forall a, car X a -> exists v, E_ b (scons a r) = Some v /\
                   car (Yof X (fun a => T_ B (scons a r)) a) v).
    { intros a Ha. destruct (HbS (scons a r)) as [Xb [v [HTb [_ [Hv Hc]]]]];
        [eapply ctx_sem_cons; eauto|].
      exists v. split; [exact Hv|]. rewrite (HYe a Ha) in HTb. injection HTb; intros <-. exact Hc. }
    assert (HFe : forall a, car X a ->
              E_ b (scons a r) = Some (Fof X (fun a => E_ b (scons a r)) a)).
    { intros a Ha. destruct (Hb a Ha) as [v [Hv _]]. rewrite (Fof_in X _ a v Ha Hv). exact Hv. }
    assert (Hpc : PiCar X (Yof X (fun a => T_ B (scons a r))) (Fof X (fun a => E_ b (scons a r)))).
    { split.
      - intros a Ha. destruct (Hb a Ha) as [v [Hv Hc]]. rewrite (Fof_in X _ a v Ha Hv). exact Hc.
      - intros i a a' Ha Ha' Hg.
        destruct (HbU i (scons a r) (scons a' r)) as [Y [Y' [v [v' [EY [EY' [Ev [Ev' HR]]]]]]]].
        + eapply ctx_sem_cons; eauto.
        + eapply ctx_sem_cons; eauto.
        + apply ctx_rel_cons; [apply ctx_refl; exact Hr | exact Hg].
        + rewrite (Fof_in X _ a v Ha Ev), (Fof_in X _ a' v' Ha' Ev').
          destruct HR as [[_ [_ Hg']] | [s0 [EYs [_ [Hn _]]]]]; [exact Hg'|].
          exfalso. rewrite (HYe a Ha) in EY. injection EY; intros <-.
          apply Hn. rewrite <- EYs. exists s2. apply (proj1 (proj2 Had)). exact Ha. }
    assert (Hlok : LamOK X (fun a => T_ B (scons a r)) (fun a => E_ b (scons a r))).
    { split; [exact Hok | split; [intros a Ha; rewrite (HFe a Ha); discriminate | exact Hpc]]. }
    exists X. split; [exact HX|]. split; [exact HU|]. split; [exact Had|]. split; [exact Hlok|].
    split; [exact HT|]. split; [exact HU3|].
    split; [rewrite E_Lam, HX; apply tmLam_eq; exact Hlok|]. split; [exact HYe | exact HFe]. }
  split; [exact HW|]. split; [split|].
  - intros r Hr. destruct (Key r Hr) as [X [HX [HU [Had [Hlok [HT [HU3 [HE _]]]]]]]].
    eexists; eexists. split; [exact HT|]. split; [left; exists s3; exact HU3|]. split; [exact HE|].
    apply Pi_lam_car; [exists s1, s2, s3; split; assumption | exact (proj2 (proj2 Hlok))].
  - intros i r r' Hr Hr' Hrr.
    destruct (Key r Hr) as [X [HX [HU [Had [Hlok [HT [HU3 [HE [HYe HFe]]]]]]]]].
    destruct (Key r' Hr') as [X' [HX' [HU' [Had' [Hlok' [HT' [HU3' [HE' [HYe' HFe']]]]]]]]].
    do 4 eexists. split; [exact HT|]. split; [exact HT'|]. split; [exact HE|]. split; [exact HE'|].
    left. split; [exists s3; exact HU3|]. split; [exists s3; exact HU3'|].
    pose proof (proj2 (proj2 Hlok)) as Hpc. pose proof (proj2 (proj2 Hlok')) as Hpc'.
    assert (Hadm : Admissible X (Yof X (fun a => T_ B (scons a r))))
      by (exists s1, s2, s3; split; assumption).
    assert (Hadm' : Admissible X' (Yof X' (fun a => T_ B (scons a r'))))
      by (exists s1, s2, s3; split; assumption).
    pose proof (PiCong G A B s1 s2 s3 i r r' X X' Hrl HA HB Hr Hr' Hrr HX HX') as HPC.
    pose proof (Pi_lam_car _ _ _ Hadm Hpc) as Hl. pose proof (Pi_lam_car _ _ _ Hadm' Hpc') as Hl'.
    apply (geqv_intro i _ _ s3 _ _ HU3 HU3' Hl Hl').
    apply (proj2 (C32 i s1 s2 s3 _ _ _ _ _ _ Hrl Had Had' HPC Hl Hl')).
    intros a a' Ha Ha' He.
    rewrite (Pi_beta _ _ _ a Hadm Hpc Ha), (Pi_beta _ _ _ a' Hadm' Hpc' Ha').
    destruct (HbU i (scons a r) (scons a' r')) as [Y [Y' [v [v' [EY [EY' [Ev [Ev' HR]]]]]]]].
    + eapply ctx_sem_cons; eauto.
    + eapply ctx_sem_cons; eauto.
    + apply ctx_rel_cons; [exact Hrr | exact (geqv_intro i a a' s1 X X' HU HU' Ha Ha' He)].
    + rewrite (HFe a Ha) in Ev. rewrite (HFe' a' Ha') in Ev'.
      injection Ev; intros <-. injection Ev'; intros <-.
      rewrite (HYe a Ha) in EY. rewrite (HYe' a' Ha') in EY'.
      injection EY; intros <-. injection EY'; intros <-.
      destruct HR as [[_ [_ Hg]] | [s0 [EYs [_ [Hn _]]]]].
      * exact (geqv_ext i _ _ s2 _ _ Hg (proj1 (proj2 Had) a Ha) (proj1 (proj2 Had') a' Ha')
                 (proj1 Hpc a Ha) (proj1 Hpc' a' Ha')).
      * exfalso. apply Hn. rewrite <- EYs. exists s2. exact (proj1 (proj2 Had) a Ha).
  - intros A' B' E; discriminate.
Qed.

Lemma case_app G A B a c s : Mot G a (Pi A B) -> Mot G c A -> Mot G (Pi A B) (Srt s) ->
  Mot G (App A B a c) (subst (beta c) B).
Proof.
  intros [HW [[HaS HaU] _]] [_ [[HcS HcU] _]] [_ [_ HP]].
  destruct (HP A B eq_refl) as [s1 [s2 [s3 [Hrl [HA HB]]]]].
  assert (Key : forall r, CtxSem G r -> exists X va vc, T_ A r = Some X /\ Up s1 X /\
     Adm s1 s2 X (Yof X (fun x => T_ B (scons x r))) /\
     T_ (Pi A B) r = Some (PiD X (Yof X (fun x => T_ B (scons x r)))) /\
     Up s3 (PiD X (Yof X (fun x => T_ B (scons x r)))) /\
     E_ a r = Some va /\ car (PiD X (Yof X (fun x => T_ B (scons x r)))) va /\
     E_ c r = Some vc /\ car X vc /\
     E_ (App A B a c) r = Some (appU X (Yof X (fun x => T_ B (scons x r))) va vc) /\
     T_ (subst (beta c) B) r = Some (Yof X (fun x => T_ B (scons x r)) vc)).
  { intros r Hr.
    destruct (PiSem G A B s1 s2 s3 r Hrl HA HB Hr) as [X [HX [HU [Had [Hok [HT [HU3 HYe]]]]]]].
    destruct (HaS r Hr) as [Ta [va [HTa [_ [Hva Hca]]]]]. rewrite HT in HTa.
    injection HTa; intros <-.
    destruct (HcS r Hr) as [Tc [vc [HTc [_ [Hvc Hcc]]]]]. rewrite HX in HTc.
    injection HTc; intros <-.
    exists X, va, vc. split; [exact HX|]. split; [exact HU|]. split; [exact Had|].
    split; [exact HT|]. split; [exact HU3|].
    split; [exact Hva|]. split; [exact Hca|]. split; [exact Hvc|]. split; [exact Hcc|].
    split; [rewrite E_App, HX, Hva, Hvc; apply tmApp_eq; split; [exact Hok | split; assumption]|].
    rewrite (proj1 (I_beta c B r vc Hvc)). apply HYe. exact Hcc. }
  split; [exact HW|]. split; [split|].
  - intros r Hr.
    destruct (Key r Hr) as [X [va [vc [HX [HU [Had [HTP [HU3 [Hva [Hca [Hvc [Hcc [HE HT]]]]]]]]]]]]].
    eexists; eexists. split; [exact HT|].
    split; [left; exists s2; exact (proj1 (proj2 Had) vc Hcc)|]. split; [exact HE|].
    assert (Hadm : Admissible X (Yof X (fun x => T_ B (scons x r))))
      by (exists s1, s2, s3; split; assumption).
    exact (proj1 (Pi_app_car _ _ _ Hadm Hca) vc Hcc).
  - intros i r r' Hr Hr' Hrr.
    destruct (Key r Hr) as [X [va [vc [HX [HU [Had [HTP [HU3 [Hva [Hca [Hvc [Hcc [HE HT]]]]]]]]]]]]].
    destruct (Key r' Hr') as [X' [va' [vc' [HX' [HU' [Had' [HTP' [HU3' [Hva' [Hca' [Hvc' [Hcc' [HE' HT']]]]]]]]]]]]].
    do 4 eexists. split; [exact HT|]. split; [exact HT'|]. split; [exact HE|]. split; [exact HE'|].
    assert (Hadm : Admissible X (Yof X (fun x => T_ B (scons x r))))
      by (exists s1, s2, s3; split; assumption).
    assert (Hadm' : Admissible X' (Yof X' (fun x => T_ B (scons x r'))))
      by (exists s1, s2, s3; split; assumption).
    left. split; [exists s2; exact (proj1 (proj2 Had) vc Hcc)|].
    split; [exists s2; exact (proj1 (proj2 Had') vc' Hcc')|].
    pose proof (PiCong G A B s1 s2 s3 i r r' X X' Hrl HA HB Hr Hr' Hrr HX HX') as HPC.
    destruct (HaU i r r' Hr Hr' Hrr) as [P [P' [w [w' [EP [EP' [Ew [Ew' HR]]]]]]]].
    rewrite Hva in Ew; injection Ew; intros <-. rewrite Hva' in Ew'; injection Ew'; intros <-.
    rewrite HTP in EP; injection EP; intros <-. rewrite HTP' in EP'; injection EP'; intros <-.
    destruct HR as [[_ [_ Hg]] | [s0 [EPs [_ [Hn _]]]]];
      [| exfalso; apply Hn; rewrite <- EPs; exists s3; exact HU3].
    pose proof (geqv_ext i va va' s3 _ _ Hg HU3 HU3' Hca Hca') as He3.
    pose proof (proj1 (C32 i s1 s2 s3 _ _ _ _ va va' Hrl Had Had' HPC Hca Hca') He3) as HFE.
    destruct (HcU i r r' Hr Hr' Hrr) as [Q [Q' [u [u' [EQ [EQ' [Eu [Eu' HR2]]]]]]]].
    rewrite HX in EQ; injection EQ; intros <-. rewrite HX' in EQ'; injection EQ'; intros <-.
    rewrite Hvc in Eu; injection Eu; intros <-. rewrite Hvc' in Eu'; injection Eu'; intros <-.
    destruct HR2 as [[_ [_ Hg2]] | [s0 [EXs [_ [Hn _]]]]];
      [| exfalso; apply Hn; rewrite <- EXs; exists s1; exact HU].
    pose proof (geqv_ext i vc vc' s1 _ _ Hg2 HU HU' Hcc Hcc') as He1.
    apply (geqv_intro i _ _ s2 _ _ (proj1 (proj2 Had) vc Hcc) (proj1 (proj2 Had') vc' Hcc')).
    + exact (proj1 (Pi_app_car _ _ _ Hadm Hca) vc Hcc).
    + exact (proj1 (Pi_app_car _ _ _ Hadm' Hca') vc' Hcc').
    + exact (HFE vc vc' Hcc Hcc' He1).
  - intros A' B' E; discriminate.
Qed.

Lemma case_conv G a A B s : Mot G a A -> Mot G B (Srt s) -> red A B \/ red B A -> Mot G a B.
Proof.
  intros [HW [[HaS HaU] HP]] [_ [HB _]] Hred.
  assert (Heq : forall r, CtxSem G r -> T_ B r = T_ A r).
  { intros r Hr. destruct (HaS r Hr) as [X [v [HX _]]].
    destruct (sort_sem _ _ _ HB r Hr) as [Y [HY _]].
    destruct Hred as [H|H].
    - exact (proj1 (Pres_red _ _ H r (Def_T _ _ _ HX))).
    - symmetry. exact (proj1 (Pres_red _ _ H r (Def_T _ _ _ HY))). }
  split; [exact HW|]. split; [split|exact HP].
  - intros r Hr. rewrite (Heq r Hr). apply HaS; exact Hr.
  - intros i r r' Hr Hr' Hrr. rewrite (Heq r Hr), (Heq r' Hr'). apply HaU; assumption.
Qed.

Lemma case_nil : WfS [].
Proof. exists (fun _ => vd). exact Logic.I. Qed.

Lemma case_cons G A s : Mot G A (Srt s) -> WfS (A :: G).
Proof.
  intros [[r Hr] [HA _]]. destruct (sort_sem _ _ _ HA r Hr) as [X [HX HU]].
  destruct (C11 _ _ HU) as [[a Ha] _]. exists (scons a r). eapply ctx_sem_cons; eauto.
Qed.

Theorem soundness G a T : typ ax rl G a T -> Mot G a T.
Proof.
  intro H. apply (typ_mut ax rl Mot WfS); intros.
  - apply case_sort; assumption.
  - apply case_var; assumption.
  - eapply case_pi; eassumption.
  - eapply case_lam; eassumption.
  - eapply case_app; eassumption.
  - eapply case_conv; eassumption.
  - apply case_nil.
  - eapply case_cons; eassumption.
  - exact H.
Qed.

(* ================= self-realization and SN ================= *)

Definition Rz G r (sg : nat -> term) := forall n A, nth_error G n = Some A ->
  exists X, T_ (lift (S n) A) r = Some X /\ rlz X (sg n) (r n).

Lemma Rz_cons G r sg A X a c :
  Rz G r sg -> T_ A r = Some X -> rlz X c a -> Rz (A :: G) (scons a r) (scons c sg).
Proof.
  intros H HX Hc [|n] A' E.
  - injection E; intros <-. exists X. split; [unfold lift; rewrite T_ren; exact HX | exact Hc].
  - destruct (H n A' E) as [Y [HY Hr]]. exists Y. split; [|exact Hr].
    unfold lift in *. rewrite T_ren in *. exact HY.
Qed.

Lemma abs_core (P Q : term -> Prop) : CR P -> CR Q ->
  forall A', SN A' -> forall B', SN B' -> forall L1, SN L1 -> forall L2, SN L2 ->
  forall t, SN t -> (forall c, Q c -> P (subst (beta c) t)) ->
  forall b, SN b -> Q b -> P (App A' B' (Lam L1 L2 t) b).
Proof.
  intros HP HQ A' HA'. induction HA' as [A' HA' IHA'].
  intros B' HB'. induction HB' as [B' HB' IHB'].
  intros L1 HL1. induction HL1 as [L1 HL1 IHL1].
  intros L2 HL2. induction HL2 as [L2 HL2 IHL2].
  intros t Ht. induction Ht as [t Ht IHt].
  intros Hsub b Hb. induction Hb as [b Hb IHb]. intro Qb.
  apply (cr3 _ HP); [exact Logic.I|]. intros u Hs. inversion Hs; subst.
  - apply Hsub; exact Qb.
  - eapply IHA'; try eassumption; constructor; assumption.
  - eapply IHB'; try eassumption; constructor; assumption.
  - match goal with Hl : step (Lam _ _ _) _ |- _ => inversion Hl; subst end.
    + eapply IHL1; try eassumption; constructor; assumption.
    + eapply IHL2; try eassumption; constructor; assumption.
    + eapply IHt; try eassumption; [| constructor; assumption].
      intros c Qc. eapply (cr2 _ HP); [apply Hsub; exact Qc | apply step_subst; assumption].
  - eapply IHb; [eassumption|]. eapply (cr2 _ HQ); eassumption.
Qed.

Lemma abs_lemma X Y F L1 L2 t : Sat X -> (forall a, car X a -> Sat (Y a)) ->
  (forall a, car X a -> car (Y a) (F a)) -> SN L1 -> SN L2 ->
  (forall a c, car X a -> rlz X c a -> rlz (Y a) (subst (beta c) t) (F a)) ->
  PiReal X Y (Lam L1 L2 t) F.
Proof.
  intros HX HY HF H1 H2 Ht a b A' B' Ha Hb HA' HB'.
  pose proof (proj2 HX a Ha) as CRX. pose proof (proj2 (HY a Ha) (F a) (HF a Ha)) as CRY.
  assert (HtSN : SN t).
  { apply (SN_subst_inv (beta (Var 0))). apply (cr1 _ CRY). apply Ht; [exact Ha|].
    apply CR_var; exact CRX. }
  apply (abs_core (fun u => rlz (Y a) u (F a)) (fun u => rlz X u a) CRY CRX A' HA' B' HB'
           L1 H1 L2 H2 t HtSN); [| apply (cr1 _ CRX); exact Hb | exact Hb].
  intros c Hc. apply Ht; assumption.
Qed.

Lemma sem_car G a T r X v : typ ax rl G a T -> CtxSem G r -> T_ T r = Some X -> E_ a r = Some v ->
  car X v /\ inT X.
Proof.
  intros H Hr HX Hv. destruct (soundness _ _ _ H) as [_ [[HS _] _]].
  destruct (HS r Hr) as [X' [v' [HX' [HT [Hv' Hc]]]]].
  rewrite HX in HX'; injection HX'; intros <-. rewrite Hv in Hv'; injection Hv'; intros <-. auto.
Qed.

Lemma sort_SN G A s r sg : typ ax rl G A (Srt s) -> CtxSem G r ->
  (forall X v, T_ (Srt s) r = Some X -> E_ A r = Some v -> rlz X (subst sg A) v) ->
  SN (subst sg A).
Proof.
  intros H Hr IH. destruct (soundness _ _ _ H) as [_ [[HS _] _]].
  destruct (HS r Hr) as [X [v [HX [_ [Hv Hc]]]]].
  rewrite T_Srt in HX. injection HX; intros <-.
  exact (proj1 (C11D s v _ Hc) (IH _ _ (T_Srt s r) Hv)).
Qed.

Lemma conv_eq G a A B s r : typ ax rl G a A -> typ ax rl G B (Srt s) -> red A B \/ red B A ->
  CtxSem G r -> T_ B r = T_ A r.
Proof.
  intros Ha HB Hred Hr.
  destruct (soundness _ _ _ Ha) as [_ [[HaS _] _]]. destruct (HaS r Hr) as [X [v [HX _]]].
  destruct (soundness _ _ _ HB) as [_ [HBs _]].
  destruct (sort_sem _ _ _ HBs r Hr) as [Y [HY _]].
  destruct Hred as [H|H].
  - exact (proj1 (Pres_red _ _ H r (Def_T _ _ _ HX))).
  - symmetry. exact (proj1 (Pres_red _ _ H r (Def_T _ _ _ HY))).
Qed.

Theorem SR G a T : typ ax rl G a T -> forall r sg, CtxSem G r -> Rz G r sg ->
  forall X v, T_ T r = Some X -> E_ a r = Some v -> rlz X (subst sg a) v.
Proof.
  intro H. induction H as [G s1 s2 Hwf Hax | G n A Hwf Hn
    | G A B s1 s2 s3 Hrl H1 IH1 H2 IH2 | G A B b s H1 IH1 H2 IH2
    | G A B a c s H1 IH1 H2 IH2 H3 IH3 | G a A B s H1 IH1 H2 IH2 Hred];
    intros r sg Hr Hz X v HX Hv.
  - (* sort *)
    assert (Hd : typ ax rl G (Srt s1) (Srt s2)) by (constructor; assumption).
    destruct (sem_car _ _ _ r X v Hd Hr HX Hv) as [Hc _].
    rewrite T_Srt in HX. injection HX; intros <-. cbn [subst].
    apply (proj2 (C11D s2 v _ Hc)). constructor; intros u Hs; inversion Hs.
  - (* var *)
    rewrite E_Var in Hv. injection Hv; intros <-.
    destruct (Hz n A Hn) as [Y [HY Hrz]]. rewrite HX in HY. injection HY; intros <-. exact Hrz.
  - (* pi *)
    assert (Hd : typ ax rl G (Pi A B) (Srt s3)) by (econstructor; eassumption).
    destruct (sem_car _ _ _ r X v Hd Hr HX Hv) as [Hc _].
    rewrite T_Srt in HX. injection HX; intros <-. cbn [subst].
    apply (proj2 (C11D s3 v _ Hc)). apply SN_Pi.
    + exact (sort_SN _ _ _ r sg H1 Hr (IH1 r sg Hr Hz)).
    + destruct (soundness _ _ _ H1) as [_ [HAs _]].
      destruct (sort_sem _ _ _ HAs r Hr) as [XA [HXA HUA]].
      destruct (C11 _ _ HUA) as [[a Ha] HCR].
      pose proof (CR_var _ 0 (HCR a Ha)) as Hva.
      apply (SN_subst_inv (beta (Var 0))). rewrite beta_up.
      apply (sort_SN _ _ _ (scons a r) _ H2); [eapply ctx_sem_cons; eauto|].
      apply IH2; [eapply ctx_sem_cons; eauto | eapply Rz_cons; eauto].
  - (* lam *)
    destruct (soundness _ _ _ H1) as [_ [[HPs _] HPi]].
    destruct (HPi A B eq_refl) as [s1 [s2 [s3 [Hrl [HA HB]]]]].
    destruct (PiSem G A B s1 s2 s3 r Hrl HA HB Hr) as [XA [HXA [HUA [Had [Hok [HT [HU3 HYe]]]]]]].
    rewrite HT in HX. injection HX; intros <-.
    rewrite E_Lam, HXA in Hv. apply tmLam_some in Hv as [X0 [E0 [Hlok ->]]].
    injection E0; intros <-.
    assert (Hadm : Admissible XA (Yof XA (fun a => T_ B (scons a r))))
      by (exists s1, s2, s3; split; assumption).
    destruct Hlok as [_ [Hrb Hpc]].
    destruct (HPs r Hr) as [XP [vP [HXP [_ [HvP HcP]]]]].
    rewrite T_Srt in HXP. injection HXP; intros <-.
    pose proof (proj1 (C11D s vP _ HcP) (IH1 r sg Hr Hz _ _ (T_Srt s r) HvP)) as HSNP.
    cbn [subst] in HSNP. destruct (SN_Pi_inv _ _ HSNP) as [HSA HSB].
    cbn [subst]. apply Pi_lam_rlz; [exact Hadm | exact Hpc |].
    apply abs_lemma; [eapply C11; eassumption | | exact (proj1 Hpc) | exact HSA | exact HSB |].
    + intros a Ha. eapply C11. exact (proj1 (proj2 Had) a Ha).
    + intros a c Ha Hc. rewrite beta_up.
      destruct (E_ b (scons a r)) as [w|] eqn:Ew; [| exfalso; exact (Hrb a Ha Ew)].
      apply (IH2 (scons a r) (scons c sg)); [eapply ctx_sem_cons; eauto | eapply Rz_cons; eauto
        | apply HYe; exact Ha |].
      rewrite (Fof_in XA _ a w Ha Ew). exact Ew.
  - (* app *)
    destruct (soundness _ _ _ H3) as [_ [[HPs _] HPi]].
    destruct (HPi A B eq_refl) as [s1 [s2 [s3 [Hrl [HA HB]]]]].
    destruct (PiSem G A B s1 s2 s3 r Hrl HA HB Hr) as [XA [HXA [HUA [Had [Hok [HT [HU3 HYe]]]]]]].
    rewrite E_App, HXA in Hv.
    apply tmApp_some in Hv as [X0 [va [vc [E0 [Hva [Hvc [Happ ->]]]]]]].
    injection E0; intros <-. destruct Happ as [_ [Hca Hcc]].
    rewrite (proj1 (I_beta c B r vc Hvc)), (HYe vc Hcc) in HX. injection HX; intros <-.
    assert (Hadm : Admissible XA (Yof XA (fun a => T_ B (scons a r))))
      by (exists s1, s2, s3; split; assumption).
    destruct (HPs r Hr) as [XP [vP [HXP [_ [HvP HcP]]]]].
    rewrite T_Srt in HXP. injection HXP; intros <-.
    pose proof (proj1 (C11D s vP _ HcP) (IH3 r sg Hr Hz _ _ (T_Srt s r) HvP)) as HSNP.
    cbn [subst] in HSNP. destruct (SN_Pi_inv _ _ HSNP) as [HSA HSB].
    pose proof (IH1 r sg Hr Hz _ _ HT Hva) as Ra.
    pose proof (IH2 r sg Hr Hz _ _ HXA Hvc) as Rc.
    cbn [subst].
    exact (Pi_app_rlz _ _ _ _ Hadm Hca Ra vc _ _ _ Hcc Rc HSA HSB).
  - (* conv *)
    rewrite (conv_eq G a A B s r H1 H2 Hred Hr) in HX. exact (IH1 r sg Hr Hz X v HX Hv).
Qed.

(* ================= the main theorem ================= *)

Theorem typed_SN G a T : typ ax rl G a T -> SN a.
Proof.
  intro H. destruct (soundness _ _ _ H) as [[r Hr] [[HS _] _]].
  destruct (HS r Hr) as [X [v [HX [HT [Hv Hc]]]]].
  assert (Hz : Rz G r Var).
  { intros n A Hn. destruct (ctx_nth G r n A Hr Hn) as [s [Y [HY [HU Hcy]]]].
    exists Y. split; [exact HY|]. exact (CR_var _ n (proj2 (C11 _ _ HU) _ Hcy)). }
  pose proof (SR _ _ _ H r Var Hr Hz X v HX Hv) as Hrz. rewrite subst_id in Hrz.
  destruct HT as [[s HU] | [s ->]].
  - exact (cr1 _ (proj2 (C11 _ _ HU) v Hc) a Hrz).
  - exact (proj1 (C11D s v a Hc) Hrz).
Qed.

(* the same conclusion for the original system of Casinghino Fig. 2 *)
Corollary typed0_SN G a T : typ0 ax rl G a T -> SN a.
Proof. intro H. apply (typed_SN G a T). apply typ0_typ. exact H. Qed.

End Generic.
