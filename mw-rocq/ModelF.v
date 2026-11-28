(* Non-vacuity: a concrete model of (labeled, tight) System F satisfying every
   hypothesis of Generic.typed_SN.  Index set E is empty (no equivalences needed). *)
From Stdlib Require Import List FunctionalExtensionality ClassicalEpsilon.
From MW Require Import Syntax Meta Generic.

Inductive fsort := Star | Box.
Definition fax (s1 s2 : fsort) : Prop := s1 = Star /\ s2 = Box.
(* rules ( *, *, * ) and ( [], *, * ) *)
Definition frl (s1 s2 s3 : fsort) : Prop := s2 = Star /\ s3 = Star.

Local Abbreviation tm := (term fsort).

Inductive FV : Type :=
| vC (C : tm -> Prop)   (* the unique carrier of deg C *)
| vK (C : tm -> Prop)   (* code of deg C : carrier of Down Star *)
| vJ                    (* code of J(DG) : carrier of Down Box *)
| vdum.

Local Abbreviation L := (@LSet fsort FV).
Local Abbreviation fcar := (@car fsort FV).
Local Abbreviation frlz := (@rlz fsort FV).

Definition deg (C : tm -> Prop) : L := mkL FV (fun v => v = vC C) (fun t v => v = vC C /\ C t).
Definition JDG : L :=
  mkL FV (fun v => exists C, CR C /\ v = vK C) (fun t v => (exists C, CR C /\ v = vK C) /\ SN t).
Definition JB : L := mkL FV (fun v => v = vJ) (fun t v => v = vJ /\ SN t).

Definition FUp (s : fsort) (X : L) : Prop :=
  match s with Star => exists C, CR C /\ X = deg C | Box => X = JDG end.
Definition FDown (s : fsort) : L := match s with Star => JDG | Box => JB end.
Definition Fcong (i : Empty_set) (s : fsort) (X X' : L) : Prop := match i with end.
Definition Feqv (i : Empty_set) (s : fsort) (a a' : FV) : Prop := match i with end.
Definition Fup (v : FV) : L := match v with vK C => deg C | vJ => JDG | _ => LDummy FV end.
Definition isCode (v : FV) : Prop := v = vJ \/ exists C, CR C /\ v = vK C.
Definition Fdown (X : L) : FV := epsilon (inhabits vdum) (fun v => isCode v /\ Fup v = X).

Definition Cpi (X : L) (Y : FV -> L) : tm -> Prop := fun t =>
  forall a b A' B' v, fcar X a -> frlz X b a -> SN A' -> SN B' -> fcar (Y a) v ->
    frlz (Y a) (App A' B' t b) v.
Definition FPiD (X : L) (Y : FV -> L) : L := deg (Cpi X Y).
Definition FlamD (X : L) (Y : FV -> L) (F : FV -> FV) : FV := vC (Cpi X Y).
Definition FappU (X : L) (Y : FV -> L) (b : FV) (a : FV) : FV :=
  epsilon (inhabits vdum) (fcar (Y a)).

(* ---------- small facts ---------- *)

Lemma CR_ext (P Q : tm -> Prop) : (forall t, P t <-> Q t) -> CR P -> CR Q.
Proof.
  intros H [H1 H2 H3]. split.
  - intros t Ht. apply H1, H, Ht.
  - intros t u Ht Hs. apply H. eapply H2; [apply H, Ht | exact Hs].
  - intros t Hn Hu. apply H. apply H3; [exact Hn|]. intros u Hs. apply H, Hu, Hs.
Qed.

Lemma deg_inj C C' : deg C = deg C' -> C = C'.
Proof.
  intro H. pose proof (equal_f (f_equal (fcar) H) (vC C)) as E. cbn in E.
  assert (E2 : vC C = vC C') by (rewrite <- E; reflexivity). injection E2; auto.
Qed.

Lemma deg_ne_JDG C : deg C <> JDG.
Proof.
  intro H. pose proof (equal_f (f_equal (fcar) H) (vK (@SN fsort))) as E. cbn in E.
  assert (E2 : vK (@SN fsort) = vC C) by (rewrite E; exists (@SN fsort); split; [exact CR_SN | reflexivity]).
  discriminate.
Qed.

Lemma JB_ne_JDG : JB <> JDG.
Proof.
  intro H. pose proof (equal_f (f_equal (fcar) H) vJ) as E. cbn in E.
  assert (E2 : exists C, CR C /\ vJ = vK C) by (rewrite <- E; reflexivity).
  destruct E2 as [C [_ E3]]. discriminate.
Qed.

Lemma Fup_inj v v' : isCode v -> isCode v' -> Fup v = Fup v' -> v = v'.
Proof.
  intros [->|[C [_ ->]]] [->|[C' [_ ->]]]; cbn; intro H; auto.
  - exfalso. apply (deg_ne_JDG C'). auto.
  - exfalso. apply (deg_ne_JDG C). auto.
  - rewrite (deg_inj _ _ H). reflexivity.
Qed.

Lemma Fdown_spec X : inU FV FUp X -> isCode (Fdown X) /\ Fup (Fdown X) = X.
Proof.
  intros [s Hs]. apply (epsilon_spec (inhabits vdum) (fun v => isCode v /\ Fup v = X)).
  destruct s; cbn in Hs.
  - destruct Hs as [C [HC ->]]. exists (vK C). split; [right; exists C; auto | reflexivity].
  - subst. exists vJ. split; [left; reflexivity | reflexivity].
Qed.

Lemma adm_deg X Y : Admissible frl Empty_set FV FUp Fcong Feqv X Y ->
  forall a, fcar X a -> exists C, CR C /\ Y a = deg C.
Proof.
  intros [s1 [s2 [s3 [[-> _] [_ [HY _]]]]]] a Ha. exact (HY a Ha).
Qed.

Lemma deg_eps C : epsilon (inhabits vdum) (fcar (deg C)) = vC C.
Proof.
  apply (epsilon_spec (inhabits vdum) (fcar (deg C))). exists (vC C). reflexivity.
Qed.

Lemma SN_App_inv3 (A B a c : tm) : SN (App A B a c) -> SN a.
Proof.
  intro H. remember (App A B a c) as u eqn:E. revert A B a c E.
  induction H as [u _ IH]; intros A B a c ->. constructor; intros a' Hs.
  eapply IH; [apply st_app3; exact Hs | reflexivity].
Qed.

(* the product lemma (2.2), specialised: realizers of the unique carrier form a candidate *)
Lemma Cpi_CR X Y : Sat FV X -> (forall a, fcar X a -> Sat FV (Y a)) -> CR (Cpi X Y).
Proof.
  intros HX HY. split.
  - intros t Ht. destruct HX as [[a Ha] HXc]. destruct (HY a Ha) as [[v Hv] HYc].
    apply (SN_App_inv3 (Srt Star) (Srt Star) t (Var 0)).
    apply (cr1 _ (HYc v Hv)). apply Ht; auto.
    + apply CR_var. exact (HXc a Ha).
    + constructor; intros u Hs; inversion Hs.
    + constructor; intros u Hs; inversion Hs.
  - intros t u Ht Hs a b A' B' v Ha Hb HA HB Hv.
    apply (cr2 _ (proj2 (HY a Ha) v Hv) (App A' B' t b)); [apply Ht; auto | apply st_app3; exact Hs].
  - intros t Hn Hred a b A' B' v Ha Hb HA HB Hv.
    pose proof (proj2 (HY a Ha) v Hv) as CY. pose proof (proj2 HX a Ha) as CX.
    pose proof (cr1 _ CX b Hb) as Hbs. revert B' HB b Hb Hbs.
    induction HA as [A' HA IHA]. intros B' HB.
    induction HB as [B' HB IHB]. intros b Hb Hbs. induction Hbs as [b Hbs IHb].
    apply (cr3 _ CY); [exact Logic.I|]. intros u Hs. inversion Hs; subst.
    + cbn in Hn. contradiction.
    + apply IHA; [assumption | constructor; assumption | assumption | constructor; assumption].
    + apply IHB; [assumption | assumption | constructor; assumption].
    + match goal with H : step t ?t' |- _ => apply (Hred _ H) end;
        try assumption; constructor; assumption.
    + apply IHb; [assumption | eapply (cr2 _ CX); eassumption].
Qed.

(* ---------- the model satisfies all hypotheses ---------- *)

Theorem F_SN : forall G a T, typ fax frl G a T -> SN a.
Proof.
  apply (@typed_SN fsort fax frl Empty_set FV vdum FUp FDown Fcong Feqv Fup Fdown FPiD FlamD FappU).
  - (* C11 *)
    intros [|] X HX; cbn in HX.
    + destruct HX as [C [HC ->]]. split; [exists (vC C); reflexivity|].
      intros a Ha. cbn in Ha. subst a. apply (CR_ext C); [|exact HC].
      intro t; cbn; tauto.
    + subst X. split; [exists (vK (@SN fsort)); exists (@SN fsort); split; [exact CR_SN | reflexivity]|].
      intros a Ha. apply (CR_ext (@SN fsort)); [|exact CR_SN]. intro t; cbn; tauto.
  - (* C11D *)
    intros [|] a t Ha; cbn in *; tauto.
  - (* C12 *)
    intros s1 s2 [-> ->]. reflexivity.
  - (* up_Up *)
    intros [|] a Ha; cbn in Ha.
    + destruct Ha as [C [HC ->]]. exists C. auto.
    + subst a. reflexivity.
  - (* down_Down *)
    intros s X HX. assert (HU : inU FV FUp X) by (exists s; exact HX).
    destruct (Fdown_spec X HU) as [Hc Hf]. destruct s; cbn in HX.
    + destruct HX as [C [HC ->]]. destruct Hc as [Hj|[C' [HC' Hk]]].
      * rewrite Hj in Hf. cbn in Hf. exfalso. apply (deg_ne_JDG C). auto.
      * cbn. exists C'. auto.
    + subst X. destruct Hc as [Hj|[C' [HC' Hk]]]; [exact Hj|].
      rewrite Hk in Hf. cbn in Hf. exfalso. exact (deg_ne_JDG C' Hf).
  - (* up_down *)
    intros X HX. apply (Fdown_spec X HX).
  - (* down_up *)
    intros a [s Ha]. assert (Hc : isCode a).
    { destruct s; cbn in Ha; [right; exact Ha | left; exact Ha]. }
    assert (HU : inU FV FUp (Fup a)).
    { exists s. destruct s; cbn in Ha.
      - destruct Ha as [C [HC ->]]. exists C. auto.
      - subst. reflexivity. }
    destruct (Fdown_spec _ HU) as [Hc' Hf]. apply Fup_inj; auto.
  - (* C13 *)
    intros s1 s2 s3 X Y [-> ->] [HX [HY _]]. exists (Cpi X Y). split; [|reflexivity].
    apply Cpi_CR.
    + destruct s1; cbn in HX.
      * destruct HX as [C [HC ->]]. split; [exists (vC C); reflexivity|].
        intros a Ha. cbn in Ha. subst. apply (CR_ext C); [intro t; cbn; tauto | exact HC].
      * subst. split; [exists (vK (@SN fsort)); exists (@SN fsort); split; [exact CR_SN | reflexivity]|].
        intros a Ha. apply (CR_ext (@SN fsort)); [intro t; cbn; tauto | exact CR_SN].
    + intros a Ha. destruct (HY a Ha) as [C [HC ->]]. split; [exists (vC C); reflexivity|].
      intros a' Ha'. cbn in Ha'. subst. apply (CR_ext C); [intro t; cbn; tauto | exact HC].
  - (* Pi_lam_car *)
    intros. reflexivity.
  - (* Pi_beta *)
    intros X Y F a Hadm [HF _] Ha. destruct (adm_deg X Y Hadm a Ha) as [C [_ HYa]].
    unfold FappU. rewrite HYa. rewrite deg_eps. pose proof (HF a Ha) as H. rewrite HYa in H.
    cbn in H. symmetry. exact H.
  - (* Pi_app_car *)
    intros X Y b Hadm _. split; [| intros []].
    intros a Ha. destruct (adm_deg X Y Hadm a Ha) as [C [_ HYa]].
    unfold FappU. rewrite HYa, deg_eps. reflexivity.
  - (* Pi_lam_rlz *)
    intros X Y F t Hadm [HF _] HR. split; [reflexivity|].
    intros a b A' B' v Ha Hb HA HB Hv. destruct (adm_deg X Y Hadm a Ha) as [C [_ HYa]].
    assert (Hv' : v = F a).
    { pose proof (HF a Ha) as H. rewrite HYa in H, Hv. cbn in H, Hv. congruence. }
    subst v. apply HR; assumption.
  - (* Pi_app_rlz *)
    intros X Y b t Hadm _ [_ Ht] a b' A' B' Ha Hb HA HB.
    destruct (adm_deg X Y Hadm a Ha) as [C [_ HYa]].
    apply Ht; auto. unfold FappU. rewrite HYa, deg_eps. reflexivity.
  - intros [].   (* C21 *)
  - intros [].   (* C22 *)
  - intros [].   (* C31 *)
  - intros [].   (* C32 *)
  - intros [].   (* cong_refl *)
  - intros [].   (* eqv_refl *)
  - (* C0 *)
    intros [|] [|] Hn E; auto.
    + exfalso. apply Hn. exists Box. reflexivity.
    + exfalso. cbn in E. exact (JB_ne_JDG E).
Qed.

Corollary F_SN0 : forall G a T, typ0 fax frl G a T -> SN a.
Proof. intros G a T H. apply (F_SN G a T). apply typ0_typ. exact H. Qed.

