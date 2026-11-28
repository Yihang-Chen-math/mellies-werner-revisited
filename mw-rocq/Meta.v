(* Syntactic metatheory for |-+ and its equivalence with the original system (Casinghino Fig. 2),
   whose application rule has no well-formedness premise.  This discharges (S0)-(S2). *)
From Stdlib Require Import Arith Lia List FunctionalExtensionality.
From MW Require Import Syntax.
Import ListNotations.

Section Meta.
Context {sort : Type} (ax : sort -> sort -> Prop) (rl : sort -> sort -> sort -> Prop).
Local Abbreviation term := (term sort).
Local Abbreviation typ := (typ ax rl).
Local Abbreviation wf := (wf ax rl).

(* ---------- renaming as substitution, reduction under substitution ---------- *)

Lemma upren_up xi : (fun n => @Var sort (upren xi n)) = Syntax.up (fun n => Var (xi n)).
Proof. apply functional_extensionality; intros [|n]; reflexivity. Qed.

Lemma ren_as_subst t : forall xi, ren xi t = subst (fun n => @Var sort (xi n)) t.
Proof.
  induction t; intros; cbn;
    try rewrite IHt1; try rewrite IHt2; try rewrite IHt3; try rewrite IHt4;
    try rewrite upren_up; reflexivity.
Qed.

Lemma red_subst (t u : term) sg : red t u -> red (subst sg t) (subst sg u).
Proof. induction 1; [constructor | econstructor; [apply step_subst; eassumption | assumption]]. Qed.

Lemma red_ren (t u : term) xi : red t u -> red (ren xi t) (ren xi u).
Proof. rewrite !ren_as_subst. apply red_subst. Qed.

Lemma ren_beta xi (c B : term) :
  ren xi (subst (beta c) B) = subst (beta (ren xi c)) (ren (upren xi) B).
Proof.
  rewrite ren_subst, subst_ren. f_equal.
  apply functional_extensionality; intros [|n]; reflexivity.
Qed.

Lemma subst_var_ren (xi : nat -> nat) (t : term) : subst (fun n => Var (xi n)) t = ren xi t.
Proof. symmetry. apply ren_as_subst. Qed.

(* ---------- generation for Pi and validity of contexts ---------- *)

Lemma peel_pi G A B T : typ G (Pi A B) T ->
  exists s1 s2 s3, rl s1 s2 s3 /\ typ G A (Srt s1) /\ typ (A :: G) B (Srt s2).
Proof.
  intro H. remember (Pi A B) as t eqn:E. revert A B E.
  induction H; intros A0 B0 E; try discriminate.
  - injection E; intros; subst. eauto 10.
  - eapply IHtyp1; eauto.
Qed.

Lemma typ_wf G t T : typ G t T -> wf G.
Proof. induction 1; auto. Qed.

(* ---------- renaming lemma ---------- *)

Definition rctx (xi : nat -> nat) (G D : list term) := forall n A, nth_error G n = Some A ->
  exists A', nth_error D (xi n) = Some A' /\ lift (S (xi n)) A' = ren xi (lift (S n) A).

Lemma rctx_up xi G D A : rctx xi G D -> rctx (upren xi) (A :: G) (ren xi A :: D).
Proof.
  intros H [|n] A0 E; cbn in E.
  - injection E; intros <-. exists (ren xi A). split; [reflexivity|].
    unfold lift. rewrite !ren_ren. reflexivity.
  - destruct (H n A0 E) as [A' [E1 E2]]. exists A'. split; [exact E1|].
    unfold lift in *. transitivity (ren S (ren (fun k => S (xi n) + k) A')).
    + rewrite ren_ren. reflexivity.
    + rewrite E2, !ren_ren. reflexivity.
Qed.

Lemma typ_ren G t T : typ G t T -> forall xi D, rctx xi G D -> wf D -> typ D (ren xi t) (ren xi T).
Proof.
  induction 1; intros xi D HR HD.
  - cbn. constructor; assumption.
  - destruct (HR n A H0) as [A' [E1 E2]].
    change (typ D (Var (xi n)) (ren xi (lift (S n) A))). rewrite <- E2.
    constructor; assumption.
  - cbn [ren]. assert (HA : typ D (ren xi A) (Srt s1)) by (apply (IHtyp1 xi D HR HD)).
    eapply t_pi; [eassumption | exact HA |].
    apply (IHtyp2 (upren xi) (ren xi A :: D)); [apply rctx_up; exact HR | econstructor; exact HA].
  - cbn [ren]. assert (HP : typ D (Pi (ren xi A) (ren (upren xi) B)) (Srt s)) by
      (apply (IHtyp1 xi D HR HD)).
    destruct (peel_pi _ _ _ _ HP) as [s1 [s2 [s3 [_ [HA _]]]]].
    eapply t_lam; [exact HP|].
    apply (IHtyp2 (upren xi) (ren xi A :: D)); [apply rctx_up; exact HR | econstructor; exact HA].
  - rewrite ren_beta. cbn [ren]. eapply t_app.
    + apply (IHtyp1 xi D HR HD).
    + apply (IHtyp2 xi D HR HD).
    + apply (IHtyp3 xi D HR HD).
  - eapply t_conv; [apply (IHtyp1 xi D HR HD) | apply (IHtyp2 xi D HR HD) |].
    destruct H1; [left | right]; apply red_ren; assumption.
Qed.

Lemma weaken G t T B : typ G t T -> wf (B :: G) -> typ (B :: G) (ren S t) (ren S T).
Proof.
  intros H Hw. apply (typ_ren _ _ _ H S (B :: G)); [|exact Hw].
  intros n A E. exists A. split; [exact E|]. unfold lift. rewrite ren_ren. reflexivity.
Qed.

Lemma wf_nth_typ G : wf G -> forall n A, nth_error G n = Some A ->
  exists s, typ G (lift (S n) A) (Srt s).
Proof.
  induction G as [|B G IH]; intros HG n A E; [destruct n; discriminate|].
  inversion HG as [|G' B' s Hty]; subst.
  destruct n as [|n]; cbn in E.
  - injection E; intros <-. exists s. exact (weaken _ _ _ _ Hty HG).
  - destruct (IH (typ_wf _ _ _ Hty) n A E) as [s' Hs]. exists s'.
    pose proof (weaken _ _ _ B Hs HG) as Hw. unfold lift in *. rewrite ren_ren in Hw. exact Hw.
Qed.

(* ---------- substitution lemma ---------- *)

Definition sctx (sg : nat -> term) (G D : list term) :=
  forall n A, nth_error G n = Some A -> typ D (sg n) (subst sg (lift (S n) A)).

Lemma sctx_up sg G D A s : sctx sg G D -> typ D (subst sg A) (Srt s) ->
  sctx (Syntax.up sg) (A :: G) (subst sg A :: D).
Proof.
  intros H HA [|n] A0 E; cbn in E.
  - injection E; intros <-.
    change (typ (subst sg A :: D) (Var 0) (subst (Syntax.up sg) (lift 1 A))).
    replace (subst (Syntax.up sg) (lift 1 A)) with (lift 1 (subst sg A)).
    + apply t_var; [econstructor; exact HA | reflexivity].
    + unfold lift. rewrite subst_ren, ren_subst. reflexivity.
  - change (typ (subst sg A :: D) (ren S (sg n)) (subst (Syntax.up sg) (lift (S (S n)) A0))).
    replace (subst (Syntax.up sg) (lift (S (S n)) A0)) with (ren S (subst sg (lift (S n) A0))).
    + apply weaken; [apply H; exact E | econstructor; exact HA].
    + unfold lift. rewrite ren_subst, !subst_ren. reflexivity.
Qed.

Lemma typ_subst G t T : typ G t T -> forall sg D, sctx sg G D -> wf D ->
  typ D (subst sg t) (subst sg T).
Proof.
  induction 1; intros sg D HS HD.
  - cbn. constructor; assumption.
  - cbn [subst]. apply HS. assumption.
  - cbn [subst]. assert (HA : typ D (subst sg A) (Srt s1)) by (apply (IHtyp1 sg D HS HD)).
    eapply t_pi; [eassumption | exact HA |].
    apply (IHtyp2 (Syntax.up sg) (subst sg A :: D));
      [eapply sctx_up; eassumption | econstructor; exact HA].
  - cbn [subst].
    assert (HP : typ D (Pi (subst sg A) (subst (Syntax.up sg) B)) (Srt s)) by
      (apply (IHtyp1 sg D HS HD)).
    destruct (peel_pi _ _ _ _ HP) as [s1 [s2 [s3 [_ [HA _]]]]].
    eapply t_lam; [exact HP|].
    apply (IHtyp2 (Syntax.up sg) (subst sg A :: D));
      [eapply sctx_up; eassumption | econstructor; exact HA].
  - rewrite beta_comm. cbn [subst]. eapply t_app.
    + apply (IHtyp1 sg D HS HD).
    + apply (IHtyp2 sg D HS HD).
    + apply (IHtyp3 sg D HS HD).
  - eapply t_conv; [apply (IHtyp1 sg D HS HD) | apply (IHtyp2 sg D HS HD) |].
    destruct H1; [left | right]; apply red_subst; assumption.
Qed.

Lemma sctx_beta G (c A : term) : wf G -> typ G c A -> sctx (beta c) (A :: G) G.
Proof.
  intros HG Hc [|n] A0 E; cbn in E.
  - injection E; intros <-. change (typ G c (subst (beta c) (ren (fun k => 1 + k) A))).
    rewrite subst_ren. change (typ G c (subst Var A)). rewrite subst_id. exact Hc.
  - change (typ G (Var n) (subst (beta c) (ren (fun k => S (S n) + k) A0))).
    rewrite subst_ren. change (typ G (Var n) (subst (fun k => Var (S n + k)) A0)).
    rewrite subst_var_ren. apply t_var; assumption.
Qed.

(* ---------- correctness of types ---------- *)

Lemma cot G t T : typ G t T -> (exists s, T = Srt s) \/ (exists s, typ G T (Srt s)).
Proof.
  induction 1.
  - left; eauto.
  - right. apply wf_nth_typ; assumption.
  - left; eauto.
  - right; eauto.
  - right. destruct (peel_pi _ _ _ _ H1) as [s1 [s2 [s3 [_ [_ HB]]]]].
    exists s2. pose proof (typ_wf _ _ _ H) as HG.
    exact (typ_subst _ _ _ HB (beta c) G (sctx_beta G c A HG H0) HG).
  - right; eauto.
Qed.

End Meta.

(* ---------- the original system (no premise on the Pi type in the application rule) ---------- *)

Section Orig.
Context {sort : Type} (ax : sort -> sort -> Prop) (rl : sort -> sort -> sort -> Prop).
Local Abbreviation term := (term sort).

Inductive typ0 : list term -> term -> term -> Prop :=
| o_sort G s1 s2 : wf0 G -> ax s1 s2 -> typ0 G (Srt s1) (Srt s2)
| o_var G n A : wf0 G -> nth_error G n = Some A -> typ0 G (Var n) (lift (S n) A)
| o_pi G A B s1 s2 s3 : rl s1 s2 s3 -> typ0 G A (Srt s1) -> typ0 (A :: G) B (Srt s2) ->
    typ0 G (Pi A B) (Srt s3)
| o_lam G A B b s : typ0 G (Pi A B) (Srt s) -> typ0 (A :: G) b B -> typ0 G (Lam A B b) (Pi A B)
| o_app G A B a c : typ0 G a (Pi A B) -> typ0 G c A -> typ0 G (App A B a c) (subst (beta c) B)
| o_conv G a A B s : typ0 G a A -> typ0 G B (Srt s) -> red A B \/ red B A -> typ0 G a B
with wf0 : list term -> Prop :=
| wf0_nil : wf0 []
| wf0_cons G A s : typ0 G A (Srt s) -> wf0 (A :: G).

Scheme typ0_mut := Minimality for typ0 Sort Prop
with wf0_mut := Minimality for wf0 Sort Prop.

Theorem typ0_typ G t T : typ0 G t T -> typ ax rl G t T.
Proof.
  intro H. apply (typ0_mut (typ ax rl) (wf ax rl)); intros; try (econstructor; eassumption).
  - destruct (cot ax rl _ _ _ H1) as [[s0 E] | [s0 Hs]]; [discriminate|].
    eapply t_app; eassumption.
  - exact H.
Qed.

End Orig.
