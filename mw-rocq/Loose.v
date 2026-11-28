(* Section 7 of Mellies--Werner, first half (valid for EVERY PTS):
   - loose reduction (labels of a redex ignored) is confluent on pseudo-terms (their Lemma 13);
   - subject reduction for tight reduction in |-+ (their Lemma 5);
   - a well-typed tight-normal term is loose-normal (core of their Theorem 3);
   - simulation: on well-typed terms one loose step is matched by >= 1 tight steps
     (this argument is implicit in their Corollary 2);
   hence: if all typed terms are tight-SN, all typed terms are loose-SN. *)
From Stdlib Require Import Arith Lia List FunctionalExtensionality Classical.
From MW Require Import Syntax Meta.
Import ListNotations.

Section Loose.
Context {sort : Type}.
Local Abbreviation term := (term sort).

(* ---------- loose reduction ---------- *)

Inductive lstep : term -> term -> Prop :=
| ls_beta A B A' B' b c : lstep (App A B (Lam A' B' b) c) (subst (beta c) b)
| ls_pi1 A A' B : lstep A A' -> lstep (Pi A B) (Pi A' B)
| ls_pi2 A B B' : lstep B B' -> lstep (Pi A B) (Pi A B')
| ls_lam1 A A' B b : lstep A A' -> lstep (Lam A B b) (Lam A' B b)
| ls_lam2 A B B' b : lstep B B' -> lstep (Lam A B b) (Lam A B' b)
| ls_lam3 A B b b' : lstep b b' -> lstep (Lam A B b) (Lam A B b')
| ls_app1 A A' B a c : lstep A A' -> lstep (App A B a c) (App A' B a c)
| ls_app2 A B B' a c : lstep B B' -> lstep (App A B a c) (App A B' a c)
| ls_app3 A B a a' c : lstep a a' -> lstep (App A B a c) (App A B a' c)
| ls_app4 A B a c c' : lstep c c' -> lstep (App A B a c) (App A B a c').

Inductive lred : term -> term -> Prop :=
| lred_refl t : lred t t
| lred_step t u v : lstep t u -> lred u v -> lred t v.

Inductive lconv : term -> term -> Prop :=
| lc_red t u : lred t u -> lconv t u
| lc_sym t u : lconv t u -> lconv u t
| lc_trans t u v : lconv t u -> lconv u v -> lconv t v.

Definition lnf (t : term) := forall u, ~ lstep t u.
Definition tnf (t : term) := forall u, ~ step t u.

Lemma lred_trans t u v : lred t u -> lred u v -> lred t v.
Proof. induction 1; [auto | intros; econstructor; eauto]. Qed.

Lemma red_trans (t u v : term) : red t u -> red u v -> red t v.
Proof. induction 1; [auto | intros; econstructor; eauto]. Qed.

Lemma red_one (t u : term) : step t u -> red t u.
Proof. intro; econstructor; [eassumption | constructor]. Qed.

Lemma step_lstep (t u : term) : step t u -> lstep t u.
Proof. induction 1; constructor; assumption. Qed.

Lemma red_lred (t u : term) : red t u -> lred t u.
Proof. induction 1; econstructor; eauto using step_lstep. Qed.

Lemma red_lconv (t u : term) : red t u -> lconv t u.
Proof. intro; apply lc_red, red_lred; assumption. Qed.

Ltac cong_tac := let H := fresh in intro H; induction H;
  [constructor | econstructor; [constructor; eassumption | assumption]].

Lemma lred_pi1 A A' B : lred A A' -> lred (Pi A B) (Pi A' B). Proof. cong_tac. Qed.
Lemma lred_pi2 A B B' : lred B B' -> lred (Pi A B) (Pi A B'). Proof. cong_tac. Qed.
Lemma lred_lam1 A A' B b : lred A A' -> lred (Lam A B b) (Lam A' B b). Proof. cong_tac. Qed.
Lemma lred_lam2 A B B' b : lred B B' -> lred (Lam A B b) (Lam A B' b). Proof. cong_tac. Qed.
Lemma lred_lam3 A B b b' : lred b b' -> lred (Lam A B b) (Lam A B b'). Proof. cong_tac. Qed.
Lemma lred_app1 A A' B a c : lred A A' -> lred (App A B a c) (App A' B a c). Proof. cong_tac. Qed.
Lemma lred_app2 A B B' a c : lred B B' -> lred (App A B a c) (App A B' a c). Proof. cong_tac. Qed.
Lemma lred_app3 A B a a' c : lred a a' -> lred (App A B a c) (App A B a' c). Proof. cong_tac. Qed.
Lemma lred_app4 A B a c c' : lred c c' -> lred (App A B a c) (App A B a c'). Proof. cong_tac. Qed.

Lemma red_pi1 (A A' B : term) : red A A' -> red (Pi A B) (Pi A' B). Proof. cong_tac. Qed.
Lemma red_pi2 (A B B' : term) : red B B' -> red (Pi A B) (Pi A B'). Proof. cong_tac. Qed.
Lemma red_lam1 (A A' B b : term) : red A A' -> red (Lam A B b) (Lam A' B b). Proof. cong_tac. Qed.
Lemma red_lam2 (A B B' b : term) : red B B' -> red (Lam A B b) (Lam A B' b). Proof. cong_tac. Qed.
Lemma red_lam3 (A B b b' : term) : red b b' -> red (Lam A B b) (Lam A B b'). Proof. cong_tac. Qed.
Lemma red_app1 (A A' B a c : term) : red A A' -> red (App A B a c) (App A' B a c). Proof. cong_tac. Qed.
Lemma red_app2 (A B B' a c : term) : red B B' -> red (App A B a c) (App A B' a c). Proof. cong_tac. Qed.
Lemma red_app3 (A B a a' c : term) : red a a' -> red (App A B a c) (App A B a' c). Proof. cong_tac. Qed.
Lemma red_app4 (A B a c c' : term) : red c c' -> red (App A B a c) (App A B a c'). Proof. cong_tac. Qed.

Lemma red_pi (A A' B B' : term) : red A A' -> red B B' -> red (Pi A B) (Pi A' B').
Proof. intros; eapply red_trans; [apply red_pi1 | apply red_pi2]; eassumption. Qed.
Lemma red_lam (A A' B B' b b' : term) : red A A' -> red B B' -> red b b' -> red (Lam A B b) (Lam A' B' b').
Proof.
  intros; eapply red_trans; [apply red_lam1; eassumption|].
  eapply red_trans; [apply red_lam2; eassumption | apply red_lam3; eassumption].
Qed.
Lemma red_app (A A' B B' a a' c c' : term) :
  red A A' -> red B B' -> red a a' -> red c c' -> red (App A B a c) (App A' B' a' c').
Proof.
  intros; eapply red_trans; [apply red_app1; eassumption|].
  eapply red_trans; [apply red_app2; eassumption|].
  eapply red_trans; [apply red_app3; eassumption | apply red_app4; eassumption].
Qed.

Lemma red_up (sg tau : nat -> term) : (forall n, red (sg n) (tau n)) ->
  forall n, red (Syntax.up sg n) (Syntax.up tau n).
Proof. intros H [|n]; cbn; [constructor | apply red_ren, H]. Qed.

Lemma red_subst_arg (t : term) : forall sg tau, (forall n, red (sg n) (tau n)) ->
  red (subst sg t) (subst tau t).
Proof.
  induction t; intros sg tau H; cbn [subst].
  - constructor.
  - apply H.
  - apply red_pi; [apply IHt1 | apply IHt2]; auto using red_up.
  - apply red_lam; [apply IHt1 | apply IHt2 | apply IHt3]; auto using red_up.
  - apply red_app; [apply IHt1 | apply IHt2 | apply IHt3 | apply IHt4]; auto using red_up.
Qed.

Lemma red_beta_arg (B c c' : term) : red c c' -> red (subst (beta c) B) (subst (beta c') B).
Proof. intro H. apply red_subst_arg. intros [|n]; cbn; [exact H | constructor]. Qed.

(* ---------- parallel reduction and confluence (Takahashi) ---------- *)

Inductive par : term -> term -> Prop :=
| p_srt s : par (Srt s) (Srt s)
| p_var n : par (Var n) (Var n)
| p_pi A A' B B' : par A A' -> par B B' -> par (Pi A B) (Pi A' B')
| p_lam A A' B B' b b' : par A A' -> par B B' -> par b b' -> par (Lam A B b) (Lam A' B' b')
| p_app A A' B B' a a' c c' : par A A' -> par B B' -> par a a' -> par c c' ->
    par (App A B a c) (App A' B' a' c')
| p_beta A B A0 B0 b b' c c' : par b b' -> par c c' ->
    par (App A B (Lam A0 B0 b) c) (subst (beta c') b').

Lemma par_refl t : par t t.
Proof. induction t; constructor; assumption. Qed.

Lemma lstep_par t u : lstep t u -> par t u.
Proof. induction 1; constructor; auto using par_refl. Qed.

Lemma par_lred t u : par t u -> lred t u.
Proof.
  induction 1.
  - constructor.
  - constructor.
  - eapply lred_trans; [apply lred_pi1 | apply lred_pi2]; eassumption.
  - eapply lred_trans; [apply lred_lam1; eassumption|].
    eapply lred_trans; [apply lred_lam2; eassumption | apply lred_lam3; eassumption].
  - eapply lred_trans; [apply lred_app1; eassumption|].
    eapply lred_trans; [apply lred_app2; eassumption|].
    eapply lred_trans; [apply lred_app3; eassumption | apply lred_app4; eassumption].
  - eapply lred_trans; [apply lred_app3, lred_lam3; eassumption|].
    eapply lred_trans; [apply lred_app4; eassumption|].
    econstructor; [apply ls_beta | constructor].
Qed.

Lemma par_ren t u : par t u -> forall xi, par (ren xi t) (ren xi u).
Proof.
  induction 1; intros xi; cbn [ren]; try (constructor; auto; fail).
  rewrite ren_beta. apply p_beta; auto.
Qed.

Lemma par_up (sg tau : nat -> term) : (forall n, par (sg n) (tau n)) ->
  forall n, par (Syntax.up sg n) (Syntax.up tau n).
Proof. intros H [|n]; cbn; [constructor | apply par_ren, H]. Qed.

Lemma par_subst t u : par t u -> forall sg tau, (forall n, par (sg n) (tau n)) ->
  par (subst sg t) (subst tau u).
Proof.
  induction 1; intros sg tau Hst; cbn [subst]; try (constructor; auto using par_up; fail).
  - apply Hst.
  - rewrite beta_comm. apply p_beta; auto using par_up.
Qed.

Fixpoint rho (t : term) : term :=
  match t with
  | Srt s => Srt s
  | Var n => Var n
  | Pi A B => Pi (rho A) (rho B)
  | Lam A B b => Lam (rho A) (rho B) (rho b)
  | App A B a c =>
      match a with
      | Lam _ _ b => subst (beta (rho c)) (rho b)
      | _ => App (rho A) (rho B) (rho a) (rho c)
      end
  end.

Lemma par_rho t u : par t u -> par u (rho t).
Proof.
  induction 1 as [s|n|A A' B B' _ IHA _ IHB|A A' B B' b b' _ IHA _ IHB _ IHb
                 |A A' B B' a a' c c' _ IHA _ IHB Ha IHa _ IHc|A B A0 B0 b b' c c' _ IHb _ IHc].
  - constructor.
  - constructor.
  - cbn [rho]. constructor; assumption.
  - cbn [rho]. constructor; assumption.
  - destruct a as [s|n|X Y|X Y z|X Y z w].
    + change (par (App A' B' a' c') (App (rho A) (rho B) (rho (Srt s)) (rho c))).
      constructor; assumption.
    + change (par (App A' B' a' c') (App (rho A) (rho B) (rho (Var n)) (rho c))).
      constructor; assumption.
    + change (par (App A' B' a' c') (App (rho A) (rho B) (rho (Pi X Y)) (rho c))).
      constructor; assumption.
    + change (par (App A' B' a' c') (subst (beta (rho c)) (rho z))).
      inversion Ha; subst. cbn [rho] in IHa. inversion IHa; subst.
      apply p_beta; assumption.
    + change (par (App A' B' a' c') (App (rho A) (rho B) (rho (App X Y z w)) (rho c))).
      constructor; assumption.
  - cbn [rho]. apply par_subst; [assumption|]. intros [|n]; cbn; [assumption | constructor].
Qed.

Lemma par_strip t u v : par t u -> lred t v -> exists w, lred u w /\ par v w.
Proof.
  intros H1 H2. revert u H1. induction H2 as [t|t t1 v Hs Hr IH]; intros u H1.
  - exists u. split; [constructor | assumption].
  - pose proof (lstep_par _ _ Hs) as H3.
    destruct (IH (rho t) (par_rho _ _ H3)) as [w [Hw1 Hw2]].
    exists w. split; [eapply lred_trans; [apply par_lred, par_rho; exact H1 | exact Hw1] | exact Hw2].
Qed.

Lemma lred_confluent t u v : lred t u -> lred t v -> exists w, lred u w /\ lred v w.
Proof.
  intros H1. revert v. induction H1 as [t|t t1 u Hs Hr IH]; intros v H2.
  - exists v. split; [assumption | constructor].
  - destruct (par_strip _ _ _ (lstep_par _ _ Hs) H2) as [w0 [Hw0 Hp]].
    destruct (IH _ Hw0) as [w [H3 H4]].
    exists w. split; [exact H3 | eapply lred_trans; [apply par_lred; exact Hp | exact H4]].
Qed.

Lemma lconv_cr t u : lconv t u -> exists w, lred t w /\ lred u w.
Proof.
  induction 1 as [t u H|t u _ [w [H1 H2]]|t u v _ [w1 [H1 H2]] _ [w2 [H3 H4]]].
  - exists u. split; [assumption | constructor].
  - exists w. split; assumption.
  - destruct (lred_confluent _ _ _ H2 H3) as [w [H5 H6]].
    exists w. split; eapply lred_trans; eassumption.
Qed.

Lemma lred_lnf t u : lnf t -> lred t u -> u = t.
Proof. intros H Hr. destruct Hr as [|t v u Hs _]; [reflexivity | exfalso; exact (H _ Hs)]. Qed.

Lemma lnf_conv_eq t u : lnf t -> lnf u -> lconv t u -> t = u.
Proof.
  intros Ht Hu Hc. destruct (lconv_cr _ _ Hc) as [w [H1 H2]].
  rewrite <- (lred_lnf _ _ Ht H1). exact (lred_lnf _ _ Hu H2).
Qed.

Lemma lred_pi_inv A B w : lred (Pi A B) w -> exists A1 B1, w = Pi A1 B1 /\ lred A A1 /\ lred B B1.
Proof.
  intro H. remember (Pi A B) as t eqn:E. revert A B E.
  induction H as [t|t u v Hs Hr IH]; intros A B E; subst.
  - exists A, B. split; [reflexivity | split; constructor].
  - inversion Hs; subst.
    + destruct (IH _ _ eq_refl) as [A1 [B1 [E [K1 K2]]]].
      exists A1, B1. split; [exact E | split; [econstructor; eassumption | exact K2]].
    + destruct (IH _ _ eq_refl) as [A1 [B1 [E [K1 K2]]]].
      exists A1, B1. split; [exact E | split; [exact K1 | econstructor; eassumption]].
Qed.

Lemma pi_inj A B A' B' : lconv (Pi A B) (Pi A' B') -> lconv A A' /\ lconv B B'.
Proof.
  intro H. destruct (lconv_cr _ _ H) as [w [H1 H2]].
  destruct (lred_pi_inv _ _ _ H1) as [A1 [B1 [E [HA HB]]]].
  destruct (lred_pi_inv _ _ _ H2) as [A2 [B2 [E' [HA' HB']]]].
  subst w. injection E'; intros; subst.
  split; (eapply lc_trans; [apply lc_red; eassumption | apply lc_sym, lc_red; eassumption]).
Qed.

(* ---------- inversion and subject reduction for |-+ ---------- *)

Variable ax : sort -> sort -> Prop.
Variable rl : sort -> sort -> sort -> Prop.
Local Abbreviation typ := (typ ax rl).
Local Abbreviation wf := (wf ax rl).

Lemma conv_of_red (A B : term) : red A B \/ red B A -> lconv A B.
Proof. intros [H|H]; [apply red_lconv; exact H | apply lc_sym, red_lconv; exact H]. Qed.

Lemma inv_lam G A B b T : typ G (Lam A B b) T ->
  (exists s, typ G (Pi A B) (Srt s)) /\ typ (A :: G) b B /\ lconv (Pi A B) T.
Proof.
  intro H. remember (Lam A B b) as t eqn:E. revert A B b E.
  induction H; intros A0 B0 b0 E; try discriminate.
  - injection E; intros; subst. split; [eauto | split; [assumption | apply lc_red; constructor]].
  - destruct (IHtyp1 _ _ _ E) as [H3 [H4 H5]]. split; [exact H3 | split; [exact H4|]].
    eapply lc_trans; [exact H5 | apply conv_of_red; exact H1].
Qed.

Lemma inv_app G A B a c T : typ G (App A B a c) T ->
  typ G a (Pi A B) /\ typ G c A /\ (exists s, typ G (Pi A B) (Srt s)) /\
  lconv (subst (beta c) B) T.
Proof.
  intro H. remember (App A B a c) as t eqn:E. revert A B a c E.
  induction H; intros A0 B0 a0 c0 E; try discriminate.
  - injection E; intros; subst.
    split; [assumption | split; [assumption | split; [eauto | apply lc_red; constructor]]].
  - destruct (IHtyp1 _ _ _ _ E) as [H3 [H4 [H5 H6]]].
    split; [exact H3 | split; [exact H4 | split; [exact H5|]]].
    eapply lc_trans; [exact H6 | apply conv_of_red; exact H1].
Qed.

Lemma typ_beta_sort G A B c s : typ (A :: G) B (Srt s) -> typ G c A ->
  typ G (subst (beta c) B) (Srt s).
Proof.
  intros HB Hc. pose proof (typ_wf ax rl _ _ _ Hc) as HG.
  exact (typ_subst ax rl _ _ _ HB (beta c) G (sctx_beta ax rl G c A HG Hc) HG).
Qed.

Lemma ctx_red G A A' t T s : typ (A :: G) t T -> typ G A' (Srt s) -> red A A' ->
  typ (A' :: G) t T.
Proof.
  intros Ht HA' Hr.
  pose proof (typ_wf ax rl _ _ _ Ht) as Hw. inversion Hw as [|G0 A0 sA HA]; subst.
  assert (HW' : wf (A' :: G)) by (econstructor; exact HA').
  assert (HS : sctx ax rl Var (A :: G) (A' :: G)).
  { intros [|n] B0 E; cbn in E.
    - injection E; intros <-. rewrite subst_id.
      eapply t_conv; [apply t_var; [exact HW' | reflexivity] | |].
      + exact (weaken ax rl _ _ _ A' HA HW').
      + right. apply red_ren. exact Hr.
    - rewrite subst_id. apply t_var; [exact HW' | exact E]. }
  pose proof (typ_subst ax rl _ _ _ Ht Var (A' :: G) HS HW') as H.
  rewrite !subst_id in H. exact H.
Qed.

Theorem subject_reduction G t T : typ G t T -> forall t', step t t' -> typ G t' T.
Proof.
  induction 1 as [G s1 s2 HG Hax|G n A HG Hn|G A B s1 s2 s3 Hr HA IHA HB IHB
                 |G A B b s HP IHP Hb IHb|G A B a c s Ha IHa Hc IHc HP IHP
                 |G a A B s Ha IHa HB IHB Hr];
    intros t' Hs.
  - inversion Hs.
  - inversion Hs.
  - inversion Hs; subst.
    + eapply t_pi; [exact Hr | apply IHA; assumption |].
      eapply ctx_red; [exact HB | apply IHA; eassumption | apply red_one; assumption].
    + eapply t_pi; [exact Hr | exact HA | apply IHB; assumption].
  - inversion Hs; subst.
    + rename A' into A1.
      assert (HP' : typ G (Pi A1 B) (Srt s)) by (apply IHP; constructor; assumption).
      destruct (peel_pi ax rl _ _ _ _ HP') as [s1 [s2 [s3 [_ [HA1 _]]]]].
      eapply t_conv; [eapply t_lam; [exact HP' |] | exact HP | right; apply red_one; constructor; assumption].
      eapply ctx_red; [exact Hb | exact HA1 | apply red_one; assumption].
    + rename B' into B1.
      assert (HP' : typ G (Pi A B1) (Srt s)) by (apply IHP; constructor; assumption).
      destruct (peel_pi ax rl _ _ _ _ HP') as [s1 [s2 [s3 [_ [_ HB1]]]]].
      eapply t_conv; [eapply t_lam; [exact HP' |] | exact HP | right; apply red_one; constructor; assumption].
      eapply t_conv; [exact Hb | exact HB1 | left; apply red_one; assumption].
    + apply t_lam with s; [exact HP | apply IHb; assumption].
  - destruct (peel_pi ax rl _ _ _ _ HP) as [s1 [s2 [s3 [_ [HA HB]]]]].
    inversion Hs; subst.
    + destruct (inv_lam _ _ _ _ _ Ha) as [_ [Hb _]].
      pose proof (typ_wf ax rl _ _ _ Hc) as HG.
      exact (typ_subst ax rl _ _ _ Hb (beta c) G (sctx_beta ax rl G c A HG Hc) HG).
    + rename A' into A1.
      assert (HP' : typ G (Pi A1 B) (Srt s)) by (apply IHP; constructor; assumption).
      destruct (peel_pi ax rl _ _ _ _ HP') as [t1 [t2 [t3 [_ [HA1 _]]]]].
      eapply t_app; [| | exact HP'].
      * eapply t_conv; [exact Ha | exact HP' | left; apply red_one; constructor; assumption].
      * eapply t_conv; [exact Hc | exact HA1 | left; apply red_one; assumption].
    + rename B' into B1.
      assert (HP' : typ G (Pi A B1) (Srt s)) by (apply IHP; constructor; assumption).
      eapply t_conv; [eapply t_app; [| exact Hc | exact HP'] | |].
      * eapply t_conv; [exact Ha | exact HP' | left; apply red_one; constructor; assumption].
      * exact (typ_beta_sort _ _ _ _ _ HB Hc).
      * right. apply red_subst. apply red_one. assumption.
    + eapply t_app; [apply IHa; eassumption | exact Hc | exact HP].
    + rename c' into c1.
      eapply t_conv; [eapply t_app; [exact Ha | apply IHc; eassumption | exact HP] | |].
      * exact (typ_beta_sort _ _ _ _ _ HB Hc).
      * right. apply red_beta_arg. apply red_one. assumption.
  - eapply t_conv; [apply IHa; eassumption | exact HB | exact Hr].
Qed.

Corollary subject_red G t T t' : typ G t T -> red t t' -> typ G t' T.
Proof. intros H Hr. induction Hr; [exact H | apply IHHr; eapply subject_reduction; eassumption]. Qed.

(* ---------- well-typed tight normal forms are loose normal ---------- *)

Lemma tnf_sub_pi A B : tnf (Pi A B) -> tnf A /\ tnf B.
Proof. intro H; split; intros u Hu; [apply (H (Pi u B)) | apply (H (Pi A u))]; constructor; exact Hu. Qed.
Lemma tnf_sub_lam A B b : tnf (Lam A B b) -> tnf A /\ tnf B /\ tnf b.
Proof.
  intro H; split; [|split]; intros u Hu;
    [apply (H (Lam u B b)) | apply (H (Lam A u b)) | apply (H (Lam A B u))]; constructor; exact Hu.
Qed.
Lemma tnf_sub_app A B a c : tnf (App A B a c) -> tnf A /\ tnf B /\ tnf a /\ tnf c.
Proof.
  intro H; split; [|split; [|split]]; intros u Hu;
    [apply (H (App u B a c)) | apply (H (App A u a c)) | apply (H (App A B u c))
    | apply (H (App A B a u))]; constructor; exact Hu.
Qed.
Lemma lnf_sub_lam A B b : lnf (Lam A B b) -> lnf A /\ lnf B /\ lnf b.
Proof.
  intro H; split; [|split]; intros u Hu;
    [apply (H (Lam u B b)) | apply (H (Lam A u b)) | apply (H (Lam A B u))]; constructor; exact Hu.
Qed.

Theorem typed_tnf_lnf t : forall G T, typ G t T -> tnf t -> lnf t.
Proof.
  induction t as [s|n|A IHA B IHB|A IHA B IHB b IHb|A IHA B IHB a IHa c IHc];
    intros G T Ht Hn u Hu.
  - inversion Hu.
  - inversion Hu.
  - destruct (peel_pi ax rl _ _ _ _ Ht) as [s1 [s2 [s3 [_ [HA HB]]]]].
    destruct (tnf_sub_pi _ _ Hn) as [HnA HnB].
    inversion Hu; subst; [eapply (IHA _ _ HA HnA) | eapply (IHB _ _ HB HnB)]; eassumption.
  - destruct (inv_lam _ _ _ _ _ Ht) as [[s HP] [Hb _]].
    destruct (peel_pi ax rl _ _ _ _ HP) as [s1 [s2 [s3 [_ [HA HB]]]]].
    destruct (tnf_sub_lam _ _ _ Hn) as [HnA [HnB Hnb]].
    inversion Hu; subst;
      [eapply (IHA _ _ HA HnA) | eapply (IHB _ _ HB HnB) | eapply (IHb _ _ Hb Hnb)]; eassumption.
  - destruct (inv_app _ _ _ _ _ _ Ht) as [Ha [Hc [[s HP] _]]].
    destruct (peel_pi ax rl _ _ _ _ HP) as [s1 [s2 [s3 [_ [HA HB]]]]].
    destruct (tnf_sub_app _ _ _ _ Hn) as [HnA [HnB [Hna Hnc]]].
    inversion Hu; subst.
    + (* a loose redex at the root: its labels must coincide *)
      rename A' into A1, B' into B1.
      destruct (inv_lam _ _ _ _ _ Ha) as [[s' HP'] [_ Hcv]].
      destruct (pi_inj _ _ _ _ Hcv) as [HcA HcB].
      pose proof (IHa _ _ Ha Hna) as Hla. destruct (lnf_sub_lam _ _ _ Hla) as [HlA1 [HlB1 _]].
      pose proof (IHA _ _ HA HnA) as HlA. pose proof (IHB _ _ HB HnB) as HlB.
      assert (A1 = A) by (apply lnf_conv_eq; assumption).
      assert (B1 = B) by (apply lnf_conv_eq; assumption).
      subst. exact (Hn _ (st_beta _ _ _ _)).
    + eapply (IHA _ _ HA HnA); eassumption.
    + eapply (IHB _ _ HB HnB); eassumption.
    + eapply (IHa _ _ Ha Hna); eassumption.
    + eapply (IHc _ _ Hc Hnc); eassumption.
Qed.

(* ---------- from tight SN to loose SN on typed terms ---------- *)

Lemma SN_nf (t : term) : SN t -> exists n, red t n /\ tnf n.
Proof.
  induction 1 as [t _ IH].
  destruct (classic (exists u, step t u)) as [[u Hu] | Hno].
  - destruct (IH u Hu) as [n [Hr Hn]]. exists n. split; [econstructor; eassumption | exact Hn].
  - exists t. split; [constructor | intros u Hu; apply Hno; eauto].
Qed.

Hypothesis HSN : forall G a T, typ G a T -> SN a.

Lemma common_nf G1 G2 X Y T1 T2 : typ G1 X T1 -> typ G2 Y T2 -> lconv X Y ->
  exists Z, red X Z /\ red Y Z.
Proof.
  intros HX HY Hc.
  destruct (SN_nf _ (HSN _ _ _ HX)) as [nX [HrX HnX]].
  destruct (SN_nf _ (HSN _ _ _ HY)) as [nY [HrY HnY]].
  pose proof (typed_tnf_lnf _ _ _ (subject_red _ _ _ _ HX HrX) HnX) as HlX.
  pose proof (typed_tnf_lnf _ _ _ (subject_red _ _ _ _ HY HrY) HnY) as HlY.
  assert (E : nX = nY).
  { apply lnf_conv_eq; [exact HlX | exact HlY |].
    eapply lc_trans; [apply lc_sym, red_lconv; exact HrX|].
    eapply lc_trans; [exact Hc | apply red_lconv; exact HrY]. }
  subst. exists nY. split; assumption.
Qed.

Theorem simulation u u' : lstep u u' -> forall G T, typ G u T -> exists v, red u v /\ step v u'.
Proof.
  induction 1 as [A B A1 B1 b c|A A' B H IH|A B B' H IH|A A' B b H IH|A B B' b H IH
                 |A B b b' H IH|A A' B a c H IH|A B B' a c H IH|A B a a' c H IH|A B a c c' H IH];
    intros G T Ht.
  - destruct (inv_app _ _ _ _ _ _ Ht) as [Ha [Hc [[s HP] _]]].
    destruct (inv_lam _ _ _ _ _ Ha) as [[s' HP'] [_ Hcv]].
    destruct (pi_inj _ _ _ _ Hcv) as [HcA HcB].
    destruct (peel_pi ax rl _ _ _ _ HP) as [s1 [s2 [s3 [_ [HA HB]]]]].
    destruct (peel_pi ax rl _ _ _ _ HP') as [t1 [t2 [t3 [_ [HA1 HB1]]]]].
    destruct (common_nf _ _ _ _ _ _ HA HA1 (lc_sym _ _ HcA)) as [nA [H1 H2]].
    destruct (common_nf _ _ _ _ _ _ HB HB1 (lc_sym _ _ HcB)) as [nB [H3 H4]].
    exists (App nA nB (Lam nA nB b) c). split; [| constructor].
    apply red_app; [exact H1 | exact H3 | apply red_lam; [exact H2 | exact H4 | constructor] | constructor].
  - destruct (peel_pi ax rl _ _ _ _ Ht) as [s1 [s2 [s3 [_ [HA _]]]]].
    destruct (IH _ _ HA) as [v [Hr Hs]]. exists (Pi v B).
    split; [apply red_pi1; exact Hr | constructor; exact Hs].
  - destruct (peel_pi ax rl _ _ _ _ Ht) as [s1 [s2 [s3 [_ [_ HB]]]]].
    destruct (IH _ _ HB) as [v [Hr Hs]]. exists (Pi A v).
    split; [apply red_pi2; exact Hr | constructor; exact Hs].
  - destruct (inv_lam _ _ _ _ _ Ht) as [[s HP] _].
    destruct (peel_pi ax rl _ _ _ _ HP) as [s1 [s2 [s3 [_ [HA _]]]]].
    destruct (IH _ _ HA) as [v [Hr Hs]]. exists (Lam v B b).
    split; [apply red_lam1; exact Hr | constructor; exact Hs].
  - destruct (inv_lam _ _ _ _ _ Ht) as [[s HP] _].
    destruct (peel_pi ax rl _ _ _ _ HP) as [s1 [s2 [s3 [_ [_ HB]]]]].
    destruct (IH _ _ HB) as [v [Hr Hs]]. exists (Lam A v b).
    split; [apply red_lam2; exact Hr | constructor; exact Hs].
  - destruct (inv_lam _ _ _ _ _ Ht) as [_ [Hb _]].
    destruct (IH _ _ Hb) as [v [Hr Hs]]. exists (Lam A B v).
    split; [apply red_lam3; exact Hr | constructor; exact Hs].
  - destruct (inv_app _ _ _ _ _ _ Ht) as [_ [_ [[s HP] _]]].
    destruct (peel_pi ax rl _ _ _ _ HP) as [s1 [s2 [s3 [_ [HA _]]]]].
    destruct (IH _ _ HA) as [v [Hr Hs]]. exists (App v B a c).
    split; [apply red_app1; exact Hr | constructor; exact Hs].
  - destruct (inv_app _ _ _ _ _ _ Ht) as [_ [_ [[s HP] _]]].
    destruct (peel_pi ax rl _ _ _ _ HP) as [s1 [s2 [s3 [_ [_ HB]]]]].
    destruct (IH _ _ HB) as [v [Hr Hs]]. exists (App A v a c).
    split; [apply red_app2; exact Hr | constructor; exact Hs].
  - destruct (inv_app _ _ _ _ _ _ Ht) as [Ha _].
    destruct (IH _ _ Ha) as [v [Hr Hs]]. exists (App A B v c).
    split; [apply red_app3; exact Hr | constructor; exact Hs].
  - destruct (inv_app _ _ _ _ _ _ Ht) as [_ [Hc _]].
    destruct (IH _ _ Hc) as [v [Hr Hs]]. exists (App A B a v).
    split; [apply red_app4; exact Hr | constructor; exact Hs].
Qed.

Inductive LSN (t : term) : Prop :=
| LSNi : (forall u, lstep t u -> LSN u) -> LSN t.

Lemma SN_plus_ind (P : term -> Prop) :
  (forall t, (forall v u, red t v -> step v u -> P u) -> P t) ->
  forall t, SN t -> forall w, red t w -> P w.
Proof.
  intros H t Hsn. induction Hsn as [t _ IH]. intros w Hw.
  destruct Hw as [t | t t1 w Hs Hr].
  - apply H. intros v u Hv Hu. destruct Hv as [t | t t2 v Hs2 Hr2].
    + exact (IH u Hu u (red_refl u)).
    + apply (IH t2 Hs2 u). eapply red_trans; [exact Hr2 | apply red_one; exact Hu].
  - exact (IH t1 Hs w Hr).
Qed.

Theorem typed_LSN G a T : typ G a T -> LSN a.
Proof.
  intro Ht.
  apply (SN_plus_ind (fun a => forall G T, typ G a T -> LSN a)) with (t := a) (G := G) (T := T);
    [| exact (HSN _ _ _ Ht) | constructor | exact Ht].
  intros t IH G0 T0 Ht0. constructor. intros u Hl.
  destruct (simulation _ _ Hl _ _ Ht0) as [v [Hr Hs]].
  apply (IH v u Hr Hs G0 T0).
  eapply subject_reduction; [eapply subject_red; eassumption | exact Hs].
Qed.

End Loose.
