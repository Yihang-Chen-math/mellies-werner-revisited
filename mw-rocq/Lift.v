(* Section 7 of Mellies--Werner, second half: ordinary (unlabeled) PTS.
   - unlabeled terms, erasure |.| (here: er), Barendregt-style typing with beta-conversion;
   - confluence of unlabeled beta, transferred from loose confluence (Loose.v);
   - Lemma 15 (= Casinghino's Lemma 7.11) in the paper's general form, under the paper's explicit
     Assumption (p.27) of uniqueness of types, and a counterexample showing that this general form
     is false without the assumption;
   - Lemma 15 restricted to TYPES, valid in every PTS (no uniqueness of types);
   - Theorem 4 (every unlabeled derivation lifts to a labeled one) and Corollary 2 (unlabeled SN),
     for EVERY PTS whose labeled version is tightly SN: they only need Lemma 15 on types;
   - functional PTS satisfy the assumption (kept for comparison with the paper). *)
From Stdlib Require Import Arith Lia List FunctionalExtensionality Classical.
From MW Require Import Syntax Meta Loose.
Import ListNotations.

Section Unlabeled.
Context {sort : Type}.
Local Abbreviation term := (term sort).

Inductive uterm : Type :=
| USrt (s : sort)
| UVar (n : nat)
| UPi (A B : uterm)          (* B binds one variable *)
| ULam (A b : uterm)         (* b binds one variable *)
| UApp (a c : uterm).

Fixpoint uren (xi : nat -> nat) (t : uterm) : uterm :=
  match t with
  | USrt s => USrt s
  | UVar n => UVar (xi n)
  | UPi A B => UPi (uren xi A) (uren (upren xi) B)
  | ULam A b => ULam (uren xi A) (uren (upren xi) b)
  | UApp a c => UApp (uren xi a) (uren xi c)
  end.

Definition uup (sg : nat -> uterm) : nat -> uterm := scons (UVar 0) (fun n => uren S (sg n)).

Fixpoint usubst (sg : nat -> uterm) (t : uterm) : uterm :=
  match t with
  | USrt s => USrt s
  | UVar n => sg n
  | UPi A B => UPi (usubst sg A) (usubst (uup sg) B)
  | ULam A b => ULam (usubst sg A) (usubst (uup sg) b)
  | UApp a c => UApp (usubst sg a) (usubst sg c)
  end.

Definition ubeta (c : uterm) : nat -> uterm := scons c UVar.
Definition ulift (k : nat) : uterm -> uterm := uren (fun n => k + n).

Inductive ustep : uterm -> uterm -> Prop :=
| us_beta A b c : ustep (UApp (ULam A b) c) (usubst (ubeta c) b)
| us_pi1 A A' B : ustep A A' -> ustep (UPi A B) (UPi A' B)
| us_pi2 A B B' : ustep B B' -> ustep (UPi A B) (UPi A B')
| us_lam1 A A' b : ustep A A' -> ustep (ULam A b) (ULam A' b)
| us_lam2 A b b' : ustep b b' -> ustep (ULam A b) (ULam A b')
| us_app1 a a' c : ustep a a' -> ustep (UApp a c) (UApp a' c)
| us_app2 a c c' : ustep c c' -> ustep (UApp a c) (UApp a c').

Inductive ured : uterm -> uterm -> Prop :=
| ured_refl t : ured t t
| ured_step t u v : ustep t u -> ured u v -> ured t v.

Inductive uconv : uterm -> uterm -> Prop :=
| uc_red t u : ured t u -> uconv t u
| uc_sym t u : uconv t u -> uconv u t
| uc_trans t u v : uconv t u -> uconv u v -> uconv t v.

Inductive USN (t : uterm) : Prop :=
| USNi : (forall u, ustep t u -> USN u) -> USN t.

Definition unf (t : uterm) := forall u, ~ ustep t u.

Lemma ured_trans t u v : ured t u -> ured u v -> ured t v.
Proof. induction 1; [auto | intros; econstructor; eauto]. Qed.

Ltac ucong := let H := fresh in intro H; induction H;
  [constructor | econstructor; [constructor; eassumption | assumption]].
Lemma ured_pi1 A A' B : ured A A' -> ured (UPi A B) (UPi A' B). Proof. ucong. Qed.
Lemma ured_pi2 A B B' : ured B B' -> ured (UPi A B) (UPi A B'). Proof. ucong. Qed.
Lemma ured_lam1 A A' b : ured A A' -> ured (ULam A b) (ULam A' b). Proof. ucong. Qed.
Lemma ured_lam2 A b b' : ured b b' -> ured (ULam A b) (ULam A b'). Proof. ucong. Qed.
Lemma ured_app1 a a' c : ured a a' -> ured (UApp a c) (UApp a' c). Proof. ucong. Qed.
Lemma ured_app2 a c c' : ured c c' -> ured (UApp a c) (UApp a c'). Proof. ucong. Qed.

(* ---------- erasure and a right inverse ---------- *)

Fixpoint er (t : term) : uterm :=
  match t with
  | Srt s => USrt s
  | Var n => UVar n
  | Pi A B => UPi (er A) (er B)
  | Lam A _ b => ULam (er A) (er b)
  | App _ _ a c => UApp (er a) (er c)
  end.

(* the labels chosen here are irrelevant: only er (emb t) = t is used *)
Fixpoint emb (t : uterm) : term :=
  match t with
  | USrt s => Srt s
  | UVar n => Var n
  | UPi A B => Pi (emb A) (emb B)
  | ULam A b => Lam (emb A) (Var 0) (emb b)
  | UApp a c => App (Var 0) (Var 0) (emb a) (emb c)
  end.

Lemma er_emb t : er (emb t) = t.
Proof. induction t; cbn; congruence. Qed.

Lemma er_ren (t : term) : forall xi, er (ren xi t) = uren xi (er t).
Proof. induction t; intros; cbn [er ren uren]; rewrite ?IHt1, ?IHt2, ?IHt3, ?IHt4; reflexivity. Qed.

Lemma er_up (sg : nat -> term) : (fun n => er (Syntax.up sg n)) = uup (fun n => er (sg n)).
Proof. apply functional_extensionality; intros [|n]; cbn; [reflexivity | apply er_ren]. Qed.

Lemma er_subst (t : term) : forall sg, er (subst sg t) = usubst (fun n => er (sg n)) (er t).
Proof.
  induction t; intros; cbn [er subst usubst]; rewrite ?IHt1, ?IHt2, ?IHt3, ?IHt4, ?er_up; reflexivity.
Qed.

Lemma er_beta (c B : term) : er (subst (beta c) B) = usubst (ubeta (er c)) (er B).
Proof. rewrite er_subst. f_equal. apply functional_extensionality; intros [|n]; reflexivity. Qed.

Lemma er_lift k (A : term) : er (lift k A) = ulift k (er A).
Proof. apply er_ren. Qed.

Lemma usubst_er (sg : nat -> uterm) (X : term) :
  usubst sg (er X) = er (subst (fun n => emb (sg n)) X).
Proof.
  rewrite er_subst. f_equal. apply functional_extensionality; intro n. symmetry. apply er_emb.
Qed.

Lemma er_srt_inv (X : term) s : er X = USrt s -> X = Srt s.
Proof. destruct X; cbn; intro E; try discriminate; congruence. Qed.

Lemma er_pi_inv (X : term) A B : er X = UPi A B -> exists A1 B1, X = Pi A1 B1 /\ er A1 = A /\ er B1 = B.
Proof. destruct X; cbn; intro E; try discriminate. injection E; intros; subst; eauto. Qed.

(* ---------- loose steps erase to unlabeled steps, and conversely ---------- *)

Lemma er_lstep (X Y : term) : lstep X Y -> ured (er X) (er Y).
Proof.
  induction 1; cbn [er].
  - rewrite er_beta. econstructor; [apply us_beta | constructor].
  - apply ured_pi1; assumption.
  - apply ured_pi2; assumption.
  - apply ured_lam1; assumption.
  - constructor.
  - apply ured_lam2; assumption.
  - constructor.
  - constructor.
  - apply ured_app1; assumption.
  - apply ured_app2; assumption.
Qed.

Lemma er_lred (X Y : term) : lred X Y -> ured (er X) (er Y).
Proof. induction 1; [constructor | eapply ured_trans; [apply er_lstep|]; eassumption]. Qed.

Lemma er_reflect (t u : uterm) : ustep t u -> forall X : term, er X = t ->
  exists Y, lstep X Y /\ er Y = u.
Proof.
  induction 1 as [A b c|A A' B H IH|A B B' H IH|A A' b H IH|A b b' H IH|a a' c H IH|a c c' H IH];
    intros X E; destruct X as [s|n|P Q|P Q z|P Q z w]; cbn [er] in E; try discriminate;
    injection E; intros; subst.
  - destruct z as [s1|n1|P1 Q1|P1 Q1 z1|P1 Q1 z1 w1]; cbn [er] in *; try discriminate.
    match goal with Hz : ULam _ _ = ULam _ _ |- _ => injection Hz; intros; subst end.
    exists (subst (beta w) z1). split; [apply ls_beta | apply er_beta].
  - destruct (IH P eq_refl) as [Y [HY EY]]. exists (Pi Y Q).
    split; [constructor; exact HY | cbn [er]; congruence].
  - destruct (IH Q eq_refl) as [Y [HY EY]]. exists (Pi P Y).
    split; [constructor; exact HY | cbn [er]; congruence].
  - destruct (IH P eq_refl) as [Y [HY EY]]. exists (Lam Y Q z).
    split; [constructor; exact HY | cbn [er]; congruence].
  - destruct (IH z eq_refl) as [Y [HY EY]]. exists (Lam P Q Y).
    split; [constructor; exact HY | cbn [er]; congruence].
  - destruct (IH z eq_refl) as [Y [HY EY]]. exists (App P Q Y w).
    split; [constructor; exact HY | cbn [er]; congruence].
  - destruct (IH w eq_refl) as [Y [HY EY]]. exists (App P Q z Y).
    split; [constructor; exact HY | cbn [er]; congruence].
Qed.

Lemma lift_ured (t u : uterm) : ured t u -> forall X : term, er X = t ->
  exists Y, lred X Y /\ er Y = u.
Proof.
  induction 1 as [t|t t1 u Hs Hr IH]; intros X E.
  - exists X. split; [constructor | exact E].
  - destruct (er_reflect _ _ Hs X E) as [Y1 [H1 E1]].
    destruct (IH Y1 E1) as [Y [H2 E2]].
    exists Y. split; [econstructor; eassumption | exact E2].
Qed.

Lemma ured_confluent t u v : ured t u -> ured t v -> exists w, ured u w /\ ured v w.
Proof.
  intros H1 H2.
  destruct (lift_ured _ _ H1 (emb t) (er_emb t)) as [Y1 [K1 E1]].
  destruct (lift_ured _ _ H2 (emb t) (er_emb t)) as [Y2 [K2 E2]].
  destruct (lred_confluent _ _ _ K1 K2) as [W [K3 K4]].
  exists (er W). subst. split; apply er_lred; assumption.
Qed.

Lemma uconv_cr t u : uconv t u -> exists w, ured t w /\ ured u w.
Proof.
  induction 1 as [t u H|t u _ [w [H1 H2]]|t u v _ [w1 [H1 H2]] _ [w2 [H3 H4]]].
  - exists u. split; [assumption | constructor].
  - exists w. split; assumption.
  - destruct (ured_confluent _ _ _ H2 H3) as [w [H5 H6]].
    exists w. split; eapply ured_trans; eassumption.
Qed.

Lemma ured_unf t u : unf t -> ured t u -> u = t.
Proof. intros H Hr. destruct Hr as [|t v u Hs _]; [reflexivity | exfalso; exact (H _ Hs)]. Qed.

Lemma unf_conv_eq t u : unf t -> unf u -> uconv t u -> t = u.
Proof.
  intros Ht Hu Hc. destruct (uconv_cr _ _ Hc) as [w [H1 H2]].
  rewrite <- (ured_unf _ _ Ht H1). exact (ured_unf _ _ Hu H2).
Qed.

Lemma lnf_er (X : term) : lnf X -> unf (er X).
Proof. intros H u Hu. destruct (er_reflect _ _ Hu X eq_refl) as [Y [HY _]]. exact (H _ HY). Qed.

Lemma ured_srt_inv s w : ured (USrt s) w -> w = USrt s.
Proof. intro H. inversion H as [|t v u Hs]; subst; [reflexivity | inversion Hs]. Qed.

Lemma usrt_inj s s' : uconv (USrt s) (USrt s') -> s = s'.
Proof.
  intro H. destruct (uconv_cr _ _ H) as [w [H1 H2]].
  rewrite (ured_srt_inv _ _ H1) in H2. apply ured_srt_inv in H2. congruence.
Qed.

Lemma ured_pi_inv A B w : ured (UPi A B) w -> exists A1 B1, w = UPi A1 B1 /\ ured A A1 /\ ured B B1.
Proof.
  intro H. remember (UPi A B) as t eqn:E. revert A B E.
  induction H as [t|t u v Hs Hr IH]; intros A B E; subst.
  - exists A, B. split; [reflexivity | split; constructor].
  - inversion Hs; subst.
    + destruct (IH _ _ eq_refl) as [A1 [B1 [E [K1 K2]]]].
      exists A1, B1. split; [exact E | split; [econstructor; eassumption | exact K2]].
    + destruct (IH _ _ eq_refl) as [A1 [B1 [E [K1 K2]]]].
      exists A1, B1. split; [exact E | split; [exact K1 | econstructor; eassumption]].
Qed.

Lemma upi_inj A B A' B' : uconv (UPi A B) (UPi A' B') -> uconv A A' /\ uconv B B'.
Proof.
  intro H. destruct (uconv_cr _ _ H) as [w [H1 H2]].
  destruct (ured_pi_inv _ _ _ H1) as [A1 [B1 [E [HA HB]]]].
  destruct (ured_pi_inv _ _ _ H2) as [A2 [B2 [E' [HA' HB']]]].
  subst w. injection E'; intros; subst.
  split; (eapply uc_trans; [apply uc_red; eassumption | apply uc_sym, uc_red; eassumption]).
Qed.

Lemma lstep_subst (t u : term) : lstep t u -> forall sg, lstep (subst sg t) (subst sg u).
Proof.
  induction 1; intros; cbn [subst]; try (constructor; auto; fail).
  rewrite beta_comm. constructor.
Qed.

Lemma ustep_subst t u sg : ustep t u -> ured (usubst sg t) (usubst sg u).
Proof.
  intro H. destruct (er_reflect _ _ H (emb t) (er_emb t)) as [Y [HY E]].
  pose proof (er_lstep _ _ (lstep_subst _ _ HY (fun n => emb (sg n)))) as K.
  rewrite <- (usubst_er sg (emb t)), <- (usubst_er sg Y), er_emb, E in K. exact K.
Qed.

Lemma ured_subst t u sg : ured t u -> ured (usubst sg t) (usubst sg u).
Proof.
  induction 1; [constructor | eapply ured_trans; [eapply ustep_subst; eassumption | assumption]].
Qed.

Lemma uconv_subst t u sg : uconv t u -> uconv (usubst sg t) (usubst sg u).
Proof.
  induction 1; [apply uc_red, ured_subst; assumption | apply uc_sym; assumption
               | eapply uc_trans; eassumption].
Qed.

Lemma uconv_pi2 A B B' : uconv B B' -> uconv (UPi A B) (UPi A B').
Proof.
  induction 1; [apply uc_red, ured_pi2; assumption | apply uc_sym; assumption
               | eapply uc_trans; eassumption].
Qed.

Lemma er_LSN (X : term) : LSN X -> USN (er X).
Proof.
  induction 1 as [X _ IH]. constructor. intros u Hu.
  destruct (er_reflect _ _ Hu X eq_refl) as [Y [HY E]]. subst. apply IH. exact HY.
Qed.

(* ---------- the ordinary PTS ---------- *)

Variable ax : sort -> sort -> Prop.
Variable rl : sort -> sort -> sort -> Prop.
Local Abbreviation typ := (typ ax rl).
Local Abbreviation wf := (wf ax rl).

Inductive utyp : list uterm -> uterm -> uterm -> Prop :=
| u_sort G s1 s2 : uwf G -> ax s1 s2 -> utyp G (USrt s1) (USrt s2)
| u_var G n A : uwf G -> nth_error G n = Some A -> utyp G (UVar n) (ulift (S n) A)
| u_pi G A B s1 s2 s3 : rl s1 s2 s3 -> utyp G A (USrt s1) -> utyp (A :: G) B (USrt s2) ->
    utyp G (UPi A B) (USrt s3)
| u_lam G A B b s : utyp G (UPi A B) (USrt s) -> utyp (A :: G) b B -> utyp G (ULam A b) (UPi A B)
| u_app G A B a c : utyp G a (UPi A B) -> utyp G c A -> utyp G (UApp a c) (usubst (ubeta c) B)
| u_conv G a A B s : utyp G a A -> utyp G B (USrt s) -> uconv A B -> utyp G a B
with uwf : list uterm -> Prop :=
| uwf_nil : uwf []
| uwf_cons G A s : utyp G A (USrt s) -> uwf (A :: G).

Lemma utyp_uwf G t T : utyp G t T -> uwf G.
Proof. induction 1; auto. Qed.

(* erasure is sound: |-+ derivations erase to ordinary ones *)
Theorem er_sound G t T : typ G t T -> utyp (map er G) (er t) (er T).
Proof.
  intro H.
  apply (typ_mut ax rl (fun G t T => utyp (map er G) (er t) (er T)) (fun G => uwf (map er G)));
    [ intros G0 s1 s2 _ HG Hax; constructor; assumption
    | intros G0 n A _ HG Hn; rewrite er_lift; apply u_var;
        [assumption | rewrite nth_error_map, Hn; reflexivity]
    | intros G0 A B s1 s2 s3 Hr _ HA _ HB; eapply u_pi; eassumption
    | intros G0 A B b s _ HP _ Hb; eapply u_lam; eassumption
    | intros G0 A B a c s _ Ha _ Hc _ HP; cbn [er]; rewrite er_beta; eapply u_app; eassumption
    | intros G0 a A B s _ Ha _ HB Hr; eapply u_conv; [exact Ha | exact HB |]
    | constructor
    | intros G0 A s _ HA; econstructor; exact HA
    | exact H ].
  destruct Hr as [Hr|Hr]; [apply uc_red | apply uc_sym, uc_red]; apply er_lred, red_lred; exact Hr.
Qed.

(* ---------- generation lemmas for the ordinary PTS ---------- *)

Lemma gen_sort G s T : utyp G (USrt s) T -> exists s', ax s s' /\ uconv (USrt s') T.
Proof.
  intro H. remember (USrt s) as t eqn:E. revert s E.
  induction H; intros s0 E; try discriminate.
  - injection E; intros; subst. exists s2. split; [assumption | apply uc_red; constructor].
  - destruct (IHutyp1 _ E) as [s' [K1 K2]]. exists s'. split; [exact K1 | eapply uc_trans; eassumption].
Qed.

Lemma gen_var G n T : utyp G (UVar n) T -> exists A, nth_error G n = Some A /\ uconv (ulift (S n) A) T.
Proof.
  intro H. remember (UVar n) as t eqn:E. revert n E.
  induction H; intros n0 E; try discriminate.
  - injection E; intros; subst. exists A. split; [assumption | apply uc_red; constructor].
  - destruct (IHutyp1 _ E) as [A0 [K1 K2]]. exists A0. split; [exact K1 | eapply uc_trans; eassumption].
Qed.

Lemma gen_pi G A B T : utyp G (UPi A B) T -> exists s1 s2 s3, rl s1 s2 s3 /\
  utyp G A (USrt s1) /\ utyp (A :: G) B (USrt s2) /\ uconv (USrt s3) T.
Proof.
  intro H. remember (UPi A B) as t eqn:E. revert A B E.
  induction H; intros A0 B0 E; try discriminate.
  - injection E; intros; subst. exists s1, s2, s3.
    split; [assumption | split; [assumption | split; [assumption | apply uc_red; constructor]]].
  - destruct (IHutyp1 _ _ E) as [s1 [s2 [s3 [K1 [K2 [K3 K4]]]]]]. exists s1, s2, s3.
    split; [exact K1 | split; [exact K2 | split; [exact K3 | eapply uc_trans; eassumption]]].
Qed.

Lemma gen_lam G A b T : utyp G (ULam A b) T -> exists B, utyp (A :: G) b B /\ uconv (UPi A B) T.
Proof.
  intro H. remember (ULam A b) as t eqn:E. revert A b E.
  induction H; intros A0 b0 E; try discriminate.
  - injection E; intros; subst. exists B. split; [assumption | apply uc_red; constructor].
  - destruct (IHutyp1 _ _ E) as [B0 [K1 K2]]. exists B0. split; [exact K1 | eapply uc_trans; eassumption].
Qed.

Lemma gen_app G a c T : utyp G (UApp a c) T -> exists A B,
  utyp G a (UPi A B) /\ utyp G c A /\ uconv (usubst (ubeta c) B) T.
Proof.
  intro H. remember (UApp a c) as t eqn:E. revert a c E.
  induction H; intros a0 c0 E; try discriminate.
  - injection E; intros; subst. exists A, B.
    split; [assumption | split; [assumption | apply uc_red; constructor]].
  - destruct (IHutyp1 _ _ E) as [A0 [B0 [K1 [K2 K3]]]]. exists A0, B0.
    split; [exact K1 | split; [exact K2 | eapply uc_trans; eassumption]].
Qed.

(* ---------- functional PTS have uniqueness of types ---------- *)

Section Functional.
Hypothesis ax_fun : forall s s1 s2, ax s s1 -> ax s s2 -> s1 = s2.
Hypothesis rl_fun : forall s1 s2 s3 s3', rl s1 s2 s3 -> rl s1 s2 s3' -> s3 = s3'.

Theorem functional_uniq G t T1 T2 : utyp G t T1 -> utyp G t T2 -> uconv T1 T2.
Proof.
  revert G T1 T2. induction t as [s|n|A IHA B IHB|A IHA b IHb|a IHa c IHc]; intros G T1 T2 H1 H2.
  - destruct (gen_sort _ _ _ H1) as [s1 [K1 C1]]. destruct (gen_sort _ _ _ H2) as [s2 [K2 C2]].
    rewrite (ax_fun _ _ _ K1 K2) in C1. eapply uc_trans; [apply uc_sym; exact C1 | exact C2].
  - destruct (gen_var _ _ _ H1) as [A1 [K1 C1]]. destruct (gen_var _ _ _ H2) as [A2 [K2 C2]].
    rewrite K1 in K2. injection K2; intros <-. eapply uc_trans; [apply uc_sym; exact C1 | exact C2].
  - destruct (gen_pi _ _ _ _ H1) as [s1 [s2 [s3 [R [HA [HB C1]]]]]].
    destruct (gen_pi _ _ _ _ H2) as [t1 [t2 [t3 [R' [HA' [HB' C2]]]]]].
    pose proof (usrt_inj _ _ (IHA _ _ _ HA HA')) as <-.
    pose proof (usrt_inj _ _ (IHB _ _ _ HB HB')) as <-.
    rewrite (rl_fun _ _ _ _ R R') in C1. eapply uc_trans; [apply uc_sym; exact C1 | exact C2].
  - destruct (gen_lam _ _ _ _ H1) as [B1 [K1 C1]]. destruct (gen_lam _ _ _ _ H2) as [B2 [K2 C2]].
    eapply uc_trans; [apply uc_sym; exact C1|].
    eapply uc_trans; [apply uconv_pi2, (IHb _ _ _ K1 K2) | exact C2].
  - destruct (gen_app _ _ _ _ H1) as [A1 [B1 [K1 [_ C1]]]].
    destruct (gen_app _ _ _ _ H2) as [A2 [B2 [K2 [_ C2]]]].
    destruct (upi_inj _ _ _ _ (IHa _ _ _ K1 K2)) as [_ CB].
    eapply uc_trans; [apply uc_sym; exact C1|].
    eapply uc_trans; [apply uconv_subst, CB | exact C2].
Qed.
End Functional.

(* ---------- Lemma 15, Theorem 4, Corollary 2 ---------- *)

Section Lifting.
(* tight SN of the labeled system (supplied by the generic theorem for any model) *)
Hypothesis HSN : forall G a T, typ G a T -> SN a.
(* the paper's Assumption (p.27): uniqueness of types for the ordinary PTS.  Only used for the
   paper's general form of Lemma 15 ([er_inj_nf], [lemma15]); Theorem 4 and Corollary 2 below do
   NOT depend on it (they use [lemma15_ty]). *)
Hypothesis uniq : forall G t T1 T2, utyp G t T1 -> utyp G t T2 -> uconv T1 T2.

Definition wt (D : list term) (X : term) := (exists s, X = Srt s) \/ (exists T, typ D X T).

Lemma tnf_pi (A B : term) : tnf A -> tnf B -> tnf (Pi A B).
Proof. intros HA HB u Hu. inversion Hu; subst; [eapply HA | eapply HB]; eassumption. Qed.

Lemma typed_unf D X T : typ D X T -> tnf X -> unf (er X).
Proof. intros H Hn. apply lnf_er. exact (typed_tnf_lnf ax rl _ _ _ H Hn). Qed.

(* typed tight-normal terms in one context are determined by their erasure *)
Lemma er_inj_nf (X : term) : forall D Y, wt D X -> wt D Y -> tnf X -> tnf Y -> er X = er Y -> X = Y.
Proof.
  induction X as [s|n|A IHA B IHB|A IHA B IHB b IHb|A IHA B IHB a IHa c IHc];
    intros D Y HX HY HnX HnY E;
    destruct Y as [s'|n'|A' B'|A' B' b'|A' B' a' c']; cbn [er] in E; try discriminate;
    injection E; intros; subst; try reflexivity;
    (destruct HX as [[s0 E0]|[T HX]]; [discriminate|]);
    (destruct HY as [[s0 E0]|[T' HY]]; [discriminate|]).
  - destruct (peel_pi ax rl _ _ _ _ HX) as [s1 [s2 [s3 [_ [HA HB]]]]].
    destruct (peel_pi ax rl _ _ _ _ HY) as [t1 [t2 [t3 [_ [HA' HB']]]]].
    destruct (tnf_sub_pi _ _ HnX) as [HnA HnB]. destruct (tnf_sub_pi _ _ HnY) as [HnA' HnB'].
    assert (A = A') by (apply (IHA D A'); [right; eexists; exact HA | right; eexists; exact HA'
                                          | exact HnA | exact HnA' | assumption]).
    subst A'.
    assert (B = B') by (apply (IHB (A :: D) B'); [right; eexists; exact HB | right; eexists; exact HB'
                                                 | exact HnB | exact HnB' | assumption]).
    subst. reflexivity.
  - destruct (inv_lam ax rl _ _ _ _ _ HX) as [[s HP] [Hb _]].
    destruct (inv_lam ax rl _ _ _ _ _ HY) as [[s' HP'] [Hb' _]].
    destruct (peel_pi ax rl _ _ _ _ HP) as [s1 [s2 [s3 [_ [HA HB]]]]].
    destruct (peel_pi ax rl _ _ _ _ HP') as [t1 [t2 [t3 [_ [HA' HB']]]]].
    destruct (tnf_sub_lam _ _ _ HnX) as [HnA [HnB Hnb]].
    destruct (tnf_sub_lam _ _ _ HnY) as [HnA' [HnB' Hnb']].
    assert (A = A') by (apply (IHA D A'); [right; eexists; exact HA | right; eexists; exact HA'
                                          | exact HnA | exact HnA' | assumption]).
    subst A'.
    assert (b = b') by (apply (IHb (A :: D) b'); [right; eexists; exact Hb | right; eexists; exact Hb'
                                                 | exact Hnb | exact Hnb' | assumption]).
    subst b'.
    assert (EB : er B = er B').
    { apply unf_conv_eq; [exact (typed_unf _ _ _ HB HnB) | exact (typed_unf _ _ _ HB' HnB') |].
      exact (uniq _ _ _ _ (er_sound _ _ _ Hb) (er_sound _ _ _ Hb')). }
    assert (B = B') by (apply (IHB (A :: D) B'); [right; eexists; exact HB | right; eexists; exact HB'
                                                 | exact HnB | exact HnB' | exact EB]).
    subst. reflexivity.
  - destruct (inv_app ax rl _ _ _ _ _ _ HX) as [Ha [Hc [[s HP] _]]].
    destruct (inv_app ax rl _ _ _ _ _ _ HY) as [Ha' [Hc' [[s' HP'] _]]].
    destruct (peel_pi ax rl _ _ _ _ HP) as [s1 [s2 [s3 [_ [HA HB]]]]].
    destruct (peel_pi ax rl _ _ _ _ HP') as [t1 [t2 [t3 [_ [HA' HB']]]]].
    destruct (tnf_sub_app _ _ _ _ HnX) as [HnA [HnB [Hna Hnc]]].
    destruct (tnf_sub_app _ _ _ _ HnY) as [HnA' [HnB' [Hna' Hnc']]].
    assert (a = a') by (apply (IHa D a'); [right; eexists; exact Ha | right; eexists; exact Ha'
                                          | exact Hna | exact Hna' | assumption]).
    assert (c = c') by (apply (IHc D c'); [right; eexists; exact Hc | right; eexists; exact Hc'
                                          | exact Hnc | exact Hnc' | assumption]).
    subst a' c'.
    assert (EP : UPi (er A) (er B) = UPi (er A') (er B')).
    { apply unf_conv_eq; [exact (typed_unf _ _ _ HP (tnf_pi _ _ HnA HnB))
                         | exact (typed_unf _ _ _ HP' (tnf_pi _ _ HnA' HnB')) |].
      exact (uniq _ _ _ _ (er_sound _ _ _ Ha) (er_sound _ _ _ Ha')). }
    injection EP; intros EB EA.
    assert (A = A') by (apply (IHA D A'); [right; eexists; exact HA | right; eexists; exact HA'
                                          | exact HnA | exact HnA' | exact EA]).
    subst A'.
    assert (B = B') by (apply (IHB (A :: D) B'); [right; eexists; exact HB | right; eexists; exact HB'
                                                 | exact HnB | exact HnB' | exact EB]).
    subst. reflexivity.
Qed.

Lemma wt_nf D X : wt D X -> exists nX, red X nX /\ tnf nX /\ lnf nX /\ wt D nX.
Proof.
  intros [[s E]|[T H]].
  - subst. exists (Srt s).
    split; [constructor | split; [intros u Hu; inversion Hu
                                 | split; [intros u Hu; inversion Hu | left; eauto]]].
  - destruct (SN_nf _ (HSN _ _ _ H)) as [n [Hr Hn]].
    pose proof (subject_red ax rl _ _ _ _ H Hr) as Hn'.
    exists n. split; [exact Hr | split; [exact Hn | split; [exact (typed_tnf_lnf ax rl _ _ _ Hn' Hn)
                                                          | right; eauto]]].
Qed.

(* Lemma 15 (Casinghino's Lemma 7.11), in the form needed for the conversion rule *)
Theorem lemma15 D X Y : wt D X -> wt D Y -> uconv (er X) (er Y) -> exists Z, red X Z /\ red Y Z.
Proof.
  intros HX HY Hc.
  destruct (wt_nf _ _ HX) as [nX [HrX [HnX [HlX HwX]]]].
  destruct (wt_nf _ _ HY) as [nY [HrY [HnY [HlY HwY]]]].
  assert (E : er nX = er nY).
  { apply unf_conv_eq; [apply lnf_er; exact HlX | apply lnf_er; exact HlY |].
    eapply uc_trans; [apply uc_sym, uc_red, er_lred, red_lred; exact HrX|].
    eapply uc_trans; [exact Hc | apply uc_red, er_lred, red_lred; exact HrY]. }
  pose proof (er_inj_nf _ _ _ HwX HwY HnX HnY E) as E'. subst. exists nY. split; assumption.
Qed.

(* ---------- Lemma 15 restricted to TYPES: valid for EVERY PTS ----------
   [lemma15] above needs uniqueness of types, and [lemma15_fails] below shows that for arbitrary
   typable terms it is false without it: the culprit is the erased codomain label of a lambda
   whose type is not constrained.  But Theorem 4 only ever applies Lemma 15 to TYPES (terms whose
   type is a sort).  For those, labels are recovered without uniqueness:
   - a lambda is never a type; inside a type it only occurs at a position whose expected type is
     fixed, and then Pi-injectivity recovers its labels;
   - neutral terms (variable/application heads) have a unique type up to conversion in any PTS,
     which recovers the labels of applications. *)

Definition ty (D : list term) (X : term) := (exists s, X = Srt s) \/ (exists s, typ D X (Srt s)).
Definition neu (X : term) : Prop := match X with Var _ => True | App _ _ _ _ => True | _ => False end.

Lemma inv_var D n T : typ D (Var n) T ->
  exists A, nth_error D n = Some A /\ lconv (lift (S n) A) T.
Proof.
  intro H. remember (Var n) as t eqn:E. revert n E.
  induction H; intros n0 E; try discriminate.
  - injection E; intros; subst. exists A. split; [assumption | apply lc_red; constructor].
  - destruct (IHtyp1 _ E) as [A0 [H3 H4]]. exists A0. split; [exact H3|].
    eapply lc_trans; [exact H4 | apply conv_of_red; exact H1].
Qed.

Lemma inv_srt D s T : typ D (Srt s) T -> exists s', lconv (Srt s') T.
Proof.
  intro H. remember (Srt s) as t eqn:E. revert s E.
  induction H; intros s0 E; try discriminate.
  - exists s2. apply lc_red; constructor.
  - destruct (IHtyp1 _ E) as [s' H3]. exists s'.
    eapply lc_trans; [exact H3 | apply conv_of_red; exact H1].
Qed.

Lemma inv_pi D A B T : typ D (Pi A B) T -> exists s, lconv (Srt s) T.
Proof.
  intro H. remember (Pi A B) as t eqn:E. revert A B E.
  induction H; intros A0 B0 E; try discriminate.
  - exists s3. apply lc_red; constructor.
  - destruct (IHtyp1 _ _ E) as [s' H3]. exists s'.
    eapply lc_trans; [exact H3 | apply conv_of_red; exact H1].
Qed.

Lemma lred_srt (s : sort) (w : term) : lred (Srt s) w -> w = Srt s.
Proof.
  intro H. remember (Srt s) as t eqn:E. revert E.
  induction H as [t|t u v Hs _ _]; intro E; [reflexivity | subst; inversion Hs].
Qed.

Lemma srt_pi_nconv (s : sort) (A B : term) : ~ lconv (Srt s) (Pi A B).
Proof.
  intro H. destruct (lconv_cr _ _ H) as [w [H1 H2]]. apply lred_srt in H1. subst w.
  destruct (lred_pi_inv _ _ _ H2) as [A1 [B1 [E _]]]. discriminate.
Qed.

Lemma lnf_sub_app (A B a c : term) : lnf (App A B a c) -> lnf A /\ lnf B /\ lnf a /\ lnf c.
Proof.
  intro H. split; [|split; [|split]]; intros u Hu.
  - exact (H _ (ls_app1 _ _ _ _ _ Hu)).
  - exact (H _ (ls_app2 _ _ _ _ _ Hu)).
  - exact (H _ (ls_app3 _ _ _ _ _ Hu)).
  - exact (H _ (ls_app4 _ _ _ _ _ Hu)).
Qed.

(* neutral terms have a unique type up to conversion, in any PTS *)
Lemma neu_type D X T T' : neu X -> typ D X T -> typ D X T' -> lconv T T'.
Proof.
  destruct X as [s|n|A B|A B b|A B a c]; cbn; intros Hn H H'; try contradiction.
  - destruct (inv_var _ _ _ H) as [A [E1 C1]]. destruct (inv_var _ _ _ H') as [A' [E2 C2]].
    rewrite E1 in E2. injection E2; intros <-. eapply lc_trans; [apply lc_sym; exact C1 | exact C2].
  - destruct (inv_app ax rl _ _ _ _ _ _ H) as [_ [_ [_ C1]]].
    destruct (inv_app ax rl _ _ _ _ _ _ H') as [_ [_ [_ C2]]].
    eapply lc_trans; [apply lc_sym; exact C1 | exact C2].
Qed.

(* the head of a well-typed loose-normal application is neutral *)
Lemma app_head_neu D A B a c T : typ D (App A B a c) T -> lnf (App A B a c) -> neu a.
Proof.
  intros H Hn. destruct (inv_app ax rl _ _ _ _ _ _ H) as [Ha _].
  destruct a as [s|n|A0 B0|A0 B0 b0|A0 B0 a0 c0]; cbn; auto.
  - destruct (inv_srt _ _ _ Ha) as [s' C]. exact (srt_pi_nconv _ _ _ C).
  - destruct (inv_pi _ _ _ _ Ha) as [s' C]. exact (srt_pi_nconv _ _ _ C).
  - exact (Hn _ (ls_beta _ _ _ _ _ _)).
Qed.

Lemma cond_typ D X Y :
  (ty D X /\ ty D Y) \/ (exists T T', typ D X T /\ typ D Y T' /\ (lconv T T' \/ neu X)) ->
  (forall s, X <> Srt s) -> (forall s, Y <> Srt s) ->
  (exists T, typ D X T) /\ (exists T', typ D Y T').
Proof.
  intros [[[[s E]|[s H]] [[s' E']|[s' H']]]|[T [T' [H [H' _]]]]] NX NY;
    try (exfalso; eapply NX; eassumption); try (exfalso; eapply NY; eassumption); eauto.
Qed.

(* typed tight-normal TYPES in one context are determined by their erasure -- no uniqueness *)
Lemma er_inj_ty (X : term) : forall D Y, tnf X -> tnf Y -> er X = er Y ->
  (ty D X /\ ty D Y) \/ (exists T T', typ D X T /\ typ D Y T' /\ (lconv T T' \/ neu X)) -> X = Y.
Proof.
  induction X as [s|n|A IHA B IHB|A IHA B IHB b IHb|A IHA B IHB a IHa c IHc];
    intros D Y HnX HnY E Hc;
    destruct Y as [s'|n'|A' B'|A' B' b'|A' B' a' c']; cbn [er] in E; try discriminate;
    injection E; intros; subst; try reflexivity;
    (destruct (cond_typ _ _ _ Hc ltac:(intros s0 E0; discriminate) ltac:(intros s0 E0; discriminate))
       as [[T HX] [T' HY]]).
  - (* Pi : both components are types *)
    destruct (peel_pi ax rl _ _ _ _ HX) as [s1 [s2 [s3 [_ [HA HB]]]]].
    destruct (peel_pi ax rl _ _ _ _ HY) as [t1 [t2 [t3 [_ [HA' HB']]]]].
    destruct (tnf_sub_pi _ _ HnX) as [HnA HnB]. destruct (tnf_sub_pi _ _ HnY) as [HnA' HnB'].
    assert (A = A') by (apply (IHA D A'); [exact HnA | exact HnA' | assumption |
                          left; split; right; eexists; eassumption]).
    subst A'.
    assert (B = B') by (apply (IHB (A :: D) B'); [exact HnB | exact HnB' | assumption |
                          left; split; right; eexists; eassumption]).
    subst. reflexivity.
  - (* Lam : never a type; its expected type fixes both labels *)
    destruct (inv_lam ax rl _ _ _ _ _ HX) as [[s HP] [Hb CX]].
    destruct (inv_lam ax rl _ _ _ _ _ HY) as [_ [Hb' CY]].
    assert (CT : lconv T T').
    { destruct Hc as [[[[s0 E0]|[s0 Hq0]] _]|[T1 [T1' [Hq1 [Hq1' [C|N]]]]]];
        [discriminate | | | contradiction].
      - exfalso. destruct (inv_lam ax rl _ _ _ _ _ Hq0) as [_ [_ C0]].
        exact (srt_pi_nconv _ _ _ (lc_sym _ _ C0)).
      - destruct (inv_lam ax rl _ _ _ _ _ Hq1) as [_ [_ C1]].
        destruct (inv_lam ax rl _ _ _ _ _ Hq1') as [_ [_ C1']].
        eapply lc_trans; [apply lc_sym; exact CX|].
        eapply lc_trans; [exact C1|]. eapply lc_trans; [exact C|].
        eapply lc_trans; [apply lc_sym; exact C1' | exact CY]. }
    assert (CP : lconv (Pi A B) (Pi A' B')).
    { eapply lc_trans; [exact CX|]. eapply lc_trans; [exact CT | apply lc_sym; exact CY]. }
    destruct (pi_inj _ _ _ _ CP) as [CA CB].
    destruct (lnf_sub_lam _ _ _ (typed_tnf_lnf ax rl _ _ _ HX HnX)) as [LA [LB _]].
    destruct (lnf_sub_lam _ _ _ (typed_tnf_lnf ax rl _ _ _ HY HnY)) as [LA' [LB' _]].
    pose proof (lnf_conv_eq _ _ LA LA' CA) as <-. pose proof (lnf_conv_eq _ _ LB LB' CB) as <-.
    destruct (tnf_sub_lam _ _ _ HnX) as [_ [_ Hnb]]. destruct (tnf_sub_lam _ _ _ HnY) as [_ [_ Hnb']].
    assert (b = b') by (apply (IHb (A :: D) b'); [exact Hnb | exact Hnb' | assumption |
      right; exists B, B; split; [exact Hb | split; [exact Hb' | left; apply lc_red; constructor]]]).
    subst. reflexivity.
  - (* App : the head is neutral, hence has a unique type, which fixes the labels *)
    pose proof (typed_tnf_lnf ax rl _ _ _ HX HnX) as LX. pose proof (typed_tnf_lnf ax rl _ _ _ HY HnY) as LY.
    destruct (inv_app ax rl _ _ _ _ _ _ HX) as [Ha [Hc1 _]].
    destruct (inv_app ax rl _ _ _ _ _ _ HY) as [Ha' [Hc1' _]].
    destruct (tnf_sub_app _ _ _ _ HnX) as [_ [_ [Hna Hnc]]].
    destruct (tnf_sub_app _ _ _ _ HnY) as [_ [_ [Hna' Hnc']]].
    pose proof (app_head_neu _ _ _ _ _ _ HX LX) as Nh.
    assert (a = a') by (apply (IHa D a'); [exact Hna | exact Hna' | assumption |
      right; exists (Pi A B), (Pi A' B'); split; [exact Ha | split; [exact Ha' | right; exact Nh]]]).
    subst a'.
    destruct (pi_inj _ _ _ _ (neu_type _ _ _ _ Nh Ha Ha')) as [CA CB].
    destruct (lnf_sub_app _ _ _ _ LX) as [LA [LB _]]. destruct (lnf_sub_app _ _ _ _ LY) as [LA' [LB' _]].
    pose proof (lnf_conv_eq _ _ LA LA' CA) as <-. pose proof (lnf_conv_eq _ _ LB LB' CB) as <-.
    assert (c = c') by (apply (IHc D c'); [exact Hnc | exact Hnc' | assumption |
      right; exists A, A; split; [exact Hc1 | split; [exact Hc1' | left; apply lc_red; constructor]]]).
    subst. reflexivity.
Qed.

Lemma ty_nf D X : ty D X -> exists nX, red X nX /\ tnf nX /\ lnf nX /\ ty D nX.
Proof.
  intros [[s E]|[s H]].
  - subst. exists (Srt s).
    split; [constructor | split; [intros u Hu; inversion Hu
                                 | split; [intros u Hu; inversion Hu | left; eauto]]].
  - destruct (SN_nf _ (HSN _ _ _ H)) as [n [Hr Hn]].
    pose proof (subject_red ax rl _ _ _ _ H Hr) as Hn'.
    exists n. split; [exact Hr | split; [exact Hn | split; [exact (typed_tnf_lnf ax rl _ _ _ Hn' Hn)
                                                          | right; eauto]]].
Qed.

(* Lemma 15 for types: what Theorem 4 actually uses.  No uniqueness of types. *)
Theorem lemma15_ty D X Y : ty D X -> ty D Y -> uconv (er X) (er Y) -> exists Z, red X Z /\ red Y Z.
Proof.
  intros HX HY Hc.
  destruct (ty_nf _ _ HX) as [nX [HrX [HnX [HlX HwX]]]].
  destruct (ty_nf _ _ HY) as [nY [HrY [HnY [HlY HwY]]]].
  assert (E : er nX = er nY).
  { apply unf_conv_eq; [apply lnf_er; exact HlX | apply lnf_er; exact HlY |].
    eapply uc_trans; [apply uc_sym, uc_red, er_lred, red_lred; exact HrX|].
    eapply uc_trans; [exact Hc | apply uc_red, er_lred, red_lred; exact HrY]. }
  pose proof (er_inj_ty _ _ _ HnX HnY E (or_introl (conj HwX HwY))) as E'. subst.
  exists nY. split; assumption.
Qed.

Lemma conv_to D a TA B s : typ D a TA -> typ D B (Srt s) -> uconv (er TA) (er B) -> typ D a B.
Proof.
  intros Ha HB Hc.
  assert (HwA : ty D TA) by exact (cot ax rl _ _ _ Ha).
  destruct (lemma15_ty D TA B HwA (or_intror (ex_intro _ _ HB)) Hc) as [Z [H1 H2]].
  assert (HZ : typ D Z (Srt s)) by (eapply subject_red; eassumption).
  eapply t_conv; [eapply t_conv; [exact Ha | exact HZ | left; exact H1] | exact HB | right; exact H2].
Qed.

(* Theorem 4: every ordinary derivation lifts to a |-+ derivation in any lifting of the context.
   Valid for every PTS (no uniqueness of types). *)
Theorem lift_typ G t T : utyp G t T -> forall D, map er D = G -> wf D ->
  exists t' T', typ D t' T' /\ er t' = t /\ er T' = T.
Proof.
  induction 1 as [G s1 s2 HG Hax|G n A HG Hn|G A B s1 s2 s3 Hr HA IHA HB IHB
                 |G A B b s HP IHP Hb IHb|G A B a c Ha IHa Hc IHc|G a A B s Ha IHa HB IHB Hcv];
    intros D ED HD.
  - exists (Srt s1), (Srt s2). split; [constructor; assumption | split; reflexivity].
  - subst G. rewrite nth_error_map in Hn.
    destruct (nth_error D n) as [A1|] eqn:En; cbn in Hn; [|discriminate].
    injection Hn; intros <-.
    exists (Var n), (lift (S n) A1).
    split; [constructor; assumption | split; [reflexivity | apply er_lift]].
  - destruct (IHA D ED HD) as [A1 [T1 [H1 [E1 E2]]]]. apply er_srt_inv in E2; subst T1.
    assert (HD' : wf (A1 :: D)) by (econstructor; exact H1).
    destruct (IHB (A1 :: D) ltac:(cbn; congruence) HD') as [B1 [T2 [H2 [E3 E4]]]].
    apply er_srt_inv in E4; subst T2.
    exists (Pi A1 B1), (Srt s3).
    split; [eapply t_pi; eassumption | split; [cbn; congruence | reflexivity]].
  - destruct (IHP D ED HD) as [P1 [T1 [H1 [E1 E2]]]]. apply er_srt_inv in E2; subst T1.
    destruct (er_pi_inv _ _ _ E1) as [A1 [B1 [-> [EA EB]]]].
    destruct (peel_pi ax rl _ _ _ _ H1) as [t1 [t2 [t3 [_ [HA1 HB1]]]]].
    assert (HD' : wf (A1 :: D)) by (econstructor; exact HA1).
    destruct (IHb (A1 :: D) ltac:(cbn; congruence) HD') as [b1 [Tb [H2 [E3 E4]]]].
    assert (Hb1 : typ (A1 :: D) b1 B1).
    { eapply conv_to; [exact H2 | exact HB1 | rewrite E4, EB; apply uc_red; constructor]. }
    exists (Lam A1 B1 b1), (Pi A1 B1).
    split; [eapply t_lam; eassumption | split; cbn; congruence].
  - destruct (IHa D ED HD) as [a1 [Ta [H1 [E1 E2]]]].
    destruct (er_pi_inv _ _ _ E2) as [A1 [B1 [-> [EA EB]]]].
    destruct (cot ax rl _ _ _ H1) as [[s0 E0]|[s0 HP]]; [discriminate|].
    destruct (peel_pi ax rl _ _ _ _ HP) as [t1 [t2 [t3 [_ [HA1 _]]]]].
    destruct (IHc D ED HD) as [c1 [Tc [H2 [E3 E4]]]].
    assert (Hc1 : typ D c1 A1).
    { eapply conv_to; [exact H2 | exact HA1 | rewrite E4, EA; apply uc_red; constructor]. }
    exists (App A1 B1 a1 c1), (subst (beta c1) B1).
    split; [eapply t_app; eassumption | split; [cbn; congruence | rewrite er_beta; congruence]].
  - destruct (IHa D ED HD) as [a1 [Ta [H1 [E1 E2]]]].
    destruct (IHB D ED HD) as [B1 [TB [H2 [E3 E4]]]]. apply er_srt_inv in E4; subst TB.
    exists a1, B1.
    split; [eapply conv_to; [exact H1 | exact H2 | rewrite E2, E3; exact Hcv] | split; assumption].
Qed.

Lemma lift_ctx G : uwf G -> exists D, map er D = G /\ wf D.
Proof.
  induction G as [|A G IH]; intro H.
  - exists []. split; [reflexivity | constructor].
  - inversion H as [|G0 A0 s HA]; subst.
    destruct (IH (utyp_uwf _ _ _ HA)) as [D [ED HD]].
    destruct (lift_typ _ _ _ HA D ED HD) as [A1 [T1 [H1 [E1 E2]]]].
    apply er_srt_inv in E2; subst T1.
    exists (A1 :: D). split; [cbn; congruence | econstructor; exact H1].
Qed.

(* Corollary 2: the ordinary PTS is strongly normalizing.  Valid for every PTS whose labeled
   version is tightly SN (e.g. every PTS with a model in the sense of Generic.v). *)
Theorem unlabeled_SN G t T : utyp G t T -> USN t /\ USN T.
Proof.
  intro H. destruct (lift_ctx _ (utyp_uwf _ _ _ H)) as [D [ED HD]].
  destruct (lift_typ _ _ _ H D ED HD) as [t1 [T1 [H1 [E1 E2]]]]. subst t T.
  split; [apply er_LSN; eapply typed_LSN; eassumption |].
  destruct (cot ax rl _ _ _ H1) as [[s E]|[s HT]].
  - subst. constructor. intros u Hu. inversion Hu.
  - apply er_LSN. eapply typed_LSN; eassumption.
Qed.

End Lifting.
End Unlabeled.

Arguments uterm : clear implicits.

(* ---------- without uniqueness of types, Lemma 15 fails ---------- *)

Inductive s4 := Star4 | Box1 | Box2 | Tri.
Inductive ax4 : s4 -> s4 -> Prop :=
| ax4_1 : ax4 Star4 Box1 | ax4_2 : ax4 Star4 Box2 | ax4_3 : ax4 Box1 Tri | ax4_4 : ax4 Box2 Tri.
Inductive rl4 : s4 -> s4 -> s4 -> Prop :=
| rl4_1 : rl4 Box1 Tri Tri.

Lemma lnf_noapp_lam (A B b : term s4) :
  lnf A -> lnf B -> lnf b -> lnf (Lam A B b).
Proof. intros HA HB Hb u Hu. inversion Hu; subst; [eapply HA | eapply HB | eapply Hb]; eassumption. Qed.

Lemma lnf_srt (s : s4) : lnf (Srt s).
Proof. intros u Hu. inversion Hu. Qed.

Theorem lemma15_fails : exists t1 t2 T1 T2 : term s4,
  typ ax4 rl4 [] t1 T1 /\ typ ax4 rl4 [] t2 T2 /\ er t1 = er t2 /\ ~ lconv t1 t2.
Proof.
  exists (Lam (Srt Star4) (Srt Box1) (Srt Star4)), (Lam (Srt Star4) (Srt Box2) (Srt Star4)),
         (Pi (Srt Star4) (Srt Box1)), (Pi (Srt Star4) (Srt Box2)).
  assert (H0 : typ ax4 rl4 [] (Srt Star4) (Srt Box1)) by (constructor; constructor).
  assert (Hw : wf ax4 rl4 [Srt Star4]) by (econstructor; exact H0).
  split; [|split; [|split]].
  - eapply t_lam; [eapply t_pi; [apply rl4_1 | exact H0 | constructor; [exact Hw | constructor]]|].
    constructor; [exact Hw | constructor].
  - eapply t_lam; [eapply t_pi; [apply rl4_1 | exact H0 | constructor; [exact Hw | constructor]]|].
    constructor; [exact Hw | constructor].
  - reflexivity.
  - intro H. apply lnf_conv_eq in H; [discriminate | |]; apply lnf_noapp_lam; apply lnf_srt.
Qed.

(* ... and indeed the Assumption fails for this PTS *)
Theorem uniq_fails : utyp ax4 rl4 [] (USrt Star4) (USrt Box1) /\
  utyp ax4 rl4 [] (USrt Star4) (USrt Box2) /\ ~ uconv (USrt Box1) (USrt Box2).
Proof.
  split; [constructor; constructor | split; [constructor; constructor |]].
  intro H. apply usrt_inj in H. discriminate.
Qed.
