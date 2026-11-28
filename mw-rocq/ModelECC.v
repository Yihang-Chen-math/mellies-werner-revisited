(* A model of the (labeled, tight) PTS  ECC_3 :
     sorts  * , []1 , []2 , []3
     axioms * : []1 , []1 : []2 , []2 : []3
     rules  (s, *, * ) , ( *, []k, []k ) , ([]j, []k, []max(j,k))
   satisfying every hypothesis of Generic.typed_SN.

   ECC needs dependent products over universes (e.g. Pi A:[]1. A, whose carrier is a product
   indexed by all level-1 Lambda-sets), so the dependency-erasure ("skeleton") trick of ModelCC
   is not available.  Instead each level i is interpreted with its own Rocq universe u_i, which
   plays the role of an inaccessible cardinal; the index set E is empty.  Rocq has no
   induction-recursion and only finitely many universes per development, so only a finite
   fragment can be treated this way; the construction is uniform in the level, adding a level
   means adding a universe and one branch in each dispatch.

   Implementation notes.
   - Values: [vval i A a] is the value [a : A] tagged with its level [i] (0 = proofs).
     Types are never compared up to conversion: values are only ever *extracted* with
     epsilon / indefinite description from an existence proof, and uniqueness comes from
     injectivity of [vval] (UIP from proof irrelevance).
   - A level-i Lambda-set is [decode i c] for a code [c = (A, R)] with [A : Type@{u_i}].
     Its code (an element of the carrier of [Down []i]) is a *canonical* code chosen by
     epsilon; this avoids ever having to compare types living in different universes. *)
From Stdlib Require Import List Arith Lia FunctionalExtensionality PropExtensionality
  ClassicalEpsilon Classical_Prop ProofIrrelevanceFacts.
From MW Require Import Syntax Meta Generic.
Import ListNotations.

Module PI <: ProofIrrelevance.
  Definition proof_irrelevance := Classical_Prop.proof_irrelevance.
End PI.
Module PIT := ProofIrrelevanceTheory PI.

Inductive esort := EStar | EB1 | EB2 | EB3.
Definition lev (s : esort) : nat := match s with EStar => 0 | EB1 => 1 | EB2 => 2 | EB3 => 3 end.
Definition ofLev (n : nat) : esort := match n with 0 => EStar | 1 => EB1 | 2 => EB2 | _ => EB3 end.
Definition eax (s1 s2 : esort) : Prop :=
  match s1, s2 with EStar, EB1 | EB1, EB2 | EB2, EB3 => True | _, _ => False end.
Definition erl (s1 s2 s3 : esort) : Prop :=
  s3 = match s2 with EStar => EStar | _ => ofLev (Nat.max (lev s1) (lev s2)) end.

Local Abbreviation tm := (term esort).

Universe u1 u2 u3 utop.
Constraint u1 < u2.
Constraint u2 < u3.
Constraint u3 < utop.

Inductive EV : Type :=
| vval (i : nat) (A : Type@{utop}) (a : A)
| vdum.

Definition vprf : EV := vval 0 unit tt.

Local Abbreviation L := (@LSet esort EV).
Local Abbreviation ecar := (@car esort EV).
Local Abbreviation erlz := (@rlz esort EV).

Lemma vval_inj i (A : Type@{utop}) (a b : A) : vval i A a = vval i A b -> a = b.
Proof.
  intro H.
  pose (g := fun w : EV => match w with
                           | vval _ T x => existT (fun T : Type@{utop} => T) T x
                           | vdum => existT (fun T : Type@{utop} => T) unit tt end).
  pose proof (f_equal g H) as E. cbn in E. exact (PIT.EqdepTheory.inj_pair2 _ _ _ _ _ E).
Qed.

Lemma vval_tag i j A B a b : vval i A a = vval j B b -> i = j.
Proof. intro H. injection H. auto. Qed.

Lemma CR_ext (P Q : tm -> Prop) : (forall t, P t <-> Q t) -> CR P -> CR Q.
Proof.
  intros H [H1 H2 H3]. split.
  - intros t Ht. apply H1, H, Ht.
  - intros t u Ht Hs. apply H. eapply H2; [apply H, Ht | exact Hs].
  - intros t Hn Hu. apply H. apply H3; [exact Hn|]. intros u Hs. apply H, Hu, Hs.
Qed.

Lemma LSet_ext (X X' : L) : (forall v, ecar X v <-> ecar X' v) ->
  (forall t v, erlz X t v <-> erlz X' t v) -> X = X'.
Proof.
  destruct X as [c r], X' as [c' r']; cbn. intros H1 H2.
  assert (c = c') as ->
    by (apply functional_extensionality; intro v; apply propositional_extensionality; auto).
  assert (r = r') as -> by (apply functional_extensionality; intro t;
    apply functional_extensionality; intro v; apply propositional_extensionality; auto).
  reflexivity.
Qed.

(* ================= codes, uniformly in the universe level ================= *)

#[universes(polymorphic)]
Section Codes.
Universe u.
Constraint u <= utop.

Definition Code := {A : Type@{u} & tm -> A -> Prop}.
Definition OK (c : Code) : Prop := inhabited (projT1 c) /\ forall a, CR (fun t => projT2 c t a).
Definition decode (i : nat) (c : Code) : L :=
  mkL EV (fun v => exists a : projT1 c, v = vval i (projT1 c) a)
         (fun t v => exists a : projT1 c, v = vval i (projT1 c) a /\ projT2 c t a).
Definition SNcode (A : Type@{u}) : Code := existT (fun A : Type@{u} => tm -> A -> Prop) A (fun t _ => SN t).
Definition rep (i : nat) (X : L) : Prop := exists c : Code, OK c /\ decode i c = X.
Definition canon (i : nat) (X : L) : Code :=
  epsilon (inhabits (SNcode unit)) (fun c => OK c /\ decode i c = X).
Definition carT (i : nat) (X : L) : Type@{u} := projT1 (canon i X).
(* canonical codes of level-i Lambda-sets *)
Definition CCode (i : nat) := {c : Code | OK c /\ canon i (decode i c) = c}.

Lemma OK_SNcode (A : Type@{u}) : inhabited A -> OK (SNcode A).
Proof. intro H. split; [exact H | intro a; exact CR_SN]. Qed.

Lemma canon_spec i X : rep i X -> OK (canon i X) /\ decode i (canon i X) = X.
Proof. intro H. exact (epsilon_spec (inhabits (SNcode unit)) (fun c => OK c /\ decode i c = X) H). Qed.

Lemma canon_CCode i X : rep i X -> OK (canon i X) /\ canon i (decode i (canon i X)) = canon i X.
Proof. intro H. destruct (canon_spec i X H) as [H1 H2]. rewrite H2. auto. Qed.

Lemma CCode_inh i : inhabited (CCode i).
Proof.
  assert (H : rep i (decode i (SNcode unit))) by (exists (SNcode unit); split;
    [apply OK_SNcode; exact (inhabits tt) | reflexivity]).
  exact (inhabits (exist _ (canon i _) (canon_CCode i _ H))).
Qed.

Lemma decode_rlz i c t (a : projT1 c) : erlz (decode i c) t (vval i (projT1 c) a) <-> projT2 c t a.
Proof.
  cbn. split; [intros [a' [E H]]; apply vval_inj in E; subst a'; exact H | intro H; eauto].
Qed.

Lemma Sat_decode i c : OK c -> Sat EV (decode i c).
Proof.
  intros [[a0] Hc]. split; [exists (vval i _ a0); exists a0; reflexivity|].
  intros v [a ->]. apply (CR_ext (fun t => projT2 c t a)); [|exact (Hc a)].
  intro t. symmetry. apply decode_rlz.
Qed.

Lemma rep_Sat i X : rep i X -> Sat EV X.
Proof. intros [c [Hc <-]]. exact (Sat_decode i c Hc). Qed.

Lemma rep_car i X v : rep i X ->
  (ecar X v <-> exists a : carT i X, v = vval i (carT i X) a).
Proof.
  intro H. destruct (canon_spec i X H) as [_ E].
  assert (E' : ecar X v = ecar (decode i (canon i X)) v) by (rewrite E; reflexivity).
  rewrite E'. reflexivity.
Qed.

Lemma rep_inh i X : rep i X -> inhabited (carT i X).
Proof. intro H. exact (proj1 (proj1 (canon_spec i X H))). Qed.

End Codes.

#[universes(polymorphic)]
Lemma rep_lift@{u v | u <= v, v <= utop +} i X : rep@{u} i X -> rep@{v} i X.
Proof.
  intros [[A R] [[Hi Hc] E]]. cbn in Hi, Hc.
  exists (existT (fun A : Type@{v} => tm -> A -> Prop) A R).
  split; [split; cbn; [exact Hi | exact Hc] |].
  rewrite <- E. unfold decode. cbn. reflexivity.
Qed.

(* ================= propositions (level 0) ================= *)

Definition deg (C : tm -> Prop) : L := mkL EV (fun v => v = vprf) (fun t v => v = vprf /\ C t).

#[universes(polymorphic)]
Lemma rep_deg@{u | u <= utop +} C : CR C -> rep@{u} 0 (deg C).
Proof.
  intro HC. exists (existT (fun A : Type@{u} => tm -> A -> Prop) unit (fun t _ => C t)).
  split; [split; [exact (inhabits tt) | intro a; exact HC]|].
  apply LSet_ext; cbn.
  - intro v. split.
    + intros [a E]. destruct a. rewrite E. reflexivity.
    + intro E. rewrite E. exists tt. reflexivity.
  - intros t v. split.
    + intros [a [E H]]. destruct a. rewrite E. split; [reflexivity | exact H].
    + intros [E H]. rewrite E. exists tt. split; [reflexivity | exact H].
Qed.

Lemma deg_inj C C' : deg C = deg C' -> C = C'.
Proof.
  intro H. apply functional_extensionality; intro t. apply propositional_extensionality.
  pose proof (equal_f (equal_f (f_equal erlz H) t) vprf) as E. cbn in E.
  split; intro Hc.
  - assert (Hx : vprf = vprf /\ C' t) by (rewrite <- E; auto). tauto.
  - assert (Hx : vprf = vprf /\ C t) by (rewrite E; auto). tauto.
Qed.

Lemma Sat_deg C : CR C -> Sat EV (deg C).
Proof. intro HC. exact (rep_Sat@{u1} 0 (deg C) (rep_deg@{u1} C HC)). Qed.

(* ================= the universes ================= *)

Definition PCode : Type@{u1} := {C : tm -> Prop | CR C}.

Definition EUp (s : esort) (X : L) : Prop :=
  match s with
  | EStar => exists C, CR C /\ X = deg C
  | EB1 => rep@{u1} 1 X
  | EB2 => rep@{u2} 2 X
  | EB3 => rep@{u3} 3 X
  end.

Definition EDown (s : esort) : L :=
  match s with
  | EStar => decode@{u1} 1 (SNcode PCode)
  | EB1 => decode@{u2} 2 (SNcode (CCode@{u1} 1))
  | EB2 => decode@{u3} 3 (SNcode (CCode@{u2} 2))
  | EB3 => decode@{utop} 4 (SNcode (CCode@{u3} 3))
  end.

Definition Econg (i : Empty_set) (s : esort) (X X' : L) : Prop := match i with end.
Definition Eeqv (i : Empty_set) (s : esort) (a a' : EV) : Prop := match i with end.

(* extraction of the payload of a tagged value *)
Definition xtr {T : Type@{utop}} (i : nat) (v : EV) (H : exists a : T, v = vval i T a) : T :=
  proj1_sig (constructive_indefinite_description _ H).
Lemma xtr_eq (T : Type@{utop}) i (a : T) H : xtr i (vval i T a) H = a.
Proof.
  unfold xtr. destruct (constructive_indefinite_description _ H) as [a' E]. cbn.
  symmetry. exact (vval_inj _ _ _ _ E).
Qed.

Definition upv (v : EV) : L :=
  match dec (exists a : PCode, v = vval 1 PCode a) with
  | left H => deg (proj1_sig (xtr 1 v H))
  | right _ =>
  match dec (exists a : CCode@{u1} 1, v = vval 2 (CCode@{u1} 1) a) with
  | left H => decode@{u1} 1 (proj1_sig (xtr 2 v H))
  | right _ =>
  match dec (exists a : CCode@{u2} 2, v = vval 3 (CCode@{u2} 2) a) with
  | left H => decode@{u2} 2 (proj1_sig (xtr 3 v H))
  | right _ =>
  match dec (exists a : CCode@{u3} 3, v = vval 4 (CCode@{u3} 3) a) with
  | left H => decode@{u3} 3 (proj1_sig (xtr 4 v H))
  | right _ => LDummy EV
  end end end end.

Definition isCode (v : EV) : Prop :=
  (exists a : PCode, v = vval 1 PCode a) \/
  (exists a : CCode@{u1} 1, v = vval 2 (CCode@{u1} 1) a) \/
  (exists a : CCode@{u2} 2, v = vval 3 (CCode@{u2} 2) a) \/
  (exists a : CCode@{u3} 3, v = vval 4 (CCode@{u3} 3) a).

Definition downv (X : L) : EV := epsilon (inhabits vdum) (fun v => isCode v /\ upv v = X).

Ltac tagneq := match goal with H : vval _ _ _ = vval _ _ _ |- _ =>
  exfalso; let Ht := fresh in pose proof (vval_tag _ _ _ _ _ _ H) as Ht; discriminate Ht end.

Lemma upv_0 (a : PCode) : upv (vval 1 PCode a) = deg (proj1_sig a).
Proof.
  unfold upv. destruct (dec _) as [H|H]; [rewrite xtr_eq; reflexivity | exfalso; eauto].
Qed.

Lemma upv_1 (a : CCode@{u1} 1) : upv (vval 2 (CCode@{u1} 1) a) = decode@{u1} 1 (proj1_sig a).
Proof.
  unfold upv. destruct (dec _) as [[x H]|_]; [tagneq|].
  destruct (dec _) as [H|H]; [rewrite xtr_eq; reflexivity | exfalso; eauto].
Qed.

Lemma upv_2 (a : CCode@{u2} 2) : upv (vval 3 (CCode@{u2} 2) a) = decode@{u2} 2 (proj1_sig a).
Proof.
  unfold upv. destruct (dec _) as [[x H]|_]; [tagneq|].
  destruct (dec _) as [[x H]|_]; [tagneq|].
  destruct (dec _) as [H|H]; [rewrite xtr_eq; reflexivity | exfalso; eauto].
Qed.

Lemma upv_3 (a : CCode@{u3} 3) : upv (vval 4 (CCode@{u3} 3) a) = decode@{u3} 3 (proj1_sig a).
Proof.
  unfold upv. destruct (dec _) as [[x H]|_]; [tagneq|].
  destruct (dec _) as [[x H]|_]; [tagneq|].
  destruct (dec _) as [[x H]|_]; [tagneq|].
  destruct (dec _) as [H|H]; [rewrite xtr_eq; reflexivity | exfalso; eauto].
Qed.

(* ================= levels (tags) ================= *)

Definition tagOf (X : L) : nat :=
  epsilon (inhabits 0) (fun i => exists (A : Type@{utop}) (a : A), ecar X (vval i A a)).
Definition pick (X : L) : EV := epsilon (inhabits vdum) (ecar X).
Definition tagY (X : L) (Y : EV -> L) : nat := tagOf (Y (pick X)).

#[universes(polymorphic)]
Lemma tagOf_rep@{u | u <= utop +} i X : rep@{u} i X -> tagOf X = i.
Proof.
  intros [c [[[a0] _] <-]].
  assert (Hex : exists j (A : Type@{utop}) (a : A), ecar (decode@{u} i c) (vval j A a))
    by (exists i, (projT1 c), a0; exists a0; reflexivity).
  destruct (epsilon_spec (inhabits 0) _ Hex) as [A [a [a' E]]].
  unfold tagOf. exact (vval_tag _ _ _ _ _ _ E).
Qed.

Lemma pick_spec X : (exists a, ecar X a) -> ecar X (pick X).
Proof. intro H. exact (epsilon_spec (inhabits vdum) (ecar X) H). Qed.

Lemma Up_Sat s X : EUp s X -> Sat EV X.
Proof.
  destruct s; cbn.
  - intros [C [HC ->]]. exact (Sat_deg C HC).
  - apply rep_Sat. - apply rep_Sat. - apply rep_Sat.
Qed.

Lemma Up_tag s X : EUp s X -> tagOf X = lev s.
Proof.
  destruct s; cbn.
  - intros [C [HC ->]]. exact (tagOf_rep@{u1} 0 _ (rep_deg@{u1} C HC)).
  - apply tagOf_rep@{u1}. - apply tagOf_rep@{u2}. - apply tagOf_rep@{u3}.
Qed.

Lemma Up_rep1 s X : EUp s X -> lev s <= 1 -> rep@{u1} (lev s) X.
Proof.
  destruct s; cbn; intros H Hl; try lia.
  - destruct H as [C [HC ->]]. apply rep_deg@{u1}; exact HC.
  - exact H.
Qed.

Lemma Up_rep2 s X : EUp s X -> lev s <= 2 -> rep@{u2} (lev s) X.
Proof.
  destruct s; cbn; intros H Hl; try lia.
  - destruct H as [C [HC ->]]. apply rep_deg@{u2}; exact HC.
  - exact (rep_lift@{u1 u2} 1 X H).
  - exact H.
Qed.

Lemma Up_rep3 s X : EUp s X -> rep@{u3} (lev s) X.
Proof.
  destruct s; cbn; intros H.
  - destruct H as [C [HC ->]]. apply rep_deg@{u3}; exact HC.
  - exact (rep_lift@{u1 u3} 1 X H).
  - exact (rep_lift@{u2 u3} 2 X H).
  - exact H.
Qed.

(* ================= the product lemma (2.2), as in ModelCC ================= *)

Lemma PiReal_ext X Y t f g : (forall a, ecar X a -> f a = g a) ->
  PiReal EV X Y t f -> PiReal EV X Y t g.
Proof. intros H Hf a b A' B' Ha Hb HA HB. rewrite <- (H a Ha). apply Hf; auto. Qed.

Lemma SN_App_inv3 (A B a c : tm) : SN (App A B a c) -> SN a.
Proof.
  intro H. remember (App A B a c) as u eqn:E. revert A B a c E.
  induction H as [u _ IH]; intros A B a c ->. constructor; intros a' Hs.
  eapply IH; [apply st_app3; exact Hs | reflexivity].
Qed.

Lemma PiReal_CR X Y f : Sat EV X -> (forall a, ecar X a -> Sat EV (Y a) /\ ecar (Y a) (f a)) ->
  CR (fun t => PiReal EV X Y t f).
Proof.
  intros HX HY. split.
  - intros t Ht. destruct HX as [[a Ha] HXc]. destruct (HY a Ha) as [[_ HYc] Hfa].
    apply (SN_App_inv3 (Srt EStar) (Srt EStar) t (Var 0)).
    apply (cr1 _ (HYc (f a) Hfa)). apply Ht; auto.
    + apply CR_var. exact (HXc a Ha).
    + constructor; intros u Hs; inversion Hs.
    + constructor; intros u Hs; inversion Hs.
  - intros t u Ht Hs a b A' B' Ha Hb HA HB.
    destruct (HY a Ha) as [[_ HYc] Hfa].
    apply (cr2 _ (HYc (f a) Hfa) (App A' B' t b)); [apply Ht; auto | apply st_app3; exact Hs].
  - intros t Hn Hred a b A' B' Ha Hb HA HB.
    destruct (HY a Ha) as [[_ HYc] Hfa].
    pose proof (HYc (f a) Hfa) as CY. pose proof (proj2 HX a Ha) as CX.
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

(* what the generic theorem asks of (PiD, lamD, appU) at an admissible pair *)
Definition PCar (X : L) (Y : EV -> L) (F : EV -> EV) := forall a, ecar X a -> ecar (Y a) (F a).
Definition ProdOK (X : L) (Y : EV -> L) (PD : L) (lam : (EV -> EV) -> EV) (app : EV -> EV -> EV) :=
  (forall F, PCar X Y F -> ecar PD (lam F)) /\
  (forall F a, PCar X Y F -> ecar X a -> app (lam F) a = F a) /\
  (forall b, ecar PD b -> PCar X Y (app b)) /\
  (forall F t, PCar X Y F -> PiReal EV X Y t F -> erlz PD t (lam F)) /\
  (forall b t, ecar PD b -> erlz PD t b -> PiReal EV X Y t (app b)).

Lemma ProdOK_ext X Y PD lam app lam' app' : ProdOK X Y PD lam app ->
  (forall F, lam' F = lam F) -> (forall b a, app' b a = app b a) -> ProdOK X Y PD lam' app'.
Proof.
  intros [H1 [H2 [H3 [H4 H5]]]] El Ea.
  assert (Ea' : forall b, app' b = app b)
    by (intro b; apply functional_extensionality; intro a; apply Ea).
  split; [|split; [|split; [|split]]]; intros; rewrite ?El, ?Ea'; auto.
Qed.

(* ================= products of a level-j domain and a level-k family, at universe u ================= *)

#[universes(polymorphic)]
Section Prod.
Universe u.
Constraint u <= utop.
Variables (X : L) (Y : EV -> L).

Definition dT : Type@{u} := carT@{u} (tagOf X) X.
Definition dE (a : dT) : EV := vval (tagOf X) dT a.
Definition cT (a : dT) : Type@{u} := carT@{u} (tagY X Y) (Y (dE a)).
Definition Pty : Type@{u} := forall a : dT, cT a.
Definition funOf (f : Pty) (v : EV) : EV :=
  match dec (exists a : dT, v = dE a) with
  | left H => let a := proj1_sig (constructive_indefinite_description _ H) in
              vval (tagY X Y) (cT a) (f a)
  | right _ => vdum
  end.
Definition pcode : Code@{u} :=
  existT (fun A : Type@{u} => tm -> A -> Prop) Pty (fun t f => PiReal EV X Y t (funOf f)).
Definition lamG (m : nat) (F : EV -> EV) : EV :=
  match dec (forall a : dT, exists b : cT a, F (dE a) = vval (tagY X Y) (cT a) b) with
  | left H => vval m Pty (fun a => proj1_sig (constructive_indefinite_description _ (H a)))
  | right _ => vdum
  end.
Definition appG (m : nat) (b : EV) (v : EV) : EV :=
  match dec (exists f : Pty, b = vval m Pty f) with
  | left H => funOf (proj1_sig (constructive_indefinite_description _ H)) v
  | right _ => vdum
  end.

Lemma funOf_dE f a : funOf f (dE a) = vval (tagY X Y) (cT a) (f a).
Proof.
  unfold funOf. destruct (dec _) as [H|H]; [|exfalso; apply H; exists a; reflexivity].
  destruct (constructive_indefinite_description _ H) as [a' E]. cbn.
  unfold dE in E. apply vval_inj in E. subst a'. reflexivity.
Qed.

Lemma appG_vval m f v : appG m (vval m Pty f) v = funOf f v.
Proof.
  unfold appG. destruct (dec _) as [H|H]; [|exfalso; apply H; exists f; reflexivity].
  destruct (constructive_indefinite_description _ H) as [f' E]. cbn.
  apply vval_inj in E. subst f'. reflexivity.
Qed.

Lemma lamG_spec m F : (forall a : dT, exists b : cT a, F (dE a) = vval (tagY X Y) (cT a) b) ->
  exists f : Pty, lamG m F = vval m Pty f /\ forall a, F (dE a) = vval (tagY X Y) (cT a) (f a).
Proof.
  intro H. unfold lamG. destruct (dec _) as [H'|H']; [|contradiction].
  eexists; split; [reflexivity|]. intro a. exact (proj2_sig (constructive_indefinite_description _ (H' a))).
Qed.

Hypothesis HX : rep@{u} (tagOf X) X.
Hypothesis HY : forall a, ecar X a -> rep@{u} (tagY X Y) (Y a).

Lemma carX v : ecar X v <-> exists a : dT, v = dE a.
Proof. exact (rep_car@{u} (tagOf X) X v HX). Qed.

Lemma dE_car a : ecar X (dE a).
Proof. apply carX. exists a. reflexivity. Qed.

Lemma carY a w : ecar (Y (dE a)) w <-> exists b : cT a, w = vval (tagY X Y) (cT a) b.
Proof. exact (rep_car@{u} (tagY X Y) (Y (dE a)) w (HY _ (dE_car a))). Qed.

Lemma funOf_car f v : ecar X v -> ecar (Y v) (funOf f v).
Proof.
  intro Hv. apply carX in Hv. destruct Hv as [a ->]. rewrite funOf_dE.
  apply carY. exists (f a). reflexivity.
Qed.

Lemma pcode_OK : OK@{u} pcode.
Proof.
  split.
  - assert (Hinh : forall a : dT, inhabited (cT a))
      by (intro a; exact (rep_inh@{u} _ _ (HY _ (dE_car a)))).
    exact (inhabits (fun a => epsilon (Hinh a) (fun _ => True))).
  - intro f. cbn. apply PiReal_CR; [exact (rep_Sat@{u} _ _ HX)|].
    intros a Ha. split; [exact (rep_Sat@{u} _ _ (HY a Ha)) | exact (funOf_car f a Ha)].
Qed.

Lemma lam_fun F : PCar X Y F -> exists f : Pty, forall m, lamG m F = vval m Pty f /\
  forall v, ecar X v -> funOf f v = F v.
Proof.
  intro HF.
  assert (H : forall a : dT, exists b : cT a, F (dE a) = vval (tagY X Y) (cT a) b)
    by (intro a; apply carY; apply HF; apply dE_car).
  destruct (lamG_spec 0 F H) as [f [_ Hf]]. exists f. intro m. split.
  - destruct (lamG_spec m F H) as [f' [E Hf']]. rewrite E. f_equal.
    apply functional_extensionality_dep; intro a.
    pose proof (eq_trans (eq_sym (Hf a)) (Hf' a)) as E2. apply vval_inj in E2. exact (eq_sym E2).
  - intros v Hv. apply carX in Hv. destruct Hv as [a ->]. rewrite funOf_dE. symmetry. apply Hf.
Qed.

Lemma prod_ok m : ProdOK X Y (decode@{u} m pcode) (lamG m) (appG m).
Proof.
  split; [|split; [|split; [|split]]].
  - intros F HF. destruct (lam_fun F HF) as [f Hf]. destruct (Hf m) as [E _]. rewrite E.
    exists f. reflexivity.
  - intros F a HF Ha. destruct (lam_fun F HF) as [f Hf]. destruct (Hf m) as [E Hfe]. rewrite E.
    rewrite appG_vval. exact (Hfe a Ha).
  - intros b [f ->] a Ha. rewrite appG_vval. exact (funOf_car f a Ha).
  - intros F t HF HR. destruct (lam_fun F HF) as [f Hf]. destruct (Hf m) as [E Hfe]. rewrite E.
    apply (decode_rlz m pcode t f). cbn.
    apply (PiReal_ext X Y t F); [|exact HR]. intros a Ha. symmetry. exact (Hfe a Ha).
  - intros b t [f ->] HR. apply (decode_rlz m pcode t f) in HR. cbn in HR.
    apply (PiReal_ext X Y t (funOf f)); [|exact HR]. intros a _. symmetry. apply appG_vval.
Qed.

End Prod.

(* products of propositions *)
Definition Preal (X : L) (Y : EV -> L) : tm -> Prop := fun t => PiReal EV X Y t (fun _ => vprf).

Lemma prod_prop X Y : Sat EV X -> (forall a, ecar X a -> exists C, CR C /\ Y a = deg C) ->
  CR (Preal X Y) /\ ProdOK X Y (deg (Preal X Y)) (fun _ => vprf) (fun _ _ => vprf).
Proof.
  intros HX HY.
  assert (Hv : forall a, ecar X a -> ecar (Y a) vprf)
    by (intros a Ha; destruct (HY a Ha) as [C [_ ->]]; reflexivity).
  assert (HF : forall F a, PCar X Y F -> ecar X a -> F a = vprf)
    by (intros F a HF Ha; pose proof (HF a Ha) as H; destruct (HY a Ha) as [C [_ E]];
        rewrite E in H; exact H).
  split.
  - apply PiReal_CR; [exact HX|]. intros a Ha. destruct (HY a Ha) as [C [HC E]].
    split; [rewrite E; exact (Sat_deg C HC) | exact (Hv a Ha)].
  - split; [|split; [|split; [|split]]].
    + intros F _. reflexivity.
    + intros F a HF' Ha. symmetry. exact (HF F a HF' Ha).
    + intros b _ a Ha. exact (Hv a Ha).
    + intros F t HF' HR. split; [reflexivity|]. unfold Preal.
      apply (PiReal_ext X Y t F); [|exact HR]. intros a Ha. exact (HF F a HF' Ha).
    + intros b t _ [_ HR]. exact HR.
Qed.

(* ================= the model's Pi, lambda and application ================= *)
(* The level of Pi(X,Y) is determined by (X,Y): k = level of the family, j = level of the
   domain; k = 0 gives a proposition, otherwise the product lives at level max(j,k). *)

Definition PiDE (X : L) (Y : EV -> L) : L :=
  match tagY X Y with
  | 0 => deg (Preal X Y)
  | S _ => match Nat.max (tagOf X) (tagY X Y) with
           | 1 => decode@{u1} 1 (pcode X Y)
           | 2 => decode@{u2} 2 (pcode X Y)
           | 3 => decode@{u3} 3 (pcode X Y)
           | _ => LDummy EV
           end
  end.
Definition lamDE (X : L) (Y : EV -> L) (F : EV -> EV) : EV :=
  match tagY X Y with
  | 0 => vprf
  | S _ => match Nat.max (tagOf X) (tagY X Y) with
           | 1 => lamG@{u1} X Y 1 F
           | 2 => lamG@{u2} X Y 2 F
           | 3 => lamG@{u3} X Y 3 F
           | _ => vdum
           end
  end.
Definition appUE (X : L) (Y : EV -> L) (b a : EV) : EV :=
  match tagY X Y with
  | 0 => vprf
  | S _ => match Nat.max (tagOf X) (tagY X Y) with
           | 1 => appG@{u1} X Y 1 b a
           | 2 => appG@{u2} X Y 2 b a
           | 3 => appG@{u3} X Y 3 b a
           | _ => vdum
           end
  end.

Lemma comp0 X Y : tagY X Y = 0 ->
  PiDE X Y = deg (Preal X Y) /\ (forall F, lamDE X Y F = vprf) /\ (forall b a, appUE X Y b a = vprf).
Proof. intro H. unfold PiDE, lamDE, appUE. rewrite H. auto. Qed.

Lemma comp1 X Y k : tagY X Y = S k -> Nat.max (tagOf X) (S k) = 1 ->
  PiDE X Y = decode@{u1} 1 (pcode X Y) /\ (forall F, lamDE X Y F = lamG@{u1} X Y 1 F) /\
  (forall b a, appUE X Y b a = appG@{u1} X Y 1 b a).
Proof. intros H Hm. unfold PiDE, lamDE, appUE. rewrite H, Hm. auto. Qed.

Lemma comp2 X Y k : tagY X Y = S k -> Nat.max (tagOf X) (S k) = 2 ->
  PiDE X Y = decode@{u2} 2 (pcode X Y) /\ (forall F, lamDE X Y F = lamG@{u2} X Y 2 F) /\
  (forall b a, appUE X Y b a = appG@{u2} X Y 2 b a).
Proof. intros H Hm. unfold PiDE, lamDE, appUE. rewrite H, Hm. auto. Qed.

Lemma comp3 X Y k : tagY X Y = S k -> Nat.max (tagOf X) (S k) = 3 ->
  PiDE X Y = decode@{u3} 3 (pcode X Y) /\ (forall F, lamDE X Y F = lamG@{u3} X Y 3 F) /\
  (forall b a, appUE X Y b a = appG@{u3} X Y 3 b a).
Proof. intros H Hm. unfold PiDE, lamDE, appUE. rewrite H, Hm. auto. Qed.

Lemma tags s1 s2 X Y : EUp s1 X -> (forall a, ecar X a -> EUp s2 (Y a)) ->
  tagOf X = lev s1 /\ tagY X Y = lev s2.
Proof.
  intros HX HY. split; [exact (Up_tag s1 X HX)|].
  unfold tagY. apply (Up_tag s2). apply HY. apply pick_spec. exact (proj1 (Up_Sat s1 X HX)).
Qed.

Lemma master1 s1 s2 X Y : EUp s1 X -> (forall a, ecar X a -> EUp s2 (Y a)) ->
  1 <= lev s2 -> Nat.max (lev s1) (lev s2) = 1 ->
  rep@{u1} 1 (PiDE X Y) /\ ProdOK X Y (PiDE X Y) (lamDE X Y) (appUE X Y).
Proof.
  intros HX HY H1 Hm. destruct (tags s1 s2 X Y HX HY) as [Tx Ty].
  assert (Hk : exists k, lev s2 = S k) by (destruct (lev s2); [lia | eauto]).
  destruct Hk as [k E2].
  assert (RX : rep@{u1} (tagOf X) X) by (rewrite Tx; apply Up_rep1; [exact HX | lia]).
  assert (RY : forall a, ecar X a -> rep@{u1} (tagY X Y) (Y a))
    by (intros a Ha; rewrite Ty; apply Up_rep1; [exact (HY a Ha) | lia]).
  rewrite E2 in Ty, Hm. rewrite <- Tx in Hm.
  destruct (comp1 X Y k Ty Hm) as [EP [EL EA]]. rewrite EP. split.
  - exists (pcode X Y). split; [exact (pcode_OK X Y RX RY) | reflexivity].
  - exact (ProdOK_ext X Y _ _ _ _ _ (prod_ok X Y RX RY 1) EL EA).
Qed.

Lemma master2 s1 s2 X Y : EUp s1 X -> (forall a, ecar X a -> EUp s2 (Y a)) ->
  1 <= lev s2 -> Nat.max (lev s1) (lev s2) = 2 ->
  rep@{u2} 2 (PiDE X Y) /\ ProdOK X Y (PiDE X Y) (lamDE X Y) (appUE X Y).
Proof.
  intros HX HY H1 Hm. destruct (tags s1 s2 X Y HX HY) as [Tx Ty].
  assert (Hk : exists k, lev s2 = S k) by (destruct (lev s2); [lia | eauto]).
  destruct Hk as [k E2].
  assert (RX : rep@{u2} (tagOf X) X) by (rewrite Tx; apply Up_rep2; [exact HX | lia]).
  assert (RY : forall a, ecar X a -> rep@{u2} (tagY X Y) (Y a))
    by (intros a Ha; rewrite Ty; apply Up_rep2; [exact (HY a Ha) | lia]).
  rewrite E2 in Ty, Hm. rewrite <- Tx in Hm.
  destruct (comp2 X Y k Ty Hm) as [EP [EL EA]]. rewrite EP. split.
  - exists (pcode X Y). split; [exact (pcode_OK X Y RX RY) | reflexivity].
  - exact (ProdOK_ext X Y _ _ _ _ _ (prod_ok X Y RX RY 2) EL EA).
Qed.

Lemma master3 s1 s2 X Y : EUp s1 X -> (forall a, ecar X a -> EUp s2 (Y a)) ->
  1 <= lev s2 -> Nat.max (lev s1) (lev s2) = 3 ->
  rep@{u3} 3 (PiDE X Y) /\ ProdOK X Y (PiDE X Y) (lamDE X Y) (appUE X Y).
Proof.
  intros HX HY H1 Hm. destruct (tags s1 s2 X Y HX HY) as [Tx Ty].
  assert (Hk : exists k, lev s2 = S k) by (destruct (lev s2); [lia | eauto]).
  destruct Hk as [k E2].
  assert (RX : rep@{u3} (tagOf X) X) by (rewrite Tx; apply Up_rep3; exact HX).
  assert (RY : forall a, ecar X a -> rep@{u3} (tagY X Y) (Y a))
    by (intros a Ha; rewrite Ty; apply Up_rep3; exact (HY a Ha)).
  rewrite E2 in Ty, Hm. rewrite <- Tx in Hm.
  destruct (comp3 X Y k Ty Hm) as [EP [EL EA]]. rewrite EP. split.
  - exists (pcode X Y). split; [exact (pcode_OK X Y RX RY) | reflexivity].
  - exact (ProdOK_ext X Y _ _ _ _ _ (prod_ok X Y RX RY 3) EL EA).
Qed.

Local Abbreviation Adm' := (@Adm esort Empty_set EV EUp Econg Eeqv).
Local Abbreviation Admissible' := (@Admissible esort erl Empty_set EV EUp Econg Eeqv).

Lemma master s1 s2 s3 X Y : erl s1 s2 s3 -> Adm' s1 s2 X Y ->
  EUp s3 (PiDE X Y) /\ ProdOK X Y (PiDE X Y) (lamDE X Y) (appUE X Y).
Proof.
  intros Hr [HX [HY _]]. destruct s2.
  - unfold erl in Hr; cbn in Hr. subst s3. destruct (tags s1 EStar X Y HX HY) as [_ Ty].
    destruct (comp0 X Y Ty) as [EP [EL EA]]. rewrite EP.
    destruct (prod_prop X Y (Up_Sat _ _ HX) HY) as [HC HP]. split.
    + exists (Preal X Y). auto.
    + refine (ProdOK_ext X Y _ _ _ _ _ HP _ _); intros; [apply EL | apply EA].
  - destruct s1; unfold erl in Hr; cbn in Hr; subst s3.
    + exact (master1 EStar EB1 X Y HX HY ltac:(cbn; lia) eq_refl).
    + exact (master1 EB1 EB1 X Y HX HY ltac:(cbn; lia) eq_refl).
    + exact (master2 EB2 EB1 X Y HX HY ltac:(cbn; lia) eq_refl).
    + exact (master3 EB3 EB1 X Y HX HY ltac:(cbn; lia) eq_refl).
  - destruct s1; unfold erl in Hr; cbn in Hr; subst s3.
    + exact (master2 EStar EB2 X Y HX HY ltac:(cbn; lia) eq_refl).
    + exact (master2 EB1 EB2 X Y HX HY ltac:(cbn; lia) eq_refl).
    + exact (master2 EB2 EB2 X Y HX HY ltac:(cbn; lia) eq_refl).
    + exact (master3 EB3 EB2 X Y HX HY ltac:(cbn; lia) eq_refl).
  - destruct s1; unfold erl in Hr; cbn in Hr; subst s3.
    + exact (master3 EStar EB3 X Y HX HY ltac:(cbn; lia) eq_refl).
    + exact (master3 EB1 EB3 X Y HX HY ltac:(cbn; lia) eq_refl).
    + exact (master3 EB2 EB3 X Y HX HY ltac:(cbn; lia) eq_refl).
    + exact (master3 EB3 EB3 X Y HX HY ltac:(cbn; lia) eq_refl).
Qed.

Lemma master' X Y : Admissible' X Y -> ProdOK X Y (PiDE X Y) (lamDE X Y) (appUE X Y).
Proof. intros [s1 [s2 [s3 [Hr Had]]]]. exact (proj2 (master s1 s2 s3 X Y Hr Had)). Qed.

(* ================= codes: up / down ================= *)

Lemma sig_eq {A : Type} {P : A -> Prop} (x y : {a : A | P a}) : proj1_sig x = proj1_sig y -> x = y.
Proof. destruct x as [x px], y as [y py]; cbn. intros ->. f_equal. apply proof_irrelevance. Qed.

Lemma lev_inj s s' : lev s = lev s' -> s = s'.
Proof. destruct s, s'; cbn; intro H; congruence. Qed.

Lemma Down0_in : EUp EB1 (EDown EStar).
Proof.
  exists (SNcode PCode). split; [|reflexivity].
  apply OK_SNcode. exact (inhabits (exist _ (@SN esort) (@CR_SN esort))).
Qed.
Lemma Down1_in : EUp EB2 (EDown EB1).
Proof. exists (SNcode (CCode@{u1} 1)). split; [apply OK_SNcode; apply CCode_inh | reflexivity]. Qed.
Lemma Down2_in : EUp EB3 (EDown EB2).
Proof. exists (SNcode (CCode@{u2} 2)). split; [apply OK_SNcode; apply CCode_inh | reflexivity]. Qed.

Lemma code_cases v : isCode v -> exists s, ecar (EDown s) v /\ EUp s (upv v).
Proof.
  intros [[a ->]|[[a ->]|[[a ->]|[a ->]]]].
  - exists EStar. split; [exists a; reflexivity|]. rewrite upv_0.
    exists (proj1_sig a). split; [exact (proj2_sig a) | reflexivity].
  - exists EB1. split; [exists a; reflexivity|]. rewrite upv_1.
    exists (proj1_sig a). split; [exact (proj1 (proj2_sig a)) | reflexivity].
  - exists EB2. split; [exists a; reflexivity|]. rewrite upv_2.
    exists (proj1_sig a). split; [exact (proj1 (proj2_sig a)) | reflexivity].
  - exists EB3. split; [exists a; reflexivity|]. rewrite upv_3.
    exists (proj1_sig a). split; [exact (proj1 (proj2_sig a)) | reflexivity].
Qed.

Lemma Down_isCode s v : ecar (EDown s) v -> isCode v.
Proof.
  destruct s; cbn; intros [a ->]; unfold isCode; eauto 10.
Qed.

Lemma upv_inj v v' : isCode v -> isCode v' -> upv v = upv v' -> v = v'.
Proof.
  intros Hv Hv' E.
  destruct (code_cases v Hv) as [s [Hs HU]]. destruct (code_cases v' Hv') as [s' [Hs' HU']].
  rewrite E in HU. pose proof (eq_trans (eq_sym (Up_tag _ _ HU)) (Up_tag _ _ HU')) as El.
  apply lev_inj in El. subst s'.
  destruct s; cbn in Hs, Hs'; destruct Hs as [a ->]; destruct Hs' as [a' ->]; f_equal.
  - rewrite !upv_0 in E. apply sig_eq. exact (deg_inj _ _ E).
  - rewrite !upv_1 in E. apply sig_eq.
    rewrite <- (proj2 (proj2_sig a)), <- (proj2 (proj2_sig a')). rewrite E. reflexivity.
  - rewrite !upv_2 in E. apply sig_eq.
    rewrite <- (proj2 (proj2_sig a)), <- (proj2 (proj2_sig a')). rewrite E. reflexivity.
  - rewrite !upv_3 in E. apply sig_eq.
    rewrite <- (proj2 (proj2_sig a)), <- (proj2 (proj2_sig a')). rewrite E. reflexivity.
Qed.

Lemma downv_spec X : inU EV EUp X -> isCode (downv X) /\ upv (downv X) = X.
Proof.
  intros [s Hs]. apply (epsilon_spec (inhabits vdum) (fun v => isCode v /\ upv v = X)).
  destruct s; cbn in Hs.
  - destruct Hs as [C [HC ->]]. exists (vval 1 PCode (exist _ C HC)).
    split; [left; eexists; reflexivity | rewrite upv_0; reflexivity].
  - exists (vval 2 (CCode@{u1} 1) (exist _ _ (canon_CCode@{u1} 1 X Hs))).
    split; [right; left; eexists; reflexivity | rewrite upv_1; exact (proj2 (canon_spec@{u1} 1 X Hs))].
  - exists (vval 3 (CCode@{u2} 2) (exist _ _ (canon_CCode@{u2} 2 X Hs))).
    split; [right; right; left; eexists; reflexivity | rewrite upv_2; exact (proj2 (canon_spec@{u2} 2 X Hs))].
  - exists (vval 4 (CCode@{u3} 3) (exist _ _ (canon_CCode@{u3} 3 X Hs))).
    split; [right; right; right; eexists; reflexivity | rewrite upv_3; exact (proj2 (canon_spec@{u3} 3 X Hs))].
Qed.

(* ================= the theorem ================= *)

Theorem ECC_SN : forall G a T, typ eax erl G a T -> SN a.
Proof.
  apply (@typed_SN esort eax erl Empty_set EV vdum EUp EDown Econg Eeqv upv downv PiDE lamDE appUE).
  - (* C11 *) exact Up_Sat.
  - (* C11D *)
    intros [| | |] a t [a0 ->].
    + exact (decode_rlz 1 (SNcode PCode) t a0).
    + exact (decode_rlz 2 (SNcode (CCode@{u1} 1)) t a0).
    + exact (decode_rlz 3 (SNcode (CCode@{u2} 2)) t a0).
    + exact (decode_rlz 4 (SNcode (CCode@{u3} 3)) t a0).
  - (* C12 *)
    intros [| | |] [| | |] H; cbn in H; try contradiction.
    + exact Down0_in. + exact Down1_in. + exact Down2_in.
  - (* up_Up *)
    intros s a Ha. destruct (code_cases a (Down_isCode s a Ha)) as [s' [Hs' HU]].
    assert (E : s = s').
    { destruct s, s'; cbn in Ha, Hs'; destruct Ha as [x Ex]; destruct Hs' as [y Ey];
        rewrite Ex in Ey; try (pose proof (vval_tag _ _ _ _ _ _ Ey) as Et; discriminate Et);
        reflexivity. }
    subst s'. exact HU.
  - (* down_Down *)
    intros s X HX. assert (HU : inU EV EUp X) by (exists s; exact HX).
    destruct (downv_spec X HU) as [Hc Hf]. destruct (code_cases _ Hc) as [s' [Hcar HUp]].
    rewrite Hf in HUp. pose proof (eq_trans (eq_sym (Up_tag _ _ HUp)) (Up_tag _ _ HX)) as El.
    apply lev_inj in El. subst s'. exact Hcar.
  - (* up_down *)
    intros X HX. exact (proj2 (downv_spec X HX)).
  - (* down_up *)
    intros a [s Ha]. pose proof (Down_isCode s a Ha) as Hc.
    destruct (code_cases a Hc) as [s' [_ HU]].
    assert (HU' : inU EV EUp (upv a)) by (exists s'; exact HU).
    destruct (downv_spec _ HU') as [Hc' Hf]. exact (upv_inj _ _ Hc' Hc Hf).
  - (* C13 *)
    intros s1 s2 s3 X Y Hr Had. exact (proj1 (master s1 s2 s3 X Y Hr Had)).
  - (* Pi_lam_car *)
    intros X Y F Hadm [HF _]. exact (proj1 (master' X Y Hadm) F HF).
  - (* Pi_beta *)
    intros X Y F a Hadm [HF _] Ha. exact (proj1 (proj2 (master' X Y Hadm)) F a HF Ha).
  - (* Pi_app_car *)
    intros X Y b Hadm Hb. split; [exact (proj1 (proj2 (proj2 (master' X Y Hadm))) b Hb) | intros []].
  - (* Pi_lam_rlz *)
    intros X Y F t Hadm [HF _] HR. exact (proj1 (proj2 (proj2 (proj2 (master' X Y Hadm)))) F t HF HR).
  - (* Pi_app_rlz *)
    intros X Y b t Hadm Hb HR. exact (proj2 (proj2 (proj2 (proj2 (master' X Y Hadm)))) b t Hb HR).
  - (* C21 *) intros [].
  - (* C22 *) intros [].
  - (* C31 *) intros [].
  - (* C32 *) intros [].
  - (* cong_refl *) intros [].
  - (* eqv_refl *) intros [].
  - (* C0 *)
    intros s s' Hn E. destruct s.
    + exfalso. apply Hn. exists EB1. exact Down0_in.
    + exfalso. apply Hn. exists EB2. exact Down1_in.
    + exfalso. apply Hn. exists EB3. exact Down2_in.
    + destruct s'; [| | | reflexivity]; exfalso; apply Hn; rewrite E.
      * exists EB1. exact Down0_in.
      * exists EB2. exact Down1_in.
      * exists EB3. exact Down2_in.
Qed.

Corollary ECC_SN0 : forall G a T, typ0 eax erl G a T -> SN a.
Proof. intros G a T H. apply (ECC_SN G a T). apply typ0_typ. exact H. Qed.

(* anti-vacuity, labeled: Lam A:[]1. Lam x:A. x  and its application to *  *)
Definition kId : tm := Lam (Srt EB1) (Pi (Var 0) (Var 1)) (Lam (Var 0) (Var 1) (Var 0)).
Definition kIdT : tm := Pi (Srt EB1) (Pi (Var 0) (Var 1)).

Lemma kId_typed : typ0 eax erl [] kId kIdT.
Proof.
  assert (H0 : typ0 eax erl [] (Srt EB1) (Srt EB2)) by (constructor; [constructor | exact Logic.I]).
  assert (W1 : wf0 eax erl [Srt EB1]) by (econstructor; exact H0).
  assert (H1 : typ0 eax erl [Srt EB1] (Var 0) (Srt EB1)) by exact (o_var eax erl _ 0 (Srt EB1) W1 eq_refl).
  assert (W2 : wf0 eax erl [Var 0; Srt EB1]) by (econstructor; exact H1).
  assert (H2 : typ0 eax erl [Var 0; Srt EB1] (Var 1) (Srt EB1))
    by exact (o_var eax erl _ 1 (Srt EB1) W2 eq_refl).
  assert (HP1 : typ0 eax erl [Srt EB1] (Pi (Var 0) (Var 1)) (Srt EB1))
    by exact (o_pi eax erl _ _ _ EB1 EB1 EB1 eq_refl H1 H2).
  assert (HP : typ0 eax erl [] kIdT (Srt EB2))
    by exact (o_pi eax erl _ _ _ EB2 EB1 EB2 eq_refl H0 HP1).
  apply (o_lam eax erl _ _ _ _ EB2 HP).
  apply (o_lam eax erl _ _ _ _ EB1 HP1).
  exact (o_var eax erl _ 0 (Var 0) W2 eq_refl).
Qed.

Definition kRedex : tm := App (Srt EB1) (Pi (Var 0) (Var 1)) kId (Srt EStar).

Lemma kRedex_typed : typ0 eax erl [] kRedex (Pi (Srt EStar) (Srt EStar)).
Proof.
  exact (o_app eax erl [] _ _ _ (Srt EStar) kId_typed
           (o_sort eax erl [] EStar EB1 (wf0_nil eax erl) Logic.I)).
Qed.

Lemma kRedex_steps : step kRedex (Lam (Srt EStar) (Srt EStar) (Var 0)).
Proof. exact (st_beta (Srt EB1) (Pi (Var 0) (Var 1)) (Lam (Var 0) (Var 1) (Var 0)) (Srt EStar)). Qed.

Corollary kRedex_SN : SN kRedex.
Proof. exact (ECC_SN0 _ _ _ kRedex_typed). Qed.

