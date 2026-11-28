(* A model of the (labeled, tight) PTS  ECC_omega  -- ALL levels:
     sorts  * , []_1 , []_2 , ...           (here: WStar, WBox n = []_{n+1})
     axioms * : []_1 ,  []_n : []_{n+1}
     rules  (s, *, * ) , ( *, []k, []k ) , ([]j, []k, []max(j,k))
   satisfying every hypothesis of Generic.typed_SN, built inside ONE Rocq universe.

   This is an inaccessible-free model in the spirit of Mellies--Werner: there is no Rocq
   universe per level.  Instead
   - SKELETONS.  A level-M type is described by a skeleton that records only level-M structure;
     every dependency on lower levels is erased into the universal type [Ul (M-1)] of all
     lower-level values.  Carriers are subsets of the skeleton's value type.  This needs no
     induction-recursion: [Vsk M] is defined by recursion on M, then on the skeleton.
   - RELATIONS.  The index set is E = nat (one index per level).  At index i, cong on level-i
     Lambda-sets is "same skeleton" (total elsewhere); this forces families of level-i types
     over domains of level <= i to have a constant skeleton, which is what makes level-i
     products definable.  eqv at index i is a heterogeneous logical relation [rel i]; function
     values carry their domain predicate so that (3.2) holds verbatim.
   - POINTS (N-pt).  Products are non-empty because every generated Lambda-set has canonical
     points ([CPt]), and any two canonical points of the same level are related at every index.
     No unique readability of Lambda-sets is needed: [CPt] is a relation. *)
From Stdlib Require Import List Arith Lia FunctionalExtensionality
  ClassicalEpsilon Classical_Prop ProofIrrelevanceFacts.
From MW Require Import Syntax Meta Generic.
Import ListNotations.

Module PIw <: ProofIrrelevance.
  Definition proof_irrelevance := Classical_Prop.proof_irrelevance.
End PIw.
Module PITw := ProofIrrelevanceTheory PIw.

Inductive wsort := WStar | WBox (n : nat).
Definition wlev (s : wsort) : nat := match s with WStar => 0 | WBox n => S n end.
Definition wax (s1 s2 : wsort) : Prop :=
  match s1, s2 with WStar, WBox 0 => True | WBox n, WBox m => m = S n | _, _ => False end.
Definition wrl (s1 s2 s3 : wsort) : Prop :=
  s3 = match s2 with
       | WStar => WStar
       | WBox k => match s1 with WStar => WBox k | WBox j => WBox (Nat.max j k) end
       end.

Local Abbreviation tm := (term wsort).

(* ================= skeletons and value types ================= *)

Inductive Sk := sU | sL | sA (d s : Sk).

Definition CodeT (V : Sk -> Type) : Type := {σ : Sk & ((V σ -> Prop) * (tm -> V σ -> Prop))%type}.

Fixpoint VskS (V : Sk -> Type) (U : Type) (σ : Sk) : Type :=
  match σ with
  | sU => CodeT V
  | sL => U
  | sA d s => ((VskS V U d -> Prop) * (VskS V U d -> VskS V U s))%type
  end.

(* level m: (value type of each skeleton, universal type of all values of level <= m) *)
Fixpoint Lv (m : nat) : ((Sk -> Type) * Type)%type :=
  match m with
  | 0 => @pair (Sk -> Type) Type (fun _ => unit) {σ : Sk & unit}
  | S m' => let p := Lv m' in
            @pair (Sk -> Type) Type (VskS (fst p) (snd p))
                  ({σ : Sk & VskS (fst p) (snd p) σ} + snd p)%type
  end.

Definition Vsk (m : nat) : Sk -> Type := fst (Lv m).
Definition Ul (m : nat) : Type := snd (Lv m).

Definition WV : Type := {m : nat & {σ : Sk & Vsk m σ}}.
Definition wv (m : nat) (σ : Sk) (x : Vsk m σ) : WV := existT _ m (existT _ σ x).
Definition vdum : WV := wv 0 sL tt.
Definition vprf : WV := wv 0 sU tt.
Definition lvl (v : WV) : nat := projT1 v.

Fixpoint embU (m : nat) : Ul m -> WV :=
  match m as m0 return Ul m0 -> WV with
  | 0 => fun u => wv 0 (projT1 u) tt
  | S m' => fun u => match u with
                     | inl p => wv (S m') (projT1 p) (projT2 p)
                     | inr u' => embU m' u'
                     end
  end.

(* embedding of a raw value of skeleton σ at level S m; skeleton sL is the lower levels *)
Definition emb (m : nat) (σ : Sk) : Vsk (S m) σ -> WV :=
  match σ as σ0 return Vsk (S m) σ0 -> WV with
  | sL => fun u => embU m u
  | sU => fun x => wv (S m) sU x
  | sA d s => fun x => wv (S m) (sA d s) x
  end.

Definition embAt (M : nat) (σ : Sk) : Vsk M σ -> WV :=
  match M as M0 return Vsk M0 σ -> WV with
  | 0 => fun x => wv 0 σ x
  | S m => fun x => emb m σ x
  end.

Local Abbreviation L := (@LSet wsort WV).
Local Abbreviation wcar := (@car wsort WV).
Local Abbreviation wrlz := (@rlz wsort WV).

(* ================= the relations rel i (eqv at index i) ================= *)

Fixpoint relNew (i m : nat) (R : Ul m -> WV -> Prop) (σ : Sk) {struct σ} :
    Vsk (S m) σ -> WV -> Prop :=
  match σ as σ0 return Vsk (S m) σ0 -> WV -> Prop with
  | sU => fun c v' => S m <= i \/
      (forall c' : Vsk (S m) sU, v' = wv (S m) sU c' -> m = i -> projT1 c = projT1 c')
  | sL => fun u v' => R u v'
  | sA d s => fun x v' => S m <= i \/
      (forall d' s' (x' : Vsk (S m) (sA d' s')), v' = wv (S m) (sA d' s') x' ->
         forall y y', fst x y -> fst x' y' ->
           relNew i m R d y (emb m d' y') -> relNew i m R s (snd x y) (emb m s' (snd x' y')))
  end.

Fixpoint relUp (i m : nat) : Ul m -> WV -> Prop :=
  match m as m0 return Ul m0 -> WV -> Prop with
  | 0 => fun _ _ => True
  | S m' => fun u v' => match u with
                        | inl p => relNew i m' (relUp i m') (projT1 p) (projT2 p) v'
                        | inr u' => relUp i m' u' v'
                        end
  end.

Definition rel (i : nat) (v v' : WV) : Prop :=
  match v with
  | existT _ M (existT _ σ x) =>
      (match M as M0 return Vsk M0 σ -> Prop with
       | 0 => fun _ => True
       | S m => fun x => relNew i m (relUp i m) σ x v'
       end) x
  end.

(* ================= codes ================= *)

Definition cpred {M} (c : CodeT (Vsk M)) : Vsk M (projT1 c) -> Prop := fst (projT2 c).
Definition crlz {M} (c : CodeT (Vsk M)) : tm -> Vsk M (projT1 c) -> Prop := snd (projT2 c).

Definition decode (M : nat) (c : CodeT (Vsk M)) : L :=
  mkL WV (fun v => exists x, v = embAt M (projT1 c) x /\ cpred c x)
         (fun t v => exists x, v = embAt M (projT1 c) x /\ cpred c x /\ crlz c t x).

Definition dcode (M : nat) : CodeT (Vsk M) :=
  existT (fun σ => ((Vsk M σ -> Prop) * (tm -> Vsk M σ -> Prop))%type) sU
         ((fun _ => False), (fun _ _ => False)).
Definition canon (M : nat) (X : L) : CodeT (Vsk M) :=
  epsilon (inhabits (dcode M)) (fun c => decode M c = X).
Definition skelOf (M : nat) (X : L) : Sk := projT1 (canon M X).

(* default raw values *)
Fixpoint dfltS (m : nat) (u0 : Ul m) (σ : Sk) {struct σ} : Vsk (S m) σ :=
  match σ as σ0 return Vsk (S m) σ0 with
  | sU => dcode m
  | sL => u0
  | sA d s => ((fun _ => False), (fun _ => dfltS m u0 s))
  end.
Definition dfltU (m : nat) : Ul m :=
  match m as m0 return Ul m0 with
  | 0 => existT (fun _ => unit) sU tt
  | S m' => inl (existT (fun σ => Vsk (S m') σ) sU (dcode m'))
  end.
Definition dflt (m : nat) (σ : Sk) : Vsk (S m) σ := dfltS m (dfltU m) σ.

(* ================= basic lemmas on values ================= *)

Lemma wv_inj m σ (x y : Vsk m σ) : wv m σ x = wv m σ y -> x = y.
Proof.
  unfold wv. intro H.
  apply PITw.EqdepTheory.inj_pair2 in H. apply PITw.EqdepTheory.inj_pair2 in H. exact H.
Qed.

Lemma wv_lvl m m' σ σ' (x : Vsk m σ) (x' : Vsk m' σ') : wv m σ x = wv m' σ' x' -> m = m'.
Proof. intro H. exact (f_equal (@projT1 _ _) H). Qed.

Lemma wv_skel m σ σ' (x : Vsk m σ) (x' : Vsk m σ') : wv m σ x = wv m σ' x' -> σ = σ'.
Proof.
  unfold wv. intro H. apply PITw.EqdepTheory.inj_pair2 in H. exact (f_equal (@projT1 _ _) H).
Qed.

Lemma embU_lvl m (u : Ul m) : lvl (embU m u) <= m.
Proof.
  induction m as [|m IH]; cbn; [lia|].
  destruct u as [p|u']; cbn; [lia | specialize (IH u'); lia].
Qed.

Lemma embU_inj m (u u' : Ul m) : embU m u = embU m u' -> u = u'.
Proof.
  induction m as [|m IH]; cbn.
  - destruct u as [σ []], u' as [σ' []]. intro H. pose proof (wv_skel _ _ _ _ _ H) as E. cbn in E. subst. reflexivity.
  - destruct u as [[σ x]|u1], u' as [[σ' x']|u1']; cbn; intro H.
    + pose proof (wv_skel _ _ _ _ _ H) as E. subst σ'. apply wv_inj in H. subst. reflexivity.
    + exfalso. pose proof (embU_lvl m u1') as Hl. rewrite <- H in Hl. cbn in Hl. lia.
    + exfalso. pose proof (embU_lvl m u1) as Hl. rewrite H in Hl. cbn in Hl. lia.
    + f_equal. apply IH. exact H.
Qed.

Lemma embU_surj m v : lvl v <= m -> exists u, v = embU m u.
Proof.
  induction m as [|m IH]; destruct v as [M [σ x]]; cbn; intro Hl.
  - assert (M = 0) by lia. subst M. destruct x. exists (existT _ σ tt). reflexivity.
  - destruct (Nat.eq_dec M (S m)) as [->|Hne].
    + exists (inl (existT (fun σ0 => Vsk (S m) σ0) σ x)). reflexivity.
    + destruct IH as [u Hu]; [cbn; lia|].
      exists (inr u). cbn. exact Hu.
Qed.

Lemma emb_inj m σ (x y : Vsk (S m) σ) : emb m σ x = emb m σ y -> x = y.
Proof. destruct σ; cbn; [apply wv_inj | apply embU_inj | apply wv_inj]. Qed.

Lemma emb_lvl_top m σ (x : Vsk (S m) σ) : σ <> sL -> lvl (emb m σ x) = S m.
Proof. destruct σ; cbn; intro H; [reflexivity | contradiction | reflexivity]. Qed.

(* ================= basic lemmas on rel ================= *)

Lemma relUp_low i m (u : Ul m) w : m < i -> relUp i m u w.
Proof.
  induction m as [|m IH]; cbn; intro H; [exact Logic.I|].
  destruct u as [[σ x]|u']; cbn.
  - destruct σ; cbn; [left; lia | apply IH; lia | left; lia].
  - apply IH. lia.
Qed.

Lemma rel_low i v w : lvl v <= i -> rel i v w.
Proof.
  destruct v as [M [σ x]]; cbn; intro H. destruct M as [|m]; [exact Logic.I|].
  destruct σ; cbn; [left; lia | apply relUp_low; lia | left; lia].
Qed.

Lemma relUp_embU i m (u : Ul m) w : relUp i m u w <-> rel i (embU m u) w.
Proof.
  induction m as [|m IH]; cbn.
  - destruct u as [σ []]. cbn. tauto.
  - destruct u as [[σ x]|u']; cbn; [tauto | apply IH].
Qed.

Lemma rel_emb i m σ (x : Vsk (S m) σ) w : rel i (emb m σ x) w <-> relNew i m (relUp i m) σ x w.
Proof. destruct σ; cbn; [tauto | symmetry; apply relUp_embU | tauto]. Qed.

Lemma rel_code i m (c c' : Vsk (S m) sU) :
  rel i (wv (S m) sU c) (wv (S m) sU c') <-> (S m <= i \/ (m = i -> projT1 c = projT1 c')).
Proof.
  cbn. split.
  - intros [H|H]; [left; exact H | right; intro E; exact (H c' eq_refl E)].
  - intros [H|H]; [left; exact H | right; intros c'' Ec E]. apply wv_inj in Ec. subst c''. exact (H E).
Qed.

Lemma rel_arrow i m d s d' s' (x : Vsk (S m) (sA d s)) (x' : Vsk (S m) (sA d' s')) :
  rel i (wv (S m) (sA d s) x) (wv (S m) (sA d' s') x') <->
  (S m <= i \/ forall y y', fst x y -> fst x' y' -> rel i (emb m d y) (emb m d' y') ->
                            rel i (emb m s (snd x y)) (emb m s' (snd x' y'))).
Proof.
  cbn [rel]. cbn. split.
  - intros [H|H]; [left; exact H | right]. intros y y' Hy Hy' Hr.
    apply rel_emb. apply (H d' s' x' eq_refl y y' Hy Hy'). apply rel_emb. exact Hr.
  - intros [H|H]; [left; exact H | right]. intros d'' s'' x'' E y y' Hy Hy' Hr.
    pose proof (wv_skel _ _ _ _ _ E) as Es. injection Es as -> ->. apply wv_inj in E. subst x''.
    apply rel_emb. apply (H y y' Hy Hy'). apply rel_emb. exact Hr.
Qed.

Lemma rel_lvl_ne i v w : lvl v <> lvl w -> (forall m (u : Vsk (S m) sL), v <> wv (S m) sL u) -> rel i v w.
Proof.
  destruct v as [M [σ x]]; cbn; intros H Hj. destruct M as [|m]; [exact Logic.I|].
  destruct σ; cbn.
  - right. intros c' E. subst w. cbn in H. contradiction.
  - exfalso. exact (Hj m x eq_refl).
  - right. intros d' s' x' E. subst w. cbn in H. contradiction.
Qed.

(* ================= generic facts ================= *)

Lemma CR_ext (P Q : tm -> Prop) : (forall t, P t <-> Q t) -> CR P -> CR Q.
Proof.
  intros H [H1 H2 H3]. split.
  - intros t Ht. apply H1, H, Ht.
  - intros t u Ht Hs. apply H. eapply H2; [apply H, Ht | exact Hs].
  - intros t Hn Hu. apply H. apply H3; [exact Hn|]. intros u Hs. apply H, Hu, Hs.
Qed.

Lemma PiReal_ext X Y t f g : (forall a, wcar X a -> f a = g a) ->
  PiReal WV X Y t f -> PiReal WV X Y t g.
Proof. intros H Hf a b A' B' Ha Hb HA HB. rewrite <- (H a Ha). apply Hf; auto. Qed.

Lemma SN_App_inv3 (A B a c : tm) : SN (App A B a c) -> SN a.
Proof.
  intro H. remember (App A B a c) as u eqn:E. revert A B a c E.
  induction H as [u _ IH]; intros A B a c ->. constructor; intros a' Hs.
  eapply IH; [apply st_app3; exact Hs | reflexivity].
Qed.

Lemma PiReal_CR X Y f : Sat WV X -> (forall a, wcar X a -> Sat WV (Y a) /\ wcar (Y a) (f a)) ->
  CR (fun t => PiReal WV X Y t f).
Proof.
  intros HX HY. split.
  - intros t Ht. destruct HX as [[a Ha] HXc]. destruct (HY a Ha) as [[_ HYc] Hfa].
    apply (SN_App_inv3 (Srt WStar) (Srt WStar) t (Var 0)).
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

Definition xtr {T : Type} {P : T -> Prop} (H : exists x, P x) : T :=
  proj1_sig (constructive_indefinite_description _ H).
Lemma xtr_spec {T : Type} {P : T -> Prop} (H : exists x, P x) : P (xtr H).
Proof. exact (proj2_sig (constructive_indefinite_description _ H)). Qed.

(* ================= decode ================= *)

Lemma embAt_inj M σ (x y : Vsk M σ) : embAt M σ x = embAt M σ y -> x = y.
Proof. destruct M as [|m]; cbn; [apply wv_inj | apply emb_inj]. Qed.

Lemma decode_rlz M c t x : wrlz (decode M c) t (embAt M (projT1 c) x) <-> cpred c x /\ crlz c t x.
Proof.
  cbn. split.
  - intros [x' [E [H1 H2]]]. apply embAt_inj in E. subst x'. auto.
  - intros [H1 H2]. exists x. auto.
Qed.

(* ================= propositions (level 0) ================= *)

Definition pcode (C : tm -> Prop) : CodeT (Vsk 0) :=
  existT (fun σ => ((Vsk 0 σ -> Prop) * (tm -> Vsk 0 σ -> Prop))%type) sU
         ((fun _ => True), (fun t _ => C t)).
Definition deg (C : tm -> Prop) : L := decode 0 (pcode C).

Lemma deg_car C v : wcar (deg C) v <-> v = vprf.
Proof.
  cbn. split; [intros [[] [-> _]]; reflexivity | intros ->; exists tt; split; [reflexivity | exact Logic.I]].
Qed.

Lemma deg_rlz C t v : wrlz (deg C) t v <-> v = vprf /\ C t.
Proof.
  cbn. split; [intros [[] [-> [_ H]]]; auto | intros [-> H]; exists tt; auto].
Qed.

Lemma Sat_deg C : CR C -> Sat WV (deg C).
Proof.
  intro HC. split; [exists vprf; apply deg_car; reflexivity|].
  intros a Ha. apply deg_car in Ha. subst a. apply (CR_ext C); [|exact HC].
  intro t. rewrite deg_rlz. tauto.
Qed.

Definition Preal (X : L) (Y : WV -> L) : tm -> Prop := fun t => PiReal WV X Y t (fun _ => vprf).

(* ================= levels of Lambda-sets ================= *)

Definition tagOf (X : L) : nat :=
  epsilon (inhabits 0) (fun i => exists σ (x : Vsk i σ), wcar X (wv i σ x)).
Definition pick (X : L) : WV := epsilon (inhabits vdum) (wcar X).
Definition tagY (X : L) (Y : WV -> L) : nat := tagOf (Y (pick X)).

Lemma pick_spec X : (exists a, wcar X a) -> wcar X (pick X).
Proof. intro H. exact (epsilon_spec (inhabits vdum) (wcar X) H). Qed.

Lemma tagOf_spec X i : (exists a, wcar X a) -> (forall a, wcar X a -> lvl a = i) -> tagOf X = i.
Proof.
  intros [a Ha] Hl.
  assert (Hex : exists j σ (x : Vsk j σ), wcar X (wv j σ x)).
  { destruct a as [j [σ x]]. exists j, σ, x. exact Ha. }
  destruct (epsilon_spec (inhabits 0) _ Hex) as [σ [x Hx]]. unfold tagOf.
  exact (Hl _ Hx).
Qed.

(* ================= products at level S m ================= *)

Section ProdAt.
Variable m : nat.
Variables (X : L) (Y : WV -> L).

Definition dX : Sk := if Nat.eq_dec (tagOf X) (S m) then skelOf (S m) X else sL.
Definition sY : Sk := if Nat.eq_dec (tagY X Y) (S m) then skelOf (S m) (Y (pick X)) else sL.
Definition PX (y : Vsk (S m) dX) : Prop := wcar X (emb m dX y).
Definition PtyA : Type := Vsk (S m) (sA dX sY).

Definition rawOf (w : WV) : Vsk (S m) sY :=
  match dec (exists z, w = emb m sY z) with
  | left H => xtr H
  | right _ => dflt m sY
  end.
Definition appRaw (x : PtyA) (a : WV) : WV :=
  match dec (exists y, a = emb m dX y) with
  | left H => emb m sY (snd x (xtr H))
  | right _ => vdum
  end.
Definition Pprod (x : PtyA) : Prop :=
  fst x = PX /\ (forall y, PX y -> wcar (Y (emb m dX y)) (emb m sY (snd x y))) /\
  (forall i, rel i (wv (S m) (sA dX sY) x) (wv (S m) (sA dX sY) x)).
Definition Rprod (t : tm) (x : PtyA) : Prop := PiReal WV X Y t (appRaw x).
Definition pcodeA : CodeT (Vsk (S m)) :=
  existT (fun σ => ((Vsk (S m) σ -> Prop) * (tm -> Vsk (S m) σ -> Prop))%type) (sA dX sY) (Pprod, Rprod).
Definition PiAt : L := decode (S m) pcodeA.
Definition lamAt (F : WV -> WV) : WV :=
  wv (S m) (sA dX sY) (PX, fun y => rawOf (F (emb m dX y))).
Definition appAt (b a : WV) : WV :=
  match dec (exists x : PtyA, b = wv (S m) (sA dX sY) x) with
  | left H => appRaw (xtr H) a
  | right _ => vdum
  end.

Lemma rawOf_emb z : rawOf (emb m sY z) = z.
Proof.
  unfold rawOf. destruct (dec _) as [H|H]; [|exfalso; apply H; exists z; reflexivity].
  pose proof (xtr_spec H) as E. cbn in E. symmetry. exact (emb_inj _ _ _ _ E).
Qed.

Lemma appRaw_emb x y : appRaw x (emb m dX y) = emb m sY (snd x y).
Proof.
  unfold appRaw. destruct (dec _) as [H|H]; [|exfalso; apply H; exists y; reflexivity].
  assert (E : emb m dX y = emb m dX (xtr H)) by exact (xtr_spec H).
  apply emb_inj in E. rewrite <- E. reflexivity.
Qed.

Lemma appAt_wv x a : appAt (wv (S m) (sA dX sY) x) a = appRaw x a.
Proof.
  unfold appAt. destruct (dec _) as [H|H]; [|exfalso; apply H; exists x; reflexivity].
  assert (E : wv (S m) (sA dX sY) x = wv (S m) (sA dX sY) (xtr H)) by exact (xtr_spec H).
  apply wv_inj in E. rewrite <- E. reflexivity.
Qed.

Lemma PiAt_car v : wcar PiAt v <-> exists x, v = wv (S m) (sA dX sY) x /\ Pprod x.
Proof. reflexivity. Qed.

Lemma PiAt_rlz t x : wrlz PiAt t (wv (S m) (sA dX sY) x) <-> Pprod x /\ Rprod t x.
Proof. exact (decode_rlz (S m) pcodeA t x). Qed.

End ProdAt.

(* ================= generated Lambda-sets, level by level ================= *)

Definition canonical (M : nat) (c : CodeT (Vsk M)) : Prop := canon M (decode M c) = c.

(* the universe of level-m Lambda-sets, as a level-(S m) Lambda-set: canonical codes *)
Definition univset (m : nat) (Low : nat -> L -> Prop) : L :=
  decode (S m) (existT (fun σ => ((Vsk (S m) σ -> Prop) * (tm -> Vsk (S m) σ -> Prop))%type) sU
    ((fun c => Low m (decode m c) /\ canonical m c), (fun t _ => SN t))).

Definition congL (i k : nat) (Z Z' : L) : Prop := k = i -> skelOf k Z = skelOf k Z'.

Inductive GenAt (m : nat) (Low : nat -> L -> Prop) : L -> Prop :=
| ga_univ : GenAt m Low (univset m Low)
| ga_prod : forall X Y,
    tagOf X <= S m -> 1 <= tagY X Y <= S m -> Nat.max (tagOf X) (tagY X Y) = S m ->
    (tagOf X = S m -> GenAt m Low X) -> (tagOf X <= m -> Low (tagOf X) X) ->
    (forall a, wcar X a -> tagY X Y = S m -> GenAt m Low (Y a)) ->
    (forall a, wcar X a -> tagY X Y <= m -> Low (tagY X Y) (Y a)) ->
    (forall i a a', wcar X a -> wcar X a' -> rel i a a' -> congL i (tagY X Y) (Y a) (Y a')) ->
    GenAt m Low (PiAt m X Y).

Fixpoint GSUpTo (m : nat) : nat -> L -> Prop :=
  match m with
  | 0 => fun j Z => j = 0 /\ exists C, CR C /\ Z = deg C
  | S m' => fun j Z => (j <= m' /\ GSUpTo m' j Z) \/ (j = S m' /\ GenAt m' (GSUpTo m') Z)
  end.

Definition GS (M : nat) (Z : L) : Prop := GSUpTo M M Z.

Lemma GSUpTo_GS m j Z : j <= m -> (GSUpTo m j Z <-> GS j Z).
Proof.
  induction m as [|m IH]; intro Hj.
  - assert (j = 0) by lia. subst. reflexivity.
  - destruct (Nat.eq_dec j (S m)) as [->|Hne]; [reflexivity|].
    cbn. rewrite <- (IH ltac:(lia)). split; [intros [[_ H]|[E _]]; [exact H | lia] | intro H; left; split; [lia | exact H]].
Qed.

Lemma GS_S m Z : GS (S m) Z <-> GenAt m (GSUpTo m) Z.
Proof. unfold GS; cbn. split; [intros [[H _]|[_ H]]; [lia | exact H] | intro H; right; auto]. Qed.

Lemma GS_0 Z : GS 0 Z <-> exists C, CR C /\ Z = deg C.
Proof. unfold GS; cbn. tauto. Qed.

(* ================= shapes of generated sets ================= *)

Lemma GS_code M Z : GS M Z -> exists c : CodeT (Vsk M), Z = decode M c /\ projT1 c <> sL.
Proof.
  destruct M as [|m].
  - intros H. apply GS_0 in H. destruct H as [C [_ ->]]. exists (pcode C). split; [reflexivity | discriminate].
  - intro H. apply GS_S in H. destruct H.
    + eexists. split; [reflexivity | cbn; discriminate].
    + eexists. split; [reflexivity | cbn; discriminate].
Qed.

Lemma canon_spec M Z : (exists c, decode M c = Z) -> decode M (canon M Z) = Z.
Proof. intro H. exact (epsilon_spec (inhabits (dcode M)) (fun c => decode M c = Z) H). Qed.

Lemma canon_canonical M Z : (exists c, decode M c = Z) -> canonical M (canon M Z).
Proof. intro H. unfold canonical. rewrite (canon_spec M Z H). reflexivity. Qed.

Definition c0 (m : nat) : CodeT (Vsk m) := canon m (epsilon (inhabits (LDummy WV)) (GS m)).

Lemma GS_inhabited m : exists Z, GS m Z.
Proof.
  destruct m as [|m].
  - exists (deg (@SN wsort)). apply GS_0. exists (@SN wsort). split; [exact CR_SN | reflexivity].
  - exists (univset m (GSUpTo m)). apply GS_S. constructor.
Qed.

Lemma c0_spec m : GS m (decode m (c0 m)) /\ canonical m (c0 m).
Proof.
  pose proof (epsilon_spec (inhabits (LDummy WV)) (GS m) (GS_inhabited m)) as HZ.
  set (Z := epsilon (inhabits (LDummy WV)) (GS m)) in *.
  destruct (GS_code m Z HZ) as [c [Ec _]].
  assert (Hc : exists c, decode m c = Z) by (exists c; symmetry; exact Ec).
  unfold c0. fold Z. rewrite (canon_spec m Z Hc). split; [exact HZ | exact (canon_canonical m Z Hc)].
Qed.

Lemma univset_car m v : wcar (univset m (GSUpTo m)) v <->
  exists c : Vsk (S m) sU, v = wv (S m) sU c /\ GS m (decode m c) /\ canonical m c.
Proof.
  cbn. split; intros [c [E [H1 H2]]]; exists c; (split; [exact E | split; [|exact H2]]).
  - apply (GSUpTo_GS m m); [lia | exact H1].
  - apply (GSUpTo_GS m m); [lia | exact H1].
Qed.

Lemma univset_rlz m t v : wcar (univset m (GSUpTo m)) v -> (wrlz (univset m (GSUpTo m)) t v <-> SN t).
Proof.
  intros [c [-> Hc]]. cbn. split; [intros [c' [E [_ H]]]; exact H | intro H; exists c; auto].
Qed.

(* ================= canonical points ================= *)

Inductive CPt : L -> WV -> Prop :=
| cp_prop : forall C, CPt (deg C) vprf
| cp_univ : forall m, CPt (univset m (GSUpTo m)) (wv (S m) sU (c0 m))
| cp_prod : forall m X Y (p : WV -> WV),
    (forall a, wcar X a -> CPt (Y a) (p a)) ->
    (forall y, PX m X y -> exists z, p (emb m (dX m X) y) = emb m (sY m X Y) z) ->
    CPt (PiAt m X Y) (lamAt m X Y p).

Lemma rel_to_vprf i m σ (x : Vsk (S m) σ) : σ <> sL -> rel i (wv (S m) σ x) vprf.
Proof.
  intro H. apply rel_lvl_ne; [cbn; discriminate|].
  intros m' u E. pose proof (wv_lvl _ _ _ _ _ _ E) as El. injection El as <-.
  pose proof (wv_skel _ _ _ _ _ E). contradiction.
Qed.

(* any two canonical points are related, at every index *)
Lemma cp_rel Z p : CPt Z p -> forall Z' p', CPt Z' p' -> forall i, rel i p p'.
Proof.
  induction 1 as [C|m|m X Y p Hp IH Hsh]; intros Z' p' H' i.
  - exact Logic.I.
  - destruct H' as [C'|m'|m' X' Y' p' Hp' Hsh'].
    + apply rel_to_vprf. discriminate.
    + destruct (Nat.eq_dec m m') as [<-|Hne].
      * apply rel_code. right. intros _. reflexivity.
      * apply rel_lvl_ne; [cbn; congruence|].
        intros m'' u E.
        pose proof (wv_lvl _ _ _ _ _ _ E) as El. injection El as <-.
        pose proof (wv_skel _ _ _ _ _ E). discriminate.
    + cbn. right. intros c' E. exfalso.
      pose proof (wv_lvl _ _ _ _ _ _ E) as El. injection El as <-.
      pose proof (wv_skel _ _ _ _ _ E). discriminate.
  - destruct H' as [C'|m'|m' X' Y' p' Hp' Hsh'].
    + apply rel_to_vprf. discriminate.
    + cbn. right. intros d' s' x' E. exfalso.
      pose proof (wv_lvl _ _ _ _ _ _ E) as El. injection El as <-.
      pose proof (wv_skel _ _ _ _ _ E). discriminate.
    + destruct (Nat.eq_dec m m') as [<-|Hne].
      * unfold lamAt. apply rel_arrow. right. cbn. intros y y' Hy Hy' _.
        destruct (Hsh y Hy) as [z Hz]. destruct (Hsh' y' Hy') as [z' Hz'].
        rewrite Hz, rawOf_emb, Hz', rawOf_emb. rewrite <- Hz, <- Hz'.
        apply (IH (emb m (dX m X) y) Hy _ _ (Hp' _ Hy')).
      * apply rel_lvl_ne; [cbn; congruence|].
        intros m'' u E. pose proof (wv_lvl _ _ _ _ _ _ E) as El. injection El as <-.
        pose proof (wv_skel _ _ _ _ _ E). discriminate.
Qed.

Lemma cp_car Z p : CPt Z p -> wcar Z p.
Proof.
  intro H. pose proof H as H0. induction H as [C|m|m X Y p Hp IH Hsh].
  - apply deg_car. reflexivity.
  - apply univset_car. exists (c0 m). split; [reflexivity | exact (c0_spec m)].
  - apply PiAt_car. eexists. split; [reflexivity|]. split; [reflexivity|]. split.
    + intros y Hy. cbn. destruct (Hsh y Hy) as [z Hz]. rewrite Hz, rawOf_emb, <- Hz.
      exact (IH _ Hy (Hp _ Hy)).
    + intro i. exact (cp_rel _ _ H0 _ _ H0 i).
Qed.

Definition ptOf (Z : L) : WV := epsilon (inhabits vdum) (CPt Z).
Lemma ptOf_spec Z : (exists p, CPt Z p) -> CPt Z (ptOf Z).
Proof. intro H. exact (epsilon_spec (inhabits vdum) (CPt Z) H). Qed.

(* ================= the invariant of generated sets ================= *)

Record Good (M : nat) (Z : L) : Prop := {
  g_code : exists c : CodeT (Vsk M), Z = decode M c /\ projT1 c <> sL;
  g_pt : exists p, CPt Z p;
  g_sat : Sat WV Z;
  g_refl : forall a, wcar Z a -> forall i, rel i a a }.

Lemma embAt_lvl M σ (x : Vsk M σ) : σ <> sL -> lvl (embAt M σ x) = M.
Proof. destruct M as [|m]; cbn; [reflexivity | apply emb_lvl_top]. Qed.

Lemma good_ne M Z : Good M Z -> exists a, wcar Z a.
Proof. intros [_ [p Hp] _ _]. exists p. exact (cp_car _ _ Hp). Qed.

Lemma good_lvl M Z : Good M Z -> forall a, wcar Z a -> lvl a = M.
Proof.
  intros [[c [-> Hc]] _ _ _] a [x [-> _]]. exact (embAt_lvl M _ x Hc).
Qed.

Lemma good_tag M Z : Good M Z -> tagOf Z = M.
Proof. intro H. exact (tagOf_spec Z M (good_ne M Z H) (good_lvl M Z H)). Qed.

(* the canonical code of a good set has the defining skeleton *)
Lemma good_canon M Z : Good M Z ->
  decode M (canon M Z) = Z /\ projT1 (canon M Z) <> sL /\
  forall a, wcar Z a -> exists x, a = embAt M (skelOf M Z) x /\ cpred (canon M Z) x.
Proof.
  intro H. destruct (g_code M Z H) as [c [Ec Hc]].
  assert (Hcan : decode M (canon M Z) = Z) by (apply canon_spec; exists c; symmetry; exact Ec).
  assert (Hsk : projT1 (canon M Z) <> sL).
  { destruct (good_ne M Z H) as [a0 Ha0].
    pose proof (good_lvl M Z H a0 Ha0) as Hl.
    pose proof Ha0 as Ha1. rewrite <- Hcan in Ha1. revert Ha1.
    destruct (canon M Z) as [σ PR]. cbn. intros Ha1 E. subst σ.
    destruct Ha1 as [x [Ex _]]. subst a0.
    destruct M as [|m]; cbn in Hl.
    - rewrite Ec in Ha0. destruct Ha0 as [x0 [Ex0 _]]. cbn in Ex0.
      pose proof (wv_skel _ _ _ _ _ Ex0) as Es. apply Hc. symmetry. exact Es.
    - pose proof (embU_lvl m x). lia. }
  split; [exact Hcan|]. split; [exact Hsk|].
  intros a Ha. rewrite <- Hcan in Ha. destruct Ha as [x [Ex Hx]]. exists x. auto.
Qed.

Lemma good_0 Z : GS 0 Z -> Good 0 Z.
Proof.
  intro H. apply GS_0 in H. destruct H as [C [HC ->]]. split.
  - exists (pcode C). split; [reflexivity | discriminate].
  - exists vprf. constructor.
  - exact (Sat_deg C HC).
  - intros a Ha i. apply deg_car in Ha. subst a. exact Logic.I.
Qed.

Lemma good_univ m : Good (S m) (univset m (GSUpTo m)).
Proof.
  split.
  - eexists. split; [reflexivity | cbn; discriminate].
  - eexists. apply cp_univ.
  - split; [exists (wv (S m) sU (c0 m)); exact (cp_car _ _ (cp_univ m))|].
    intros a Ha. apply (CR_ext (@SN wsort)); [|exact CR_SN].
    intro t. symmetry. exact (univset_rlz m t a Ha).
  - intros a Ha i. apply univset_car in Ha. destruct Ha as [c [-> _]].
    apply rel_code. right. intros _. reflexivity.
Qed.

Lemma good_skel_car M Z : Good M Z -> forall a, wcar Z a -> exists x, a = embAt M (skelOf M Z) x.
Proof.
  intros H a Ha. destruct (good_canon M Z H) as [_ [_ H3]]. destruct (H3 a Ha) as [x [Ex _]].
  exists x. exact Ex.
Qed.

Lemma good_skel_ne M Z : Good M Z -> skelOf M Z <> sL.
Proof. intro H. exact (proj1 (proj2 (good_canon M Z H))). Qed.

Section ProdShapes.
Variables (m : nat) (X : L) (Y : WV -> L).
Hypothesis HtX : tagOf X <= S m.
Hypothesis HtY : 1 <= tagY X Y <= S m.
Hypothesis HgX : Good (tagOf X) X.
Hypothesis HgY : forall a, wcar X a -> Good (tagY X Y) (Y a).
Hypothesis Hc : forall i a a', wcar X a -> wcar X a' -> rel i a a' -> congL i (tagY X Y) (Y a) (Y a').

Lemma dom_shape a : wcar X a -> exists y, a = emb m (dX m X) y.
Proof.
  intro Ha. unfold dX. destruct (Nat.eq_dec (tagOf X) (S m)) as [E|E].
  - rewrite E in HgX. destruct (good_skel_car (S m) X HgX a Ha) as [x ->]. exists x. reflexivity.
  - pose proof (good_lvl _ _ HgX a Ha) as Hl.
    destruct (embU_surj m a ltac:(lia)) as [u ->]. exists u. reflexivity.
Qed.

Lemma cod_skel a : wcar X a -> tagY X Y = S m -> skelOf (S m) (Y a) = skelOf (S m) (Y (pick X)).
Proof.
  intros Ha E.
  assert (Hp : wcar X (pick X)) by (apply pick_spec; exact (good_ne _ _ HgX)).
  assert (Hr : rel (S m) a (pick X)) by (apply rel_low; rewrite (good_lvl _ _ HgX a Ha); exact HtX).
  pose proof (Hc (S m) a (pick X) Ha Hp Hr) as H. unfold congL in H. rewrite E in H. exact (H eq_refl).
Qed.

Lemma cod_shape a w : wcar X a -> wcar (Y a) w -> exists z, w = emb m (sY m X Y) z.
Proof.
  intros Ha Hw. unfold sY. destruct (Nat.eq_dec (tagY X Y) (S m)) as [E|E].
  - pose proof (HgY a Ha) as G. rewrite E in G. rewrite <- (cod_skel a Ha E).
    destruct (good_skel_car (S m) (Y a) G w Hw) as [x ->]. exists x. reflexivity.
  - pose proof (good_lvl _ _ (HgY a Ha) w Hw) as Hl.
    destruct (embU_surj m w ltac:(lia)) as [u ->]. exists u. reflexivity.
Qed.

Lemma prod_pt : CPt (PiAt m X Y) (lamAt m X Y (fun a => ptOf (Y a))).
Proof.
  apply cp_prod.
  - intros a Ha. apply ptOf_spec. exact (g_pt _ _ (HgY a Ha)).
  - intros y Hy. apply (cod_shape _ _ Hy). apply cp_car. apply ptOf_spec. exact (g_pt _ _ (HgY _ Hy)).
Qed.

Lemma good_prod : Good (S m) (PiAt m X Y).
Proof.
  split.
  - eexists. split; [reflexivity | cbn; discriminate].
  - eexists. exact prod_pt.
  - split; [eexists; exact (cp_car _ _ prod_pt)|].
    intros b Hb. destruct (proj1 (PiAt_car _ _ _ _) Hb) as [x [-> Hx]].
    apply (CR_ext (fun t => PiReal WV X Y t (appRaw m X Y x))).
    + intro t. cbv beta. rewrite PiAt_rlz. unfold Rprod. tauto.
    + apply PiReal_CR; [exact (g_sat _ _ HgX)|]. intros a Ha.
      split; [exact (g_sat _ _ (HgY a Ha))|].
      destruct (dom_shape a Ha) as [y ->]. rewrite appRaw_emb.
      destruct Hx as [_ [Hf _]]. exact (Hf y Ha).
  - intros b Hb i. destruct (proj1 (PiAt_car _ _ _ _) Hb) as [x [-> [_ [_ Hr]]]]. exact (Hr i).
Qed.

End ProdShapes.

Theorem GS_good M : forall Z, GS M Z -> Good M Z.
Proof.
  induction M as [M IHM] using lt_wf_ind. intros Z HZ.
  destruct M as [|m]; [exact (good_0 Z HZ)|].
  apply GS_S in HZ.
  induction HZ as [|X Y HXl HYl Hm HXg IHX HXlow HYg IHY HYlow Hc].
  - apply good_univ.
  - apply good_prod; try assumption.
    + destruct (Nat.eq_dec (tagOf X) (S m)) as [E|E].
      * rewrite E. exact (IHX E).
      * apply IHM; [lia|]. apply (GSUpTo_GS m); [lia|]. apply HXlow. lia.
    + intros a Ha. destruct (Nat.eq_dec (tagY X Y) (S m)) as [E|E].
      * rewrite E. exact (IHY a Ha E).
      * apply IHM; [lia|]. apply (GSUpTo_GS m); [lia|]. apply HYlow; [exact Ha | lia].
Qed.

(* ================= the laws of PiAt / lamAt / appAt ================= *)

Definition PCar (X : L) (Y : WV -> L) (F : WV -> WV) := forall a, wcar X a -> wcar (Y a) (F a).
Definition PComp (X : L) (F : WV -> WV) :=
  forall i a a', wcar X a -> wcar X a' -> rel i a a' -> rel i (F a) (F a').

Lemma emb_lvl_le m σ (x : Vsk (S m) σ) : lvl (emb m σ x) <= S m.
Proof. destruct σ; cbn; [lia | pose proof (embU_lvl m x); lia | lia]. Qed.

Section ProdLaws.
Variables (m : nat) (X : L) (Y : WV -> L).
Hypothesis Hdom : forall a, wcar X a -> exists y, a = emb m (dX m X) y.
Hypothesis Hcod : forall a, wcar X a -> forall w, wcar (Y a) w -> exists z, w = emb m (sY m X Y) z.

Lemma lam_fib F y : PCar X Y F -> PX m X y ->
  emb m (sY m X Y) (rawOf m X Y (F (emb m (dX m X) y))) = F (emb m (dX m X) y).
Proof.
  intros HF Hy. destruct (Hcod _ Hy _ (HF _ Hy)) as [z Hz]. rewrite Hz, rawOf_emb. reflexivity.
Qed.

Lemma lam_in F : PCar X Y F -> PComp X F -> wcar (PiAt m X Y) (lamAt m X Y F).
Proof.
  intros HF HC. apply PiAt_car. eexists. split; [reflexivity|]. split; [reflexivity|]. split.
  - intros y Hy. cbn. rewrite (lam_fib F y HF Hy). exact (HF _ Hy).
  - intro i. apply rel_arrow. right. cbn. intros y y' Hy Hy' Hr.
    rewrite (lam_fib F y HF Hy), (lam_fib F y' HF Hy'). exact (HC i _ _ Hy Hy' Hr).
Qed.

Lemma beta_law F a : PCar X Y F -> wcar X a -> appAt m X Y (lamAt m X Y F) a = F a.
Proof.
  intros HF Ha. destruct (Hdom a Ha) as [y ->]. unfold lamAt. rewrite appAt_wv, appRaw_emb.
  cbn. exact (lam_fib F y HF Ha).
Qed.

Lemma app_car b : wcar (PiAt m X Y) b -> PCar X Y (appAt m X Y b).
Proof.
  intros Hb a Ha. destruct (proj1 (PiAt_car _ _ _ _) Hb) as [x [-> [_ [Hf _]]]].
  destruct (Hdom a Ha) as [y ->]. rewrite appAt_wv, appRaw_emb. exact (Hf y Ha).
Qed.

Lemma app_comp b : wcar (PiAt m X Y) b -> PComp X (appAt m X Y b).
Proof.
  intros Hb i a a' Ha Ha' Hr. destruct (proj1 (PiAt_car _ _ _ _) Hb) as [x [-> [Hfst [_ Hrr]]]].
  destruct (Hdom a Ha) as [y ->]. destruct (Hdom a' Ha') as [y' ->].
  rewrite !appAt_wv, !appRaw_emb.
  destruct (proj1 (rel_arrow _ _ _ _ _ _ x x) (Hrr i)) as [Hle|H].
  - apply rel_low. eapply Nat.le_trans; [apply emb_lvl_le | exact Hle].
  - apply H; [rewrite Hfst; exact Ha | rewrite Hfst; exact Ha' | exact Hr].
Qed.

Lemma lam_rlz F t : PCar X Y F -> PComp X F -> PiReal WV X Y t F ->
  wrlz (PiAt m X Y) t (lamAt m X Y F).
Proof.
  intros HF HC HR. pose proof (lam_in F HF HC) as Hin.
  destruct (proj1 (PiAt_car _ _ _ _) Hin) as [x [Ex Hx]]. rewrite Ex. apply PiAt_rlz. split; [exact Hx|].
  unfold Rprod. apply (PiReal_ext X Y t F); [|exact HR]. intros a Ha.
  rewrite <- (appAt_wv m X Y x a), <- Ex. symmetry. exact (beta_law F a HF Ha).
Qed.

Lemma app_rlz b t : wcar (PiAt m X Y) b -> wrlz (PiAt m X Y) t b -> PiReal WV X Y t (appAt m X Y b).
Proof.
  intros Hb Ht. destruct (proj1 (PiAt_car _ _ _ _) Hb) as [x [-> Hx]].
  apply PiAt_rlz in Ht. destruct Ht as [_ Ht]. unfold Rprod in Ht.
  apply (PiReal_ext X Y t (appRaw m X Y x)); [|exact Ht]. intros a _. symmetry. apply appAt_wv.
Qed.

End ProdLaws.

(* ================= the model's data ================= *)

Definition WUp (s : wsort) (Z : L) : Prop := GS (wlev s) Z.
Definition WDown (s : wsort) : L := univset (wlev s) (GSUpTo (wlev s)).
Definition Wcong (i : nat) (s : wsort) (Z Z' : L) : Prop :=
  match s with WStar => True | WBox n => congL i (S n) Z Z' end.
Definition Weqv (i : nat) (s : wsort) (a a' : WV) : Prop := rel i a a'.

Definition PiW (X : L) (Y : WV -> L) : L :=
  match tagY X Y with
  | 0 => deg (Preal X Y)
  | S _ => match Nat.max (tagOf X) (tagY X Y) with 0 => LDummy WV | S m => PiAt m X Y end
  end.
Definition lamW (X : L) (Y : WV -> L) (F : WV -> WV) : WV :=
  match tagY X Y with
  | 0 => vprf
  | S _ => match Nat.max (tagOf X) (tagY X Y) with 0 => vdum | S m => lamAt m X Y F end
  end.
Definition appW (X : L) (Y : WV -> L) (b a : WV) : WV :=
  match tagY X Y with
  | 0 => vprf
  | S _ => match Nat.max (tagOf X) (tagY X Y) with 0 => vdum | S m => appAt m X Y b a end
  end.

Lemma compW0 X Y : tagY X Y = 0 ->
  PiW X Y = deg (Preal X Y) /\ (forall F, lamW X Y F = vprf) /\ (forall b a, appW X Y b a = vprf).
Proof. intro H. unfold PiW, lamW, appW. rewrite H. auto. Qed.

Lemma compWS X Y k m : tagY X Y = S k -> Nat.max (tagOf X) (S k) = S m ->
  PiW X Y = PiAt m X Y /\ (forall F, lamW X Y F = lamAt m X Y F) /\
  (forall b a, appW X Y b a = appAt m X Y b a).
Proof. intros H Hm. unfold PiW, lamW, appW. rewrite H, Hm. auto. Qed.

Local Abbreviation Adm' := (@Adm wsort nat WV WUp Wcong Weqv).
Local Abbreviation Admissible' := (@Admissible wsort wrl nat WV WUp Wcong Weqv).
Local Abbreviation PiCar' := (@PiCar wsort nat WV WUp Weqv).

Lemma WUp_good s Z : WUp s Z -> Good (wlev s) Z.
Proof. apply GS_good. Qed.

Lemma Adm_tags s1 s2 X Y : Adm' s1 s2 X Y -> tagOf X = wlev s1 /\ tagY X Y = wlev s2.
Proof.
  intros [HX [HY _]]. pose proof (WUp_good _ _ HX) as GX. split; [exact (good_tag _ _ GX)|].
  unfold tagY. apply good_tag. apply (WUp_good s2). apply HY. apply pick_spec. exact (good_ne _ _ GX).
Qed.

Lemma geqv_rel i a a' : geqv nat WV WUp Weqv i a a' -> rel i a a'.
Proof. intros [s [Z [Z' [_ [_ [_ [_ H]]]]]]]. exact H. Qed.

Lemma rel_geqv i s Z Z' a a' : WUp s Z -> WUp s Z' -> wcar Z a -> wcar Z' a' -> rel i a a' ->
  geqv nat WV WUp Weqv i a a'.
Proof. intros. exists s, Z, Z'. auto. Qed.

(* what typed_SN asks of (PiD, lamD, appU) at an admissible pair *)
Definition ProdOKW (X : L) (Y : WV -> L) :=
  (forall F, PiCar' X Y F -> wcar (PiW X Y) (lamW X Y F)) /\
  (forall F a, PiCar' X Y F -> wcar X a -> appW X Y (lamW X Y F) a = F a) /\
  (forall b, wcar (PiW X Y) b -> PiCar' X Y (appW X Y b)) /\
  (forall F t, PiCar' X Y F -> PiReal WV X Y t F -> wrlz (PiW X Y) t (lamW X Y F)) /\
  (forall b t, wcar (PiW X Y) b -> wrlz (PiW X Y) t b -> PiReal WV X Y t (appW X Y b)).

Lemma master_prop s1 X Y : Adm' s1 WStar X Y -> WUp WStar (PiW X Y) /\ ProdOKW X Y.
Proof.
  intros Had. destruct (Adm_tags _ _ _ _ Had) as [_ Ty]. cbn in Ty.
  destruct (compW0 X Y Ty) as [EP [EL EA]]. destruct Had as [HX [HY _]].
  assert (HYd : forall a, wcar X a -> exists C, CR C /\ Y a = deg C)
    by (intros a Ha; apply (proj1 (GS_0 (Y a))); exact (HY a Ha)).
  assert (Hv : forall a, wcar X a -> wcar (Y a) vprf)
    by (intros a Ha; destruct (HYd a Ha) as [C [_ ->]]; apply deg_car; reflexivity).
  assert (HF : forall F a, PiCar' X Y F -> wcar X a -> F a = vprf)
    by (intros F a [HF _] Ha; pose proof (HF a Ha) as H; destruct (HYd a Ha) as [C [_ E]];
        rewrite E in H; apply deg_car in H; exact H).
  assert (HCR : CR (Preal X Y)).
  { apply PiReal_CR; [exact (g_sat _ _ (WUp_good _ _ HX))|]. intros a Ha.
    destruct (HYd a Ha) as [C [HC E]]. split; [rewrite E; exact (Sat_deg C HC) | exact (Hv a Ha)]. }
  unfold ProdOKW. rewrite EP. split; [apply (proj2 (GS_0 _)); exists (Preal X Y); auto|].
  split; [|split; [|split; [|split]]].
  - intros F _. rewrite EL. apply deg_car. reflexivity.
  - intros F a HF' Ha. rewrite EA. symmetry. exact (HF F a HF' Ha).
  - intros b _. split; [intros a Ha; rewrite EA; exact (Hv a Ha)|].
    intros i a a' Ha Ha' _. rewrite !EA. apply (rel_geqv i WStar (Y a) (Y a')); auto.
    exact Logic.I.
  - intros F t HF' HR. rewrite EL. apply deg_rlz. split; [reflexivity|]. unfold Preal.
    apply (PiReal_ext X Y t F); [|exact HR]. intros a Ha. exact (HF F a HF' Ha).
  - intros b t _ HR. apply deg_rlz in HR. destruct HR as [_ HR]. unfold Preal in HR.
    apply (PiReal_ext X Y t (fun _ => vprf)); [|exact HR]. intros a _. rewrite EA. reflexivity.
Qed.

Lemma master_box s1 n2 s3 X Y : wrl s1 (WBox n2) s3 -> Adm' s1 (WBox n2) X Y ->
  WUp s3 (PiW X Y) /\ ProdOKW X Y.
Proof.
  intros Hr Had. destruct (Adm_tags _ _ _ _ Had) as [Tx Ty]. cbn in Ty.
  pose proof Had as [HX [HY Hcomp]].
  set (m := Nat.max (tagOf X) (tagY X Y) - 1).
  assert (Hm : Nat.max (tagOf X) (S n2) = S m) by (unfold m; rewrite Ty; lia).
  destruct (compWS X Y n2 m Ty Hm) as [EP [EL EA]].
  assert (Hs3 : wlev s3 = S m).
  { unfold wrl in Hr. subst s3. rewrite Tx in Hm. destruct s1; cbn in Hm |- *; lia. }
  pose proof (WUp_good _ _ HX) as GX. rewrite <- Tx in GX.
  assert (GY : forall a, wcar X a -> Good (tagY X Y) (Y a))
    by (intros a Ha; rewrite Ty; exact (WUp_good _ _ (HY a Ha))).
  assert (HtX : tagOf X <= S m) by lia.
  assert (HtY : 1 <= tagY X Y <= S m) by lia.
  assert (Hc : forall i a a', wcar X a -> wcar X a' -> rel i a a' -> congL i (tagY X Y) (Y a) (Y a')).
  { intros i a a' Ha Ha' Hra. rewrite Ty. exact (Hcomp i a a' Ha Ha' Hra). }
  pose proof (dom_shape m X Y HtX HtY GX) as Hdom.
  assert (Hcod : forall a, wcar X a -> forall w, wcar (Y a) w -> exists z, w = emb m (sY m X Y) z)
    by (intros a Ha w Hw; exact (cod_shape m X Y HtX HtY GX GY Hc a w Ha Hw)).
  assert (PC : forall F, PiCar' X Y F -> PCar X Y F /\ PComp X F).
  { intros F [HF HFc]. split; [exact HF|]. intros i a a' Ha Ha' Hra.
    apply geqv_rel. apply HFc; [exact Ha | exact Ha'|]. apply (rel_geqv i s1 X X); auto. }
  unfold ProdOKW. rewrite EP. split.
  - unfold WUp. rewrite Hs3. apply GS_S. apply ga_prod; try assumption.
    + rewrite Ty. exact Hm.
    + intro E. apply GS_S. rewrite <- E, Tx. exact HX.
    + intro E. apply (GSUpTo_GS m); [lia|]. rewrite Tx. exact HX.
    + intros a Ha E. apply GS_S. rewrite <- E, Ty. exact (HY a Ha).
    + intros a Ha E. apply (GSUpTo_GS m); [lia|]. rewrite Ty. exact (HY a Ha).
  - split; [|split; [|split; [|split]]].
    + intros F HF. rewrite EL. destruct (PC F HF). apply lam_in; auto.
    + intros F a HF Ha. rewrite EA, EL. destruct (PC F HF). apply beta_law; auto.
    + intros b Hb. split.
      * intros a Ha. rewrite EA. exact (app_car m X Y Hdom b Hb a Ha).
      * intros i a a' Ha Ha' Hg. rewrite !EA.
        apply (rel_geqv i (WBox n2) (Y a) (Y a')); [exact (HY a Ha) | exact (HY a' Ha') | | |].
        -- exact (app_car m X Y Hdom b Hb a Ha).
        -- exact (app_car m X Y Hdom b Hb a' Ha').
        -- exact (app_comp m X Y Hdom b Hb i a a' Ha Ha' (geqv_rel _ _ _ Hg)).
    + intros F t HF HR. rewrite EL. destruct (PC F HF). apply lam_rlz; auto.
    + intros b t Hb Ht. assert (E : appW X Y b = appAt m X Y b)
        by (apply functional_extensionality; intro a; apply EA).
      rewrite E. apply app_rlz; auto.
Qed.

Lemma master s1 s2 s3 X Y : wrl s1 s2 s3 -> Adm' s1 s2 X Y -> WUp s3 (PiW X Y) /\ ProdOKW X Y.
Proof.
  intros Hr Had. destruct s2 as [|n2].
  - unfold wrl in Hr. subst s3. exact (master_prop s1 X Y Had).
  - exact (master_box s1 n2 s3 X Y Hr Had).
Qed.

Lemma master' X Y : Admissible' X Y -> ProdOKW X Y.
Proof. intros [s1 [s2 [s3 [Hr Had]]]]. exact (proj2 (master s1 s2 s3 X Y Hr Had)). Qed.

(* ================= codes as values: up and down ================= *)

Definition isCode (v : WV) : Prop :=
  exists M (c : CodeT (Vsk M)), v = wv (S M) sU c /\ GS M (decode M c) /\ canonical M c.

Definition upv (v : WV) : L :=
  match dec (exists p : {M : nat & CodeT (Vsk M)}, v = wv (S (projT1 p)) sU (projT2 p)) with
  | left H => decode (projT1 (xtr H)) (projT2 (xtr H))
  | right _ => LDummy WV
  end.
Definition downv (Z : L) : WV := epsilon (inhabits vdum) (fun v => isCode v /\ upv v = Z).

Lemma upv_code M (c : CodeT (Vsk M)) : upv (wv (S M) sU c) = decode M c.
Proof.
  unfold upv. destruct (dec _) as [H|H]; [|exfalso; apply H; exists (existT _ M c); reflexivity].
  pose proof (xtr_spec H) as E. revert E. generalize (xtr H). intros [M' c'] E. cbn in *.
  pose proof (wv_lvl _ _ _ _ _ _ E) as El. injection El as <-. apply wv_inj in E. subst c'. reflexivity.
Qed.

Lemma WDown_car s v : wcar (WDown s) v <->
  exists c : CodeT (Vsk (wlev s)), v = wv (S (wlev s)) sU c /\
    GS (wlev s) (decode (wlev s) c) /\ canonical (wlev s) c.
Proof. unfold WDown. apply univset_car. Qed.

Lemma GS_lvl_unique M M' Z : GS M Z -> GS M' Z -> M = M'.
Proof.
  intros H H'. pose proof (good_tag _ _ (GS_good _ _ H)). pose proof (good_tag _ _ (GS_good _ _ H')).
  congruence.
Qed.

Lemma Down_isCode s v : wcar (WDown s) v -> isCode v.
Proof. intro H. destruct (proj1 (WDown_car s v) H) as [c [-> [H1 H2]]]. exists (wlev s), c. auto. Qed.

Lemma code_unique v v' : isCode v -> isCode v' -> upv v = upv v' -> v = v'.
Proof.
  intros [M [c [-> [Hc Hcan]]]] [M' [c' [-> [Hc' Hcan']]]] E.
  rewrite !upv_code in E.
  assert (M = M') as <- by (apply (GS_lvl_unique M M' (decode M c)); [exact Hc | rewrite E; exact Hc']).
  assert (c = c') as -> by (unfold canonical in Hcan, Hcan'; rewrite <- Hcan, <- Hcan', E; reflexivity).
  reflexivity.
Qed.

Lemma downv_spec Z : inU WV WUp Z -> isCode (downv Z) /\ upv (downv Z) = Z.
Proof.
  intros [s Hs]. apply (epsilon_spec (inhabits vdum) (fun v => isCode v /\ upv v = Z)).
  pose proof (GS_good _ _ Hs) as G. destruct (good_canon _ _ G) as [Hcan _].
  exists (wv (S (wlev s)) sU (canon (wlev s) Z)). split.
  - exists (wlev s), (canon (wlev s) Z). split; [reflexivity|]. split.
    + rewrite Hcan. exact Hs.
    + unfold canonical. rewrite Hcan. reflexivity.
  - rewrite upv_code. exact Hcan.
Qed.

Lemma down_in s Z : WUp s Z -> wcar (WDown s) (downv Z).
Proof.
  intro HZ. assert (HU : inU WV WUp Z) by (exists s; exact HZ).
  destruct (downv_spec Z HU) as [[M [c [Ev [Hc Hcan]]]] Hu].
  rewrite Ev in Hu |- *. rewrite upv_code in Hu.
  assert (M = wlev s) as -> by (apply (GS_lvl_unique M (wlev s) Z); [rewrite <- Hu; exact Hc | exact HZ]).
  apply WDown_car. exists c. auto.
Qed.

Lemma downv_eq s Z : WUp s Z -> downv Z = wv (S (wlev s)) sU (canon (wlev s) Z).
Proof.
  intro HZ. pose proof (down_in s Z HZ) as H.
  destruct (proj1 (WDown_car s _) H) as [c [Ev [_ Hcan]]].
  assert (HU : inU WV WUp Z) by (exists s; exact HZ).
  pose proof (proj2 (downv_spec Z HU)) as Hu. rewrite Ev, upv_code in Hu.
  rewrite Ev. f_equal. unfold canonical in Hcan. rewrite <- Hcan, Hu. reflexivity.
Qed.

Lemma skelOf_prop Z : GS 0 Z -> skelOf 0 Z = sU.
Proof.
  intro H. pose proof (GS_good _ _ H) as G. apply GS_0 in H. destruct H as [C [_ E]].
  assert (Hv : wcar Z vprf) by (rewrite E; apply deg_car; reflexivity).
  destruct (good_skel_car 0 Z G vprf Hv) as [x Ex]. cbn in Ex.
  symmetry. exact (wv_skel _ _ _ _ _ Ex).
Qed.

Lemma skelOf_PiAt m X Y : Good (S m) (PiAt m X Y) -> skelOf (S m) (PiAt m X Y) = sA (dX m X) (sY m X Y).
Proof.
  intro G. destruct (good_ne _ _ G) as [b Hb].
  destruct (good_skel_car _ _ G b Hb) as [x Ex].
  destruct (proj1 (PiAt_car _ _ _ _) Hb) as [x' [Ex' _]].
  pose proof (good_skel_ne _ _ G) as Hne. revert x Ex. destruct (skelOf (S m) (PiAt m X Y)) as [| |d s];
    intros x Ex; [| contradiction |]; rewrite Ex' in Ex; cbn in Ex; symmetry; exact (wv_skel _ _ _ _ _ Ex).
Qed.

(* ================= the theorem ================= *)

Theorem ECCw_SN : forall G a T, typ wax wrl G a T -> SN a.
Proof.
  apply (@typed_SN wsort wax wrl nat WV vdum WUp WDown Wcong Weqv upv downv PiW lamW appW).
  - (* C11 *) intros s X H. exact (g_sat _ _ (WUp_good _ _ H)).
  - (* C11D *) intros s a t Ha. exact (univset_rlz (wlev s) t a Ha).
  - (* C12 *)
    intros [|n] [|n'] H; cbn in H; try contradiction.
    + destruct n'; [|contradiction]. unfold WUp, WDown. cbn [wlev]. apply (proj2 (GS_S _ _)). apply ga_univ.
    + subst n'. unfold WUp, WDown. cbn [wlev]. apply (proj2 (GS_S _ _)). apply ga_univ.
  - (* up_Up *)
    intros s a Ha. destruct (proj1 (WDown_car s a) Ha) as [c [-> [Hc _]]].
    unfold WUp. rewrite upv_code. exact Hc.
  - (* down_Down *) exact down_in.
  - (* up_down *) intros X HX. exact (proj2 (downv_spec X HX)).
  - (* down_up *)
    intros a [s Ha]. pose proof (Down_isCode s a Ha) as Hc.
    assert (HU : inU WV WUp (upv a)).
    { exists s. destruct (proj1 (WDown_car s a) Ha) as [c [-> [Hc' _]]]. unfold WUp. rewrite upv_code. exact Hc'. }
    destruct (downv_spec _ HU) as [Hc' Hu]. exact (code_unique _ _ Hc' Hc Hu).
  - (* C13 *) intros s1 s2 s3 X Y Hr Had. exact (proj1 (master s1 s2 s3 X Y Hr Had)).
  - (* Pi_lam_car *) intros X Y F Hadm HF. exact (proj1 (master' X Y Hadm) F HF).
  - (* Pi_beta *) intros X Y F a Hadm HF Ha. exact (proj1 (proj2 (master' X Y Hadm)) F a HF Ha).
  - (* Pi_app_car *) intros X Y b Hadm Hb. exact (proj1 (proj2 (proj2 (master' X Y Hadm))) b Hb).
  - (* Pi_lam_rlz *)
    intros X Y F t Hadm HF HR. exact (proj1 (proj2 (proj2 (proj2 (master' X Y Hadm)))) F t HF HR).
  - (* Pi_app_rlz *)
    intros X Y b t Hadm Hb HR. exact (proj2 (proj2 (proj2 (proj2 (master' X Y Hadm)))) b t Hb HR).
  - (* C21 *)
    intros i s1 s2 X X' HX HX' _. unfold Weqv. rewrite (downv_eq s1 X HX), (downv_eq s1 X' HX').
    rewrite rel_code.
    change (projT1 (canon (wlev s1) X)) with (skelOf (wlev s1) X).
    change (projT1 (canon (wlev s1) X')) with (skelOf (wlev s1) X').
    destruct s1 as [|n]; cbn [Wcong wlev].
    + rewrite (skelOf_prop X HX), (skelOf_prop X' HX'). tauto.
    + unfold congL. split; [intro H; right; exact H|].
      intros [H|H] E; [lia | exact (H E)].
  - (* C22 *) intros. unfold Weqv. tauto.
  - (* C31 *)
    intros i s1 s2 s3 X Y X' Y' Hr Had Had' [HcX HcY]. destruct s2 as [|n2].
    + unfold wrl in Hr. subst s3. exact Logic.I.
    + destruct (master_box s1 n2 s3 X Y Hr Had) as [HU _].
      destruct (master_box s1 n2 s3 X' Y' Hr Had') as [HU' _].
      destruct (Adm_tags _ _ _ _ Had) as [Tx Ty]. destruct (Adm_tags _ _ _ _ Had') as [Tx' Ty'].
      cbn in Ty, Ty'.
      set (m := Nat.max (tagOf X) (tagY X Y) - 1).
      assert (Hm : Nat.max (tagOf X) (S n2) = S m) by (unfold m; rewrite Ty; lia).
      assert (Hm' : Nat.max (tagOf X') (S n2) = S m) by (rewrite Tx'; rewrite Tx in Hm; exact Hm).
      destruct (compWS X Y n2 m Ty Hm) as [EP _]. destruct (compWS X' Y' n2 m Ty' Hm') as [EP' _].
      assert (Hs3 : wlev s3 = S m).
      { unfold wrl in Hr. subst s3. rewrite Tx in Hm. destruct s1; cbn in Hm |- *; lia. }
      rewrite EP, EP'. rewrite EP in HU. rewrite EP' in HU'. unfold WUp in HU, HU'. rewrite Hs3 in HU, HU'.
      destruct s3 as [|n3]; [exact Logic.I|]. cbn in Hs3. injection Hs3 as Hs3. subst n3.
      cbn. intro Ei. rewrite (skelOf_PiAt m X Y (GS_good _ _ HU)), (skelOf_PiAt m X' Y' (GS_good _ _ HU')).
      f_equal.
      * unfold dX. rewrite Tx, Tx'. destruct (Nat.eq_dec (wlev s1) (S m)) as [E|E]; [|reflexivity].
        destruct s1 as [|n1]; cbn in E; [discriminate|]. injection E as E. subst n1.
        exact (HcX Ei).
      * unfold sY. rewrite Ty, Ty'. destruct (Nat.eq_dec (S n2) (S m)) as [E|E]; [|reflexivity].
        injection E as E. subst n2.
        destruct Had as [HX [HY _]]. destruct Had' as [HX' [HY' _]].
        assert (Hp : wcar X (pick X)) by (apply pick_spec; exact (good_ne _ _ (WUp_good _ _ HX))).
        assert (Hp' : wcar X' (pick X')) by (apply pick_spec; exact (good_ne _ _ (WUp_good _ _ HX'))).
        assert (Hrel : Weqv i s1 (pick X) (pick X')).
        { unfold Weqv. apply rel_low. rewrite (good_lvl _ _ (WUp_good _ _ HX) _ Hp). rewrite Tx in Hm. lia. }
        exact (HcY _ _ Hp Hp' Hrel Ei).
  - (* C32 *)
    intros i s1 s2 s3 X Y X' Y' b b' Hr Had Had' _ Hb Hb'. destruct s2 as [|n2].
    + destruct (Adm_tags _ _ _ _ Had) as [_ Ty]. destruct (Adm_tags _ _ _ _ Had') as [_ Ty'].
      destruct (compW0 X Y Ty) as [EP [_ EA]]. destruct (compW0 X' Y' Ty') as [EP' [_ EA']].
      rewrite EP in Hb. rewrite EP' in Hb'. apply deg_car in Hb, Hb'. subst b b'.
      unfold Weqv. split; [intros _ a a' _ _ _; rewrite EA, EA'; exact Logic.I | intros _; exact Logic.I].
    + destruct (Adm_tags _ _ _ _ Had) as [Tx Ty]. destruct (Adm_tags _ _ _ _ Had') as [Tx' Ty'].
      cbn in Ty, Ty'.
      set (m := Nat.max (tagOf X) (tagY X Y) - 1).
      assert (Hm : Nat.max (tagOf X) (S n2) = S m) by (unfold m; rewrite Ty; lia).
      assert (Hm' : Nat.max (tagOf X') (S n2) = S m) by (rewrite Tx'; rewrite Tx in Hm; exact Hm).
      destruct (compWS X Y n2 m Ty Hm) as [EP [_ EA]]. destruct (compWS X' Y' n2 m Ty' Hm') as [EP' [_ EA']].
      rewrite EP in Hb. rewrite EP' in Hb'.
      destruct (proj1 (PiAt_car _ _ _ _) Hb) as [x [-> [Hfst _]]].
      destruct (proj1 (PiAt_car _ _ _ _) Hb') as [x' [-> [Hfst' _]]].
      destruct Had as [HX _]. destruct Had' as [HX' _].
      pose proof (WUp_good _ _ HX) as GX. pose proof (WUp_good _ _ HX') as GX'. rewrite <- Tx in GX. rewrite <- Tx' in GX'.
      assert (HtX : tagOf X <= S m) by lia. assert (HtX' : tagOf X' <= S m) by lia.
      assert (HtY : 1 <= tagY X Y <= S m) by lia. assert (HtY' : 1 <= tagY X' Y' <= S m) by lia.
      unfold Weqv, FunEqv. rewrite rel_arrow. split.
      * intros [Hle|H] a a' Ha Ha' Hra; rewrite EA, EA'.
        -- apply rel_low. destruct (dom_shape m X Y HtX HtY GX a Ha) as [y ->].
           rewrite appAt_wv, appRaw_emb. eapply Nat.le_trans; [apply emb_lvl_le | exact Hle].
        -- destruct (dom_shape m X Y HtX HtY GX a Ha) as [y ->].
           destruct (dom_shape m X' Y' HtX' HtY' GX' a' Ha') as [y' ->].
           rewrite !appAt_wv, !appRaw_emb. apply H; [rewrite Hfst; exact Ha | rewrite Hfst'; exact Ha' | exact Hra].
      * intro H. right. intros y y' Hy Hy' Hra.
        rewrite Hfst in Hy. rewrite Hfst' in Hy'.
        pose proof (H _ _ Hy Hy' Hra) as Hr'. rewrite EA, EA', !appAt_wv, !appRaw_emb in Hr'. exact Hr'.
  - (* cong_refl *) intros i [|n] X _; cbn; [exact Logic.I | intros _; reflexivity].
  - (* eqv_refl *) intros i s X a HX Ha. exact (g_refl _ _ (WUp_good _ _ HX) a Ha i).
  - (* C0 *)
    intros s s' Hn _. exfalso. apply Hn. exists (match s with WStar => WBox 0 | WBox n => WBox (S n) end).
    destruct s as [|n]; unfold WUp, WDown; cbn [wlev]; apply (proj2 (GS_S _ _)); apply ga_univ.
Qed.

Corollary ECCw_SN0 : forall G a T, typ0 wax wrl G a T -> SN a.
Proof. intros G a T H. apply (ECCw_SN G a T). apply typ0_typ. exact H. Qed.

