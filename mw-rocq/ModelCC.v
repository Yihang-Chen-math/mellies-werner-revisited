(* A model of the (labeled, tight) Calculus of Constructions satisfying every hypothesis of
   Generic.typed_SN, with a NON-EMPTY index set E = unit and a NON-TOTAL relation on kinds
   (cong at sort Box = "same skeleton").  Kinds are interpreted over dependency-erased
   skeletons, which is what keeps the carrier type strictly positive. *)
From Stdlib Require Import List FunctionalExtensionality PropExtensionality ClassicalEpsilon
  Classical_Prop Eqdep_dec.
From MW Require Import Syntax Meta Generic.
Import ListNotations.

Inductive csort := CStar | CBox.
Definition cax (s1 s2 : csort) : Prop := s1 = CStar /\ s2 = CBox.
Definition crl (s1 s2 s3 : csort) : Prop := s3 = s2.     (* all four rules of CC *)

Local Abbreviation tm := (term csort).

Inductive skel := sstar | sarr (k1 k2 : skel).
Definition skel_eq_dec (k k' : skel) : {k = k'} + {k <> k'}.
Proof. decide equality. Defined.

Fixpoint Vsk (k : skel) : Type :=
  match k with sstar => {C : tm -> Prop | CR C} | sarr k1 k2 => Vsk k1 -> Vsk k2 end.
Fixpoint skdef (k : skel) : Vsk k :=
  match k with sstar => exist _ (@SN csort) (@CR_SN csort) | sarr k1 k2 => fun _ => skdef k2 end.

Inductive CV : Type :=
| vC (C : tm -> Prop)                       (* the unique carrier of deg C *)
| vFun (k : skel) (f : Vsk k)               (* carriers of kinds; codes of types when k = sstar *)
| vKind (k : skel) (R : tm -> Vsk k -> Prop) (* codes of kinds *)
| vdum.

Local Abbreviation L := (@LSet csort CV).
Local Abbreviation ccar := (@car csort CV).
Local Abbreviation crlz := (@rlz csort CV).

Definition deg (C : tm -> Prop) : L := mkL CV (fun v => v = vC C) (fun t v => v = vC C /\ C t).
Definition kindL (k : skel) (R : tm -> Vsk k -> Prop) : L :=
  mkL CV (fun v => exists f, v = vFun k f) (fun t v => exists f, v = vFun k f /\ R t f).
Definition kindOK (k : skel) (R : tm -> Vsk k -> Prop) := forall f, CR (fun t => R t f).
Definition KB : L := mkL CV (fun v => exists k R, kindOK k R /\ v = vKind k R)
                            (fun t v => (exists k R, kindOK k R /\ v = vKind k R) /\ SN t).
Definition SNrel : tm -> Vsk sstar -> Prop := fun t _ => SN t.

Definition CUp (s : csort) (X : L) : Prop :=
  match s with
  | CStar => exists C, CR C /\ X = deg C
  | CBox => exists k R, kindOK k R /\ X = kindL k R end.
Definition CDown (s : csort) : L := match s with CStar => kindL sstar SNrel | CBox => KB end.
Definition Ccong (i : unit) (s : csort) (X X' : L) : Prop :=
  match s with CStar => True | CBox => exists k R R', X = kindL k R /\ X' = kindL k R' end.
Definition Ceqv (i : unit) (s : csort) (a a' : CV) : Prop := True.

Definition upv (v : CV) : L :=
  match v with
  | vFun k f => match k return Vsk k -> L with
                | sstar => fun c => deg (proj1_sig c)
                | sarr _ _ => fun _ => LDummy CV end f
  | vKind k R => kindL k R
  | _ => LDummy CV
  end.
Definition isCode (v : CV) : Prop :=
  (exists c : Vsk sstar, v = vFun sstar c) \/ (exists k R, kindOK k R /\ v = vKind k R).
Definition downv (X : L) : CV := epsilon (inhabits vdum) (fun v => isCode v /\ upv v = X).

Definition unFun (k : skel) (v : CV) : Vsk k :=
  match v with
  | vFun k' f => match skel_eq_dec k' k with
                 | left e => eq_rect k' Vsk f k e
                 | right _ => skdef k end
  | _ => skdef k end.

Definition isDGfam (X : L) (Y : CV -> L) := forall a, ccar X a -> exists C, CR C /\ Y a = deg C.
Definition kindsk (X : L) (Y : CV -> L) (k : skel) :=
  forall a, ccar X a -> exists R, kindOK k R /\ Y a = kindL k R.
Definition DGdom (X : L) := exists C, CR C /\ X = deg C.
Definition Kdom (X : L) (k : skel) := exists R, kindOK k R /\ X = kindL k R.
Definition sk2 (X : L) (Y : CV -> L) : skel := epsilon (inhabits sstar) (kindsk X Y).
Definition sk1 (X : L) : skel := epsilon (inhabits sstar) (Kdom X).
Definition pick (Z : L) : CV := epsilon (inhabits vdum) (ccar Z).
Definition Creal (X : L) (Y : CV -> L) (f : CV -> CV) : tm -> Prop := fun t => PiReal CV X Y t f.

Definition CPiD (X : L) (Y : CV -> L) : L :=
  if dec (isDGfam X Y) then deg (Creal X Y (fun a => pick (Y a)))
  else if dec (DGdom X) then kindL (sk2 X Y) (fun t f => Creal X Y (fun _ => vFun (sk2 X Y) f) t)
  else kindL (sarr (sk1 X) (sk2 X Y))
         (fun t F => Creal X Y (fun a => vFun (sk2 X Y) (F (unFun (sk1 X) a))) t).
Definition ClamD (X : L) (Y : CV -> L) (F : CV -> CV) : CV :=
  if dec (isDGfam X Y) then vC (Creal X Y (fun a => pick (Y a)))
  else if dec (DGdom X) then vFun (sk2 X Y) (unFun (sk2 X Y) (F (pick X)))
  else vFun (sarr (sk1 X) (sk2 X Y)) (fun g => unFun (sk2 X Y) (F (vFun (sk1 X) g))).
Definition CappU (X : L) (Y : CV -> L) (b : CV) (a : CV) : CV :=
  if dec (isDGfam X Y) then pick (Y a)
  else if dec (DGdom X) then vFun (sk2 X Y) (unFun (sk2 X Y) b)
  else vFun (sk2 X Y) ((unFun (sarr (sk1 X) (sk2 X Y)) b) (unFun (sk1 X) a)).

(* ================= basic lemmas ================= *)

Lemma unFun_vFun k f : unFun k (vFun k f) = f.
Proof.
  unfold unFun. destruct (skel_eq_dec k k) as [e|n]; [|contradiction].
  rewrite (UIP_dec skel_eq_dec e eq_refl). reflexivity.
Qed.

Lemma vFun_inj k f g : vFun k f = vFun k g -> f = g.
Proof. intro H. injection H. apply inj_pair2_eq_dec. exact skel_eq_dec. Qed.

Lemma CR_ext (P Q : tm -> Prop) : (forall t, P t <-> Q t) -> CR P -> CR Q.
Proof.
  intros H [H1 H2 H3]. split.
  - intros t Ht. apply H1, H, Ht.
  - intros t u Ht Hs. apply H. eapply H2; [apply H, Ht | exact Hs].
  - intros t Hn Hu. apply H. apply H3; [exact Hn|]. intros u Hs. apply H, Hu, Hs.
Qed.

Lemma deg_inj C C' : deg C = deg C' -> C = C'.
Proof.
  intro H. pose proof (equal_f (f_equal ccar H) (vC C)) as E. cbn in E.
  assert (E2 : vC C = vC C') by (rewrite <- E; reflexivity). injection E2; auto.
Qed.

Lemma deg_ne_kindL C k R : deg C <> kindL k R.
Proof.
  intro H. pose proof (equal_f (f_equal ccar H) (vC C)) as E. cbn in E.
  assert (E2 : exists f, vC C = vFun k f) by (rewrite <- E; reflexivity).
  destruct E2 as [f E3]. discriminate.
Qed.

Lemma deg_ne_KB C : deg C <> KB.
Proof.
  intro H. pose proof (equal_f (f_equal ccar H) (vC C)) as E. cbn in E.
  assert (E2 : exists k R, kindOK k R /\ vC C = vKind k R) by (rewrite <- E; reflexivity).
  destruct E2 as [k [R [_ E3]]]. discriminate.
Qed.

Lemma kindL_ne_KB k R : kindL k R <> KB.
Proof.
  intro H. pose proof (equal_f (f_equal ccar H) (vFun k (skdef k))) as E. cbn in E.
  assert (E2 : exists k' R', kindOK k' R' /\ vFun k (skdef k) = vKind k' R')
    by (rewrite <- E; exists (skdef k); reflexivity).
  destruct E2 as [k' [R' [_ E3]]]. discriminate.
Qed.

Lemma kindL_inj_k k R k' R' : kindL k R = kindL k' R' -> k = k'.
Proof.
  intro H. pose proof (equal_f (f_equal ccar H) (vFun k (skdef k))) as E. cbn in E.
  assert (E2 : exists f, vFun k (skdef k) = vFun k' f) by (rewrite <- E; exists (skdef k); reflexivity).
  destruct E2 as [f E3]. injection E3. auto.
Qed.

Lemma kindL_inj_R k R R' : kindL k R = kindL k R' -> R = R'.
Proof.
  intro H. pose proof (f_equal crlz H) as E. cbn in E.
  apply functional_extensionality; intro t. apply functional_extensionality; intro f.
  apply propositional_extensionality.
  pose proof (equal_f (equal_f E t) (vFun k f)) as E1. cbn in E1. split; intro Hr.
  - assert (Hx : exists g, vFun k f = vFun k g /\ R' t g) by (rewrite <- E1; exists f; auto).
    destruct Hx as [g [Eg Hg]]. rewrite (vFun_inj _ _ _ Eg). exact Hg.
  - assert (Hx : exists g, vFun k f = vFun k g /\ R t g) by (rewrite E1; exists f; auto).
    destruct Hx as [g [Eg Hg]]. rewrite (vFun_inj _ _ _ Eg). exact Hg.
Qed.

Lemma pick_spec Z : (exists a, ccar Z a) -> ccar Z (pick Z).
Proof. intro H. apply (epsilon_spec (inhabits vdum) (ccar Z) H). Qed.

Lemma pick_deg C : pick (deg C) = vC C.
Proof. apply (pick_spec (deg C)). exists (vC C). reflexivity. Qed.

Lemma PiReal_ext X Y t f g : (forall a, ccar X a -> f a = g a) ->
  PiReal CV X Y t f -> PiReal CV X Y t g.
Proof. intros H Hf a b A' B' Ha Hb HA HB. rewrite <- (H a Ha). apply Hf; auto. Qed.

Lemma SN_App_inv3 (A B a c : tm) : SN (App A B a c) -> SN a.
Proof.
  intro H. remember (App A B a c) as u eqn:E. revert A B a c E.
  induction H as [u _ IH]; intros A B a c ->. constructor; intros a' Hs.
  eapply IH; [apply st_app3; exact Hs | reflexivity].
Qed.

(* the product lemma (2.2): realizers of a carrier of Pi(X,Y) form a candidate *)
Lemma PiReal_CR X Y f : Sat CV X -> (forall a, ccar X a -> Sat CV (Y a) /\ ccar (Y a) (f a)) ->
  CR (fun t => PiReal CV X Y t f).
Proof.
  intros HX HY. split.
  - intros t Ht. destruct HX as [[a Ha] HXc]. destruct (HY a Ha) as [[_ HYc] Hfa].
    apply (SN_App_inv3 (Srt CStar) (Srt CStar) t (Var 0)).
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

Lemma Sat_deg C : CR C -> Sat CV (deg C).
Proof.
  intro HC. split; [exists (vC C); reflexivity|].
  intros a Ha. cbn in Ha. subst a. apply (CR_ext C); [intro t; cbn; tauto | exact HC].
Qed.

Lemma Sat_kindL k R : kindOK k R -> Sat CV (kindL k R).
Proof.
  intro HR. split; [exists (vFun k (skdef k)); exists (skdef k); reflexivity|].
  intros a [f ->]. apply (CR_ext (fun t => R t f)); [|exact (HR f)].
  intro t; cbn. split.
  - intro H. exists f. auto.
  - intros [g [E Hg]]. rewrite (vFun_inj _ _ _ E). exact Hg.
Qed.

Lemma Up_Sat s X : CUp s X -> Sat CV X.
Proof.
  destruct s; cbn.
  - intros [C [HC ->]]. apply Sat_deg; exact HC.
  - intros [k [R [HR ->]]]. apply Sat_kindL; exact HR.
Qed.

(* ================= case analysis on admissible pairs ================= *)

Local Abbreviation Adm' := (@Adm csort unit CV CUp Ccong Ceqv).
Local Abbreviation Admissible' := (@Admissible csort crl unit CV CUp Ccong Ceqv).

Lemma adm_box_fam s1 X Y : Adm' s1 CBox X Y -> kindsk X Y (sk2 X Y) /\ ~ isDGfam X Y.
Proof.
  intros [HX [HY Hr]]. destruct (Up_Sat _ _ HX) as [[a0 Ha0] _].
  destruct (HY a0 Ha0) as [k [R [HR E0]]].
  assert (Hk : kindsk X Y k).
  { intros a Ha. destruct (HY a Ha) as [k' [R' [HR' Ea]]].
    destruct (Hr tt a0 a Ha0 Ha Logic.I) as [k'' [R1 [R2 [E1 E2]]]].
    rewrite E0 in E1. pose proof (kindL_inj_k _ _ _ _ E1) as ->.
    rewrite Ea in E2. pose proof (kindL_inj_k _ _ _ _ E2) as ->.
    exists R'. auto. }
  split.
  - apply (epsilon_spec (inhabits sstar) (kindsk X Y)). exists k. exact Hk.
  - intro Hdg. destruct (Hdg a0 Ha0) as [C [_ EC]]. rewrite E0 in EC.
    exact (deg_ne_kindL C k R (eq_sym EC)).
Qed.

Lemma kdom_sk1 X k R : kindOK k R -> X = kindL k R -> Kdom X (sk1 X) /\ ~ DGdom X.
Proof.
  intros HR E. split.
  - apply (epsilon_spec (inhabits sstar) (Kdom X)). exists k, R. auto.
  - intros [C [_ EC]]. rewrite E in EC. exact (deg_ne_kindL C k R (eq_sym EC)).
Qed.

(* computation of the three combinators in each case *)
Lemma comp_dg X Y : isDGfam X Y ->
  CPiD X Y = deg (Creal X Y (fun a => pick (Y a))) /\
  (forall F, ClamD X Y F = vC (Creal X Y (fun a => pick (Y a)))) /\
  (forall b a, CappU X Y b a = pick (Y a)).
Proof.
  intro H. unfold CPiD, ClamD, CappU. destruct (dec (isDGfam X Y)); [|contradiction]. auto.
Qed.

Lemma comp_sk X Y : ~ isDGfam X Y -> DGdom X ->
  CPiD X Y = kindL (sk2 X Y) (fun t f => Creal X Y (fun _ => vFun (sk2 X Y) f) t) /\
  (forall F, ClamD X Y F = vFun (sk2 X Y) (unFun (sk2 X Y) (F (pick X)))) /\
  (forall b a, CappU X Y b a = vFun (sk2 X Y) (unFun (sk2 X Y) b)).
Proof.
  intros H1 H2. unfold CPiD, ClamD, CappU.
  destruct (dec (isDGfam X Y)); [contradiction|]. destruct (dec (DGdom X)); [|contradiction]. auto.
Qed.

Lemma comp_kk X Y : ~ isDGfam X Y -> ~ DGdom X ->
  CPiD X Y = kindL (sarr (sk1 X) (sk2 X Y))
     (fun t F => Creal X Y (fun a => vFun (sk2 X Y) (F (unFun (sk1 X) a))) t) /\
  (forall F, ClamD X Y F =
     vFun (sarr (sk1 X) (sk2 X Y)) (fun g => unFun (sk2 X Y) (F (vFun (sk1 X) g)))) /\
  (forall b a, CappU X Y b a =
     vFun (sk2 X Y) ((unFun (sarr (sk1 X) (sk2 X Y)) b) (unFun (sk1 X) a))).
Proof.
  intros H1 H2. unfold CPiD, ClamD, CappU.
  destruct (dec (isDGfam X Y)); [contradiction|]. destruct (dec (DGdom X)); [contradiction|]. auto.
Qed.

Lemma adm_info X Y : Admissible' X Y ->
  (exists s1, Adm' s1 CStar X Y /\ isDGfam X Y) \/
  (Adm' CStar CBox X Y /\ ~ isDGfam X Y /\ DGdom X /\ kindsk X Y (sk2 X Y)) \/
  (Adm' CBox CBox X Y /\ ~ isDGfam X Y /\ ~ DGdom X /\ Kdom X (sk1 X) /\ kindsk X Y (sk2 X Y)).
Proof.
  intros [s1 [s2 [s3 [_ Had]]]]. destruct s2.
  - left. exists s1. split; [exact Had|]. intros a Ha. exact (proj1 (proj2 Had) a Ha).
  - destruct (adm_box_fam _ _ _ Had) as [Hk Hn]. destruct s1.
    + right; left. split; [exact Had|]. split; [exact Hn|]. split; [exact (proj1 Had) | exact Hk].
    + right; right. destruct (proj1 Had) as [k [R [HR E]]].
      destruct (kdom_sk1 X k R HR E) as [Hd Hnd]. auto 6.
Qed.

Lemma fam_up X Y : Admissible' X Y -> exists s2, forall a, ccar X a -> CUp s2 (Y a).
Proof. intros [s1 [s2 [s3 [_ [_ [HY _]]]]]]. eauto. Qed.

Lemma downv_spec X : inU CV CUp X -> isCode (downv X) /\ upv (downv X) = X.
Proof.
  intros [s Hs]. apply (epsilon_spec (inhabits vdum) (fun v => isCode v /\ upv v = X)).
  destruct s; cbn in Hs.
  - destruct Hs as [C [HC ->]]. exists (vFun sstar (exist _ C HC)).
    split; [left; eexists; reflexivity | reflexivity].
  - destruct Hs as [k [R [HR ->]]]. exists (vKind k R). split; [right; eauto | reflexivity].
Qed.

Lemma upv_inj v v' : isCode v -> isCode v' -> upv v = upv v' -> v = v'.
Proof.
  intros [[c ->]|[k [R [_ ->]]]] [[c' ->]|[k' [R' [_ ->]]]]; cbn; intro H.
  - destruct c as [C HC], c' as [C' HC']. cbn in H. pose proof (deg_inj _ _ H) as ->.
    rewrite (proof_irrelevance _ HC HC'). reflexivity.
  - exfalso. exact (deg_ne_kindL _ _ _ H).
  - exfalso. exact (deg_ne_kindL _ _ _ (eq_sym H)).
  - pose proof (kindL_inj_k _ _ _ _ H) as <-. rewrite (kindL_inj_R _ _ _ H). reflexivity.
Qed.

(* value of the Pi-carrier at a in each case equals CappU (ClamD F) a *)
Lemma beta_law X Y F a : Admissible' X Y -> PiCar unit CV CUp Ceqv X Y F -> ccar X a ->
  CappU X Y (ClamD X Y F) a = F a.
Proof.
  intros Hadm [HF _] Ha. destruct (adm_info X Y Hadm) as [[s1 [_ Hdg]] | [[_ [Hn [Hd Hk]]] | [_ [Hn [Hnd [Hkd Hk]]]]]].
  - destruct (comp_dg X Y Hdg) as [_ [_ E]]. rewrite E.
    destruct (Hdg a Ha) as [C [_ EY]]. pose proof (HF a Ha) as H. rewrite EY in H |- *.
    cbn in H. rewrite pick_deg. symmetry. exact H.
  - destruct (comp_sk X Y Hn Hd) as [_ [EL EA]]. rewrite EA, EL, unFun_vFun.
    destruct Hd as [C0 [_ EX]].
    assert (Hp : pick X = a).
    { rewrite EX in Ha |- *. cbn in Ha. rewrite pick_deg. symmetry. exact Ha. }
    rewrite Hp. destruct (Hk a Ha) as [R [_ EY]]. pose proof (HF a Ha) as H. rewrite EY in H.
    destruct H as [h ->]. rewrite unFun_vFun. reflexivity.
  - destruct (comp_kk X Y Hn Hnd) as [_ [EL EA]]. rewrite EA, EL, unFun_vFun.
    destruct Hkd as [R1 [_ EX]]. pose proof Ha as Ha'. rewrite EX in Ha'. destruct Ha' as [g ->].
    rewrite unFun_vFun. destruct (Hk _ Ha) as [R [_ EY]]. pose proof (HF _ Ha) as H.
    rewrite EY in H. destruct H as [h Eh]. rewrite Eh, unFun_vFun. reflexivity.
Qed.

Lemma same_skel k k' (R : tm -> Vsk k -> Prop) (R' : tm -> Vsk k' -> Prop) :
  k = k' -> exists k0 R0 R0', kindL k R = kindL k0 R0 /\ kindL k' R' = kindL k0 R0'.
Proof. intros ->. eauto. Qed.

Lemma sk2_eq X Y X' Y' : kindsk X Y (sk2 X Y) -> kindsk X' Y' (sk2 X' Y') ->
  (exists a, ccar X a) -> (exists a', ccar X' a') ->
  (forall a a', ccar X a -> ccar X' a' -> Ccong tt CBox (Y a) (Y' a')) -> sk2 X Y = sk2 X' Y'.
Proof.
  intros Hk Hk' [a Ha] [a' Ha'] Hc. destruct (Hc a a' Ha Ha') as [k0 [R0 [R0' [E E']]]].
  destruct (Hk a Ha) as [R [_ EY]]. destruct (Hk' a' Ha') as [R' [_ EY']].
  rewrite EY in E. rewrite EY' in E'.
  rewrite (kindL_inj_k _ _ _ _ E), (kindL_inj_k _ _ _ _ E'). reflexivity.
Qed.

Theorem CC_SN : forall G a T, typ cax crl G a T -> SN a.
Proof.
  apply (@typed_SN csort cax crl unit CV vdum CUp CDown Ccong Ceqv upv downv CPiD ClamD CappU).
  - (* C11 *) exact Up_Sat.
  - (* C11D *)
    intros [|] a t Ha; cbn in *.
    + destruct Ha as [f ->]. split; [intros [g [_ H]]; exact H | intro H; exists f; auto].
    + tauto.
  - (* C12 *)
    intros s1 s2 [-> ->]. cbn. exists sstar, SNrel. split; [intro f; exact CR_SN | reflexivity].
  - (* up_Up *)
    intros [|] a Ha; cbn in Ha.
    + destruct Ha as [c ->]. destruct c as [C HC]. cbn. exists C. auto.
    + destruct Ha as [k [R [HR ->]]]. cbn. exists k, R. auto.
  - (* down_Down *)
    intros s X HX. assert (HU : inU CV CUp X) by (exists s; exact HX).
    destruct (downv_spec X HU) as [Hc Hf]. destruct s; cbn in HX |- *.
    + destruct HX as [C [HC ->]]. destruct Hc as [[c Ec]|[k [R [_ Ek]]]].
      * rewrite Ec. exists c. reflexivity.
      * exfalso. rewrite Ek in Hf. cbn in Hf. exact (deg_ne_kindL _ _ _ (eq_sym Hf)).
    + destruct HX as [k [R [HR ->]]]. destruct Hc as [[c Ec]|[k' [R' [HR' Ek]]]].
      * exfalso. rewrite Ec in Hf. cbn in Hf. exact (deg_ne_kindL _ _ _ Hf).
      * rewrite Ek. exists k', R'. auto.
  - (* up_down *)
    intros X HX. apply (downv_spec X HX).
  - (* down_up *)
    intros a [s Ha].
    assert (Hc : isCode a) by (destruct s; cbn in Ha; [left; exact Ha | right; exact Ha]).
    assert (HU : inU CV CUp (upv a)).
    { exists s. destruct s; cbn in Ha.
      - destruct Ha as [[C HC] ->]. cbn. exists C. auto.
      - destruct Ha as [k [R [HR ->]]]. cbn. exists k, R. auto. }
    destruct (downv_spec _ HU) as [Hc' Hf]. apply upv_inj; auto.
  - (* C13 *)
    intros s1 s2 s3 X Y Hrl Had. unfold crl in Hrl. subst s3.
    pose proof (Up_Sat _ _ (proj1 Had)) as HSX. destruct s2.
    + assert (Hdg : isDGfam X Y) by (intros a Ha; exact (proj1 (proj2 Had) a Ha)).
      destruct (comp_dg X Y Hdg) as [E _]. rewrite E. cbn.
      eexists. split; [|reflexivity]. apply PiReal_CR; [exact HSX|]. intros a Ha.
      destruct (Hdg a Ha) as [C [HC EY]]. rewrite EY, pick_deg. split; [apply Sat_deg; exact HC | reflexivity].
    + destruct (adm_box_fam _ _ _ Had) as [Hk Hn]. destruct s1.
      * destruct (comp_sk X Y Hn (proj1 Had)) as [E _]. rewrite E. cbn.
        eexists; eexists. split; [|reflexivity]. intro f. apply PiReal_CR; [exact HSX|].
        intros a Ha. destruct (Hk a Ha) as [R [HR EY]]. rewrite EY.
        split; [apply Sat_kindL; exact HR | exists f; reflexivity].
      * destruct (proj1 Had) as [k [R [HR EX]]]. destruct (kdom_sk1 X k R HR EX) as [_ Hnd].
        destruct (comp_kk X Y Hn Hnd) as [E _]. rewrite E.
        refine (ex_intro _ (sarr (sk1 X) (sk2 X Y)) (ex_intro _ _ (conj _ eq_refl))).
        intro F. apply PiReal_CR; [exact HSX|].
        intros a Ha. destruct (Hk a Ha) as [R' [HR' EY]]. rewrite EY.
        split; [apply Sat_kindL; exact HR' | eexists; reflexivity].
  - (* Pi_lam_car *)
    intros X Y F Hadm _. destruct (adm_info X Y Hadm) as [[s1 [_ Hdg]] | [[_ [Hn [Hd _]]] | [_ [Hn [Hnd _]]]]].
    + destruct (comp_dg X Y Hdg) as [E [EL _]]. rewrite E, EL. reflexivity.
    + destruct (comp_sk X Y Hn Hd) as [E [EL _]]. rewrite E, EL. eexists; reflexivity.
    + destruct (comp_kk X Y Hn Hnd) as [E [EL _]]. rewrite E, EL. eexists; reflexivity.
  - (* Pi_beta *)
    intros X Y F a Hadm HF Ha. exact (beta_law X Y F a Hadm HF Ha).
  - (* Pi_app_car *)
    intros X Y b Hadm Hb. destruct (fam_up X Y Hadm) as [s2 HY]. split.
    + intros a Ha. destruct (adm_info X Y Hadm) as [[s1 [_ Hdg]] | [[_ [Hn [Hd Hk]]] | [_ [Hn [Hnd [_ Hk]]]]]].
      * destruct (comp_dg X Y Hdg) as [_ [_ EA]]. rewrite EA.
        destruct (Hdg a Ha) as [C [_ EY]]. rewrite EY, pick_deg. reflexivity.
      * destruct (comp_sk X Y Hn Hd) as [_ [_ EA]]. rewrite EA.
        destruct (Hk a Ha) as [R [_ EY]]. rewrite EY. eexists; reflexivity.
      * destruct (comp_kk X Y Hn Hnd) as [_ [_ EA]]. rewrite EA.
        destruct (Hk a Ha) as [R [_ EY]]. rewrite EY. eexists; reflexivity.
    + intros i a a' Ha Ha' _.
      assert (Hc : forall x, ccar X x -> ccar (Y x) (CappU X Y b x)).
      { intros x Hx. destruct (adm_info X Y Hadm) as [[s1 [_ Hdg]] | [[_ [Hn [Hd Hk]]] | [_ [Hn [Hnd [_ Hk]]]]]].
        - destruct (comp_dg X Y Hdg) as [_ [_ EA]]. rewrite EA.
          destruct (Hdg x Hx) as [C [_ EY]]. rewrite EY, pick_deg. reflexivity.
        - destruct (comp_sk X Y Hn Hd) as [_ [_ EA]]. rewrite EA.
          destruct (Hk x Hx) as [R [_ EY]]. rewrite EY. eexists; reflexivity.
        - destruct (comp_kk X Y Hn Hnd) as [_ [_ EA]]. rewrite EA.
          destruct (Hk x Hx) as [R [_ EY]]. rewrite EY. eexists; reflexivity. }
      exists s2, (Y a), (Y a'). split; [exact (HY a Ha)|]. split; [exact (HY a' Ha')|].
      split; [exact (Hc a Ha)|]. split; [exact (Hc a' Ha') | exact Logic.I].
  - (* Pi_lam_rlz *)
    intros X Y F t Hadm HF HR.
    assert (HR' : PiReal CV X Y t (CappU X Y (ClamD X Y F))).
    { apply (PiReal_ext X Y t F); [|exact HR]. intros a Ha. symmetry. apply beta_law; auto. }
    destruct (adm_info X Y Hadm) as [[s1 [_ Hdg]] | [[_ [Hn [Hd _]]] | [_ [Hn [Hnd _]]]]].
    + destruct (comp_dg X Y Hdg) as [E [EL EA]]. rewrite E, EL. split; [reflexivity|].
      unfold Creal. refine (PiReal_ext X Y t _ _ _ HR'). intros a Ha. rewrite EA. reflexivity.
    + destruct (comp_sk X Y Hn Hd) as [E [EL EA]]. rewrite E, EL.
      exists (unFun (sk2 X Y) (F (pick X))). split; [reflexivity|].
      unfold Creal. refine (PiReal_ext X Y t _ _ _ HR'). intros a Ha. rewrite EA, EL, unFun_vFun. reflexivity.
    + destruct (comp_kk X Y Hn Hnd) as [E [EL EA]]. rewrite E, EL.
      exists (fun g => unFun (sk2 X Y) (F (vFun (sk1 X) g))). split; [reflexivity|].
      unfold Creal. refine (PiReal_ext X Y t _ _ _ HR'). intros a Ha. rewrite EA, EL, unFun_vFun. reflexivity.
  - (* Pi_app_rlz *)
    intros X Y b t Hadm Hb Ht.
    destruct (adm_info X Y Hadm) as [[s1 [_ Hdg]] | [[_ [Hn [Hd _]]] | [_ [Hn [Hnd _]]]]].
    + destruct (comp_dg X Y Hdg) as [E [_ EA]]. rewrite E in Ht. destruct Ht as [_ Ht].
      unfold Creal in Ht. refine (PiReal_ext X Y t _ _ _ Ht). intros a Ha. rewrite EA. reflexivity.
    + destruct (comp_sk X Y Hn Hd) as [E [_ EA]]. rewrite E in Ht. destruct Ht as [f [-> Ht]].
      unfold Creal in Ht. refine (PiReal_ext X Y t _ _ _ Ht). intros a Ha. rewrite EA, unFun_vFun. reflexivity.
    + destruct (comp_kk X Y Hn Hnd) as [E [_ EA]]. rewrite E in Ht. destruct Ht as [F [-> Ht]].
      unfold Creal in Ht. refine (PiReal_ext X Y t _ _ _ Ht). intros a Ha. rewrite EA, unFun_vFun. reflexivity.
  - (* C21 *)
    intros i [|] s2 X X' _ _ HD; cbn.
    + tauto.
    + exfalso. destruct s2; cbn in HD.
      * destruct HD as [C [_ E]]. exact (deg_ne_KB C (eq_sym E)).
      * destruct HD as [k [R [_ E]]]. exact (kindL_ne_KB k R (eq_sym E)).
  - (* C22 *) intros. cbn. tauto.
  - (* C31 *)
    intros i s1 s2 s3 X Y X' Y' Hrl Had Had' [HcX HcY]. unfold crl in Hrl. subst s3.
    destruct s2; cbn; [exact Logic.I|].
    destruct (adm_box_fam _ _ _ Had) as [Hk Hn]. destruct (adm_box_fam _ _ _ Had') as [Hk' Hn'].
    destruct (Up_Sat _ _ (proj1 Had)) as [HX _]. destruct (Up_Sat _ _ (proj1 Had')) as [HX' _].
    assert (E2 : sk2 X Y = sk2 X' Y').
    { apply (sk2_eq X Y X' Y' Hk Hk' HX HX').
      intros a a' Ha Ha'. exact (HcY a a' Ha Ha' Logic.I). }
    destruct s1.
    + destruct (comp_sk X Y Hn (proj1 Had)) as [E _]. destruct (comp_sk X' Y' Hn' (proj1 Had')) as [E' _].
      rewrite E, E'. apply same_skel. exact E2.
    + destruct (proj1 Had) as [k [R [HR EX]]]. destruct (kdom_sk1 X k R HR EX) as [Hkd Hnd].
      destruct (proj1 Had') as [k' [R' [HR' EX']]]. destruct (kdom_sk1 X' k' R' HR' EX') as [Hkd' Hnd'].
      destruct (comp_kk X Y Hn Hnd) as [E _]. destruct (comp_kk X' Y' Hn' Hnd') as [E' _].
      rewrite E, E'. apply same_skel. f_equal; [|exact E2].
      destruct HcX as [k0 [R0 [R0' [F0 F0']]]]. destruct Hkd as [R1 [_ G1]]. destruct Hkd' as [R1' [_ G1']].
      rewrite G1 in F0. rewrite G1' in F0'.
      rewrite (kindL_inj_k _ _ _ _ F0), (kindL_inj_k _ _ _ _ F0'). reflexivity.
  - (* C32 *)
    intros. cbn. split; [intros _ a a' _ _ _; exact Logic.I | intros _; exact Logic.I].
  - (* cong_refl *)
    intros i [|] X HX; cbn; [exact Logic.I|]. destruct HX as [k [R [_ ->]]]. exists k, R, R. auto.
  - (* eqv_refl *) intros. exact Logic.I.
  - (* C0 *)
    intros [|] [|] Hn E; auto.
    + exfalso. apply Hn. exists CBox. cbn. exists sstar, SNrel. split; [intro f; exact CR_SN | reflexivity].
    + exfalso. cbn in E. exact (kindL_ne_KB _ _ (eq_sym E)).
Qed.

Corollary CC_SN0 : forall G a T, typ0 cax crl G a T -> SN a.
Proof. intros G a T H. apply (CC_SN G a T). apply typ0_typ. exact H. Qed.

(* anti-vacuity: a type-level beta-redex (uses rules ([],[],[]) and ([],*,* )) *)
Definition idK : tm := Lam (Srt CStar) (Srt CStar) (Var 0).
Definition polyT : tm := Pi (Srt CStar) (Var 0).
Definition redexK : tm := App (Srt CStar) (Srt CStar) idK polyT.

Lemma redexK_typed : typ0 cax crl [] redexK (Srt CStar).
Proof.
  assert (H0 : typ0 cax crl [] (Srt CStar) (Srt CBox)) by (constructor; [constructor | split; reflexivity]).
  assert (W1 : wf0 cax crl [Srt CStar]) by (econstructor; exact H0).
  assert (H1 : typ0 cax crl [Srt CStar] (Srt CStar) (Srt CBox)) by (constructor; [exact W1 | split; reflexivity]).
  assert (HK : typ0 cax crl [] (Pi (Srt CStar) (Srt CStar)) (Srt CBox))
    by (apply (o_pi cax crl _ _ _ CBox CBox CBox); [reflexivity | exact H0 | exact H1]).
  assert (Hid : typ0 cax crl [] idK (Pi (Srt CStar) (Srt CStar))).
  { apply (o_lam cax crl _ _ _ _ CBox HK). exact (o_var cax crl _ 0 (Srt CStar) W1 eq_refl). }
  assert (HP : typ0 cax crl [] polyT (Srt CStar)).
  { apply (o_pi cax crl _ _ _ CBox CStar CStar); [reflexivity | exact H0 |].
    exact (o_var cax crl _ 0 (Srt CStar) W1 eq_refl). }
  exact (o_app cax crl _ _ _ _ _ Hid HP).
Qed.

Lemma redexK_steps : step redexK polyT.
Proof. apply (st_beta (Srt CStar) (Srt CStar) (Var 0) polyT). Qed.

Lemma redexK_SN : SN redexK.
Proof. exact (CC_SN0 _ _ _ redexK_typed). Qed.

