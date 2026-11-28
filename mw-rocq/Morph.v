(* PTS morphisms: a map of sorts that sends axioms to axioms and rules to rules preserves labeled
   typing and commutes with tight beta, hence reflects strong normalization. *)
From Stdlib Require Import List FunctionalExtensionality.
From MW Require Import Syntax.
Import ListNotations.

Section Morph.
Context {sA sB : Type} (phi : sA -> sB).

Fixpoint smap (t : term sA) : term sB :=
  match t with
  | Srt s => Srt (phi s)
  | Var n => Var n
  | Pi A B => Pi (smap A) (smap B)
  | Lam A B b => Lam (smap A) (smap B) (smap b)
  | App A B a c => App (smap A) (smap B) (smap a) (smap c)
  end.

Lemma smap_ren (t : term sA) : forall xi, smap (ren xi t) = ren xi (smap t).
Proof. induction t; intros; cbn; rewrite ?IHt1, ?IHt2, ?IHt3, ?IHt4; reflexivity. Qed.

Lemma smap_up (sg : nat -> term sA) : (fun n => smap (up sg n)) = up (fun n => smap (sg n)).
Proof. apply functional_extensionality; intros [|n]; cbn; [reflexivity | apply smap_ren]. Qed.

Lemma smap_subst (t : term sA) : forall sg, smap (subst sg t) = subst (fun n => smap (sg n)) (smap t).
Proof. induction t; intros; cbn; rewrite ?IHt1, ?IHt2, ?IHt3, ?IHt4, ?smap_up; reflexivity. Qed.

Lemma smap_beta (c b : term sA) : smap (subst (beta c) b) = subst (beta (smap c)) (smap b).
Proof. rewrite smap_subst. f_equal. apply functional_extensionality; intros [|n]; reflexivity. Qed.

Lemma smap_step (t u : term sA) : step t u -> step (smap t) (smap u).
Proof.
  induction 1; cbn; [rewrite smap_beta; apply st_beta | ..]; constructor; assumption.
Qed.

Lemma smap_red (t u : term sA) : red t u -> red (smap t) (smap u).
Proof. induction 1; [constructor | econstructor; [apply smap_step; eassumption | assumption]]. Qed.

Lemma SN_smap (t : term sA) : SN (smap t) -> SN t.
Proof.
  intro H. remember (smap t) as t' eqn:E. revert t E.
  induction H as [t' _ IH]; intros t ->. constructor. intros u Hu.
  exact (IH _ (smap_step _ _ Hu) u eq_refl).
Qed.

Variables (ax : sA -> sA -> Prop) (rl : sA -> sA -> sA -> Prop).
Variables (ax' : sB -> sB -> Prop) (rl' : sB -> sB -> sB -> Prop).
Hypothesis Hax : forall s1 s2, ax s1 s2 -> ax' (phi s1) (phi s2).
Hypothesis Hrl : forall s1 s2 s3, rl s1 s2 s3 -> rl' (phi s1) (phi s2) (phi s3).

Theorem smap_typ G t T : typ ax rl G t T -> typ ax' rl' (map smap G) (smap t) (smap T).
Proof.
  intro H.
  apply (typ_mut ax rl (fun G t T => typ ax' rl' (map smap G) (smap t) (smap T))
                       (fun G => wf ax' rl' (map smap G))); intros; cbn in *.
  - constructor; [assumption | apply Hax; assumption].
  - unfold lift. rewrite smap_ren. apply t_var; [assumption|].
    match goal with E : nth_error _ _ = Some _ |- _ => rewrite nth_error_map, E; reflexivity end.
  - econstructor; [apply Hrl; eassumption | eassumption | eassumption].
  - econstructor; eassumption.
  - rewrite smap_beta. econstructor; eassumption.
  - econstructor; [eassumption | eassumption |].
    match goal with E : red _ _ \/ red _ _ |- _ => destruct E; [left | right]; apply smap_red; assumption end.
  - constructor.
  - econstructor; eassumption.
  - exact H.
Qed.

(* SN of the target transfers back along the morphism *)
Theorem SN_morph : (forall G a T, typ ax' rl' G a T -> SN a) -> forall G a T, typ ax rl G a T -> SN a.
Proof. intros HSN G a T H. apply SN_smap. exact (HSN _ _ _ (smap_typ _ _ _ H)). Qed.

End Morph.
