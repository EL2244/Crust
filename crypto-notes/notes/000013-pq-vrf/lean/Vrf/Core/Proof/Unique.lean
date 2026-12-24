import Vrf.Core.Proof.Requests
import Vrf.Core.Proof.Recode
import Vrf.Core.Proof.Tables
/-! # Forks, single candidates and grades -/
noncomputable section
namespace Vrf.Core.Proof
open Classical Common
open Quantum (Tabled)
open scoped ENNReal
variable {Q Y α β : Type} {R : Q → Type}

theorem pr_le_fixed {E : Env Q R} (hE : Tabled E fun _ => true) {p p' : Prog Q R Prop}
    (h : ∀ g, (Env.fixed g).Pr p ≤ (Env.fixed g).Pr p') : E.Pr p ≤ E.Pr p' := pr_le hE fun g => by
  simpa only [Env.Pr, Env.law_fixed, ENNReal.toReal_le_toReal (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)] using h g
theorem agree_eval (g) {p : Prog Q R α} (h : NoDraw p) : Agree (.fixed g) p (pure (Hop.eval g p)) :=
  (agreeFixed _ _ _ g _ _).2 (Hop.fixed_eval g h)
theorem leaves_eval (g) {P : α → Prop} {p : Prog Q R α} (n : NoDraw p) (h : Leaves P p) : P (Hop.eval g p) := by
  induction p with
  | ret a => exact h
  | draw _ _ _ => exact n.elim
  | ask x k ih => exact ih _ (n _) (h _)
theorem bind_congr_leaves {P : α → Prop} {p : Prog Q R α} (h : Leaves P p) {f f' : α → Prog Q R β} (e : ∀ a, P a → f a = f' a) :
    p >>= f = p >>= f' := by
  induction p with
  | ret a => exact e a h
  | draw l k ih => exact congrArg (Prog.draw l) (funext fun b => ih b (h b))
  | ask x k ih => exact congrArg (Prog.ask x) (funext fun r => ih r (h r))
theorem anyOf_pure (l : List α) (P : α → Prop) : anyOf l (fun a => (pure (P a) : Prog Q R Prop)) = pure (∃ a ∈ l, P a) := by
  induction l with
  | nil => simp [anyOf]
  | cons a l ih => exact (congrArg (· >>= fun w => pure (P a ∨ w)) ih).trans (by simp)
theorem anyOf_mono (l : List α) (p : α → Prog Q R β) {P P' : α → β → Prop} (i : ∀ a b, P a b → P' a b) :
    (anyOf l fun a => P a <$> p a).Below (anyOf l fun a => P' a <$> p a) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    show Prog.Below ((_ <$> _) >>= _) ((_ <$> _) >>= _)
    rw [bind_map_left, bind_map_left]
    exact Prog.Below.right _ fun b => below_or ih (i a b)
theorem below_drop (p : Prog Q R α) (P : Prop) : (p >>= fun _ => pure P).Below (pure P) := fun _ _ _ => by
  simp only [mean_lawWith_seq, mean_lawWith_pure, mean_const, le_refl]

/-! ## Forks -/
theorem ring_below {S : Ring Q R} (t : S.PK → S.In → Option S.Out) (K : List S.PK) (x : S.In) (l : List S.Claim)
    (h : ∀ c ∈ l, c.2.1 = x ∧ c.1 ⊆ K) : ((fun v => ∃ y, some y ∈ v ∧ ∀ k ∈ K, t k x ≠ some y) <$> l.mapM S.check).Below
      (anyOf l fun c => (fun v => v ≠ none ∧ ¬ ∃ k ∈ c.1, v = t k c.2.1) <$> S.check c) := by
  induction l with
  | nil => exact Prog.Below.pure (by simp)
  | cons c l ih =>
    show Prog.Below _ ((_ <$> _) >>= _)
    rw [List.mapM_cons, _root_.map_bind, bind_map_left]
    refine Prog.Below.right _ fun v => .trans ?_ (below_or (ih fun c m => h c (List.mem_cons_of_mem _ m))
      (P := ∃ y, v = some y ∧ ∀ k ∈ K, t k x ≠ some y) ?_)
    · rw [_root_.map_bind, bind_map_left]
      refine Prog.Below.right _ fun w => Prog.Below.pure fun ⟨y, m, u⟩ => ?_
      exact (List.mem_cons.1 m).imp (fun e => ⟨y, e.symm, u⟩) fun m => ⟨y, m, u⟩
    · rintro ⟨y, rfl, u⟩
      obtain ⟨e, s⟩ := h c List.mem_cons_self
      exact ⟨nofun, fun ⟨k, m, z⟩ => u k (s m) (e ▸ z.symm)⟩
theorem forksAreWrong : Laws.ForksAreWrong := fun Q R E hE => by
  refine ⟨fun S T A => pr_le_fixed hE fun g => ?_, fun T t A => pr_le_fixed hE fun g => ?_, fun S T A => pr_le_fixed hE fun g => ?_⟩
  · have e (B) : S.wrong (.fixed g) T B = (Env.fixed g).Pr (B () >>= fun l => anyOf l fun c => S.verify c.1 c.2.1 c.2.2 >>= fun v =>
        pure (Hop.eval g (T.at' c.1 c.2.1)) >>= fun t => pure (v ≠ none ∧ v ≠ t)) :=
      Agree.pr (Agree.after _ fun l => Agree.anyOf l fun c => Agree.after _ fun v =>
        (agree_eval g (T.plain c.1 c.2.1)).bind fun _ => Agree.refl _)
    show _ ≤ S.wrong _ T _
    rw [e, Verifier.pair, thenDo_run, LawfulMonad.bind_assoc]
    refine Prog.Below.pr (Prog.Below.right _ fun ⟨c, p⟩ => ?_) _
    simp only [anyOf, List.foldr, pure_bind, LawfulMonad.bind_assoc]
    refine Prog.Below.right _ fun v => Prog.Below.right _ fun w => Prog.Below.pure fun ⟨a, b, d⟩ => ?_
    by_contra n
    simp only [not_or, not_and, not_not] at n
    exact d ((n.1 a).trans (n.2.1 b).symm)
  · have e : T.wrong (.fixed g) t A = (Env.fixed g).Pr ((A ()).serve T.desk ([], []) >>= fun r => anyOf r.2.2 fun c =>
        (· ≠ some c.2.2) <$> pure (Hop.eval g (t.at' c.1 c.2.1))) :=
      Agree.pr (Agree.after ((A ()).serve T.desk ([], [])) fun r => Agree.anyOf r.2.2 fun c => (agree_eval g (t.plain c.1 c.2.1)).map _)
    show _ ≤ T.wrong _ t _
    rw [e]
    refine Prog.Below.pr (Prog.Below.right ((A ()).serve T.desk ([], [])) fun r => ?_) _
    simp only [map_pure, anyOf_pure]
    refine Prog.Below.pure fun ⟨k, x, y, y', a, b, d⟩ => ?_
    by_contra n
    simp only [not_exists, not_and, not_not] at n
    exact d (Option.some.inj ((n _ a).symm.trans (n _ b)))
  · have e : S.wrong (.fixed g) T A = (Env.fixed g).Pr (A () >>= fun l => anyOf l fun c => S.check c >>= fun v =>
        (anyOf c.1 fun k => (v = ·) <$> pure (Hop.eval g (T.at' k c.2.1))) >>= fun w => pure (v ≠ none ∧ ¬ w)) :=
      Agree.pr (Agree.after _ fun l => Agree.anyOf l fun c => Agree.after _ fun v =>
        (Agree.anyOf c.1 fun k => (agree_eval g (T.plain k c.2.1)).map _).bind fun _ => Agree.refl _)
    show _ ≤ S.wrong _ T _
    rw [e]
    refine Prog.Below.pr (Prog.Below.right _ fun l => ?_) _
    simp only [map_pure, anyOf_pure, bind_pure_comp]
    by_cases h : ∃ x, ∀ c ∈ l, c.2.1 = x
    · obtain ⟨x, hx⟩ := h
      refine .trans (Prog.Below.map _ fun v h => ?_) (ring_below (fun k x => Hop.eval g (T.at' k x)) (l.flatMap (·.1)) x l
        fun c m => ⟨hx c m, fun k z => List.mem_flatMap.2 ⟨c, m, z⟩⟩)
      by_contra n
      simp only [not_exists, not_and, not_forall, not_not] at n
      refine h.2.not_ge ((Finset.card_le_card_of_injOn some (t := (l.flatMap (·.1)).toFinset.image fun k => Hop.eval g (T.at' k x))
        (fun y m => ?_) (Option.some_injective _).injOn).trans Finset.card_image_le)
      obtain ⟨k, mk, e⟩ := n y (by simpa using m)
      exact Finset.mem_coe.2 (Finset.mem_image.2 ⟨k, List.mem_toFinset.2 mk, e⟩)
    · simp only [h, false_and, ← bind_pure_comp]
      exact (below_drop _ _).trans (below_false _)

/-! ## Single candidates -/
theorem only_eq {m : Finset Y} {y : Y} : Verifier.only m = some y ↔ m = {y} := by
  unfold Verifier.only
  split_ifs with h
  · rw [Option.some.injEq]
    exact ⟨fun e => e ▸ h.choose_spec, fun e => Finset.singleton_injective (h.choose_spec.symm.trans e)⟩
  · exact ⟨nofun, fun e => absurd ⟨y, e⟩ h⟩
theorem singleCandidates : Laws.SingleCandidates := fun Q R S E => by
  refine ⟨fun A => ?_, fun T => ⟨fun k x => Hop.leaves_map _ fun o => by cases o <;> simp, fun A => ?_⟩, fun M hM A => ?_⟩
  · refine congrArg E.Pr (bind_congr fun ⟨c, p⟩ => bind_congr fun v => bind_congr fun w => congrArg pure (propext ?_))
    cases v <;> cases w <;> simp [Verifier.seen]
  · refine congrArg E.Pr (bind_congr fun l => congrArg (anyOf l) (funext fun c => bind_congr fun v =>
      (Law.map_bind _ _ _).trans (congrArg (T.at' c.1 c.2.1).bind (funext fun t => congrArg pure (propext ?_)))))
    cases v <;> cases t <;> simp [Verifier.seen]
  · refine congrArg E.Pr (bind_congr fun l => congrArg (anyOf l) (funext fun c => bind_congr fun v =>
      .trans ?_ (Law.map_bind _ _ _).symm))
    refine bind_congr_leaves (hM c.1 c.2.1) fun m hm => congrArg pure (propext ?_)
    rcases v with _ | y
    · simp [Verifier.seen]
    · simp only [Verifier.seen, Option.elim, Finset.singleton_nonempty, Finset.disjoint_singleton_left, true_and, ne_eq, reduceCtorEq,
        not_false_eq_true, eq_comm (a := some y), only_eq]
      exact not_congr ⟨fun h => Finset.eq_singleton_iff_unique_mem.2 ⟨h, fun z hz => Finset.card_le_one.1 hm z hz y h⟩, fun e => by simp [e]⟩

/-! ## Grades -/
section
variable (S : Scheme Q R) (x : S.In) (a : S.Aux)
/-- An honest run under a new key: the output, and the verdict if there is a proof. -/
def honest : Prog Q R (Option S.Out × Option (Option S.Out)) := do
  let k ← S.keygen; let y ← S.eval k.1 k.2 x; let r ← S.prove k.1 k.2 x a
  r.1.1.elim (pure (y, none)) fun p => (fun v => (y, some v)) <$> S.verify k.1 x p
theorem gapAt_eq (E : Env Q R) : S.gapAt E x a = E.Pr ((fun r => ∀ v ∈ r.2, v = none ∨ v ≠ r.1) <$> honest S x a) := by
  simp only [Scheme.gapAt, Scheme.fails, honest, _root_.map_bind]
  refine congrArg E.Pr (bind_congr fun k => bind_congr fun y => bind_congr fun r => ?_)
  cases r.1.1 <;> simp
theorem gapAt_refusing (E : Env Q R) (list : S.Out → Finset Y) : (S.refusing list).gapAt E x a = E.Pr ((fun r => ∀ v ∈ r.2,
    Verifier.only (S.seen list v) = none ∨ Verifier.only (S.seen list v) ≠ Verifier.only (S.seen list r.1)) <$> honest S x a) := by
  simp only [Scheme.gapAt, Scheme.fails, honest, _root_.map_bind, bind_map_left]
  refine congrArg E.Pr (bind_congr fun k => bind_congr fun y => bind_congr fun r => ?_)
  cases r.1.1 <;> simp
end
theorem grades : Laws.Grades := fun Q Y R S => by
  refine ⟨fun E M η h => ⟨Finset.singleton_injective, h.1, fun k x p => ?_, fun x a => ⟨h.2 x a, le_trans ?_ (h.2 x a)⟩⟩,
    fun E list M η δ L h => ⟨⟨h.2.1, fun x a => ?_⟩, fun A => ?_⟩, fun ν M inner a δ hδ st inj loc h => ⟨by linarith, st, inj, loc, fun g k x => ?_,
    fun x => ?_⟩, fun E list M A hE hM => pr_le_fixed hE fun g => ?_⟩
  · simpa using Hop.leaves_map (f := id) (P := fun v => (S.seen ({·}) v).card ≤ 1) (S.verify k x p) fun v => by
      cases v <;> simp [Verifier.seen]
  · refine Prog.Below.pr (Prog.Below.right _ fun k => ?_) E
    rw [← bind_pure_comp]
    refine Prog.Below.right _ fun y => ?_
    rcases y with _ | y
    · refine below_true _ (Hop.leaves_bind (Hop.leaves_true _) fun r _ => ?_)
      cases r.1.1
      exacts [rfl, Hop.leaves_map _ fun v => Classical.em _]
    · simpa [Verifier.seen] using below_false _
  · rw [gapAt_refusing]
    refine (Env.pr_le_add_of_imp E (honest S x a) (B := fun r => ∀ v ∈ r.2, v = none ∨ v ≠ r.1) (C := fun r => (S.seen list r.1).card ≠ 1)
      fun r _ u => ?_).trans (add_le_add ?_ (le_trans ?_ (h.2.2.2 x a).2))
    · by_contra n
      simp only [not_or, not_forall, not_not] at n
      obtain ⟨⟨v, m, -, e⟩, c⟩ := n
      obtain ⟨y, c⟩ := Finset.card_eq_one.1 c
      simpa [e, only_eq.2 c] using u v m
    · rw [← gapAt_eq]; exact (h.2.2.2 x a).1
    · refine Prog.Below.pr ?_ E
      simp only [honest, _root_.map_bind]
      refine Prog.Below.right _ fun k => ?_
      rw [← bind_pure_comp]
      refine Prog.Below.right _ fun y => .trans (Prog.Below.right _ fun r => ?_) (below_drop _ _)
      cases r.1.1
      · rfl
      · simpa only [Option.elim, Functor.map_map, ← bind_pure_comp, LawfulMonad.bind_assoc, pure_bind] using below_drop _ _
  · refine Prog.Below.pr (Prog.Below.right _ fun l => ?_) E
    have := anyOf_mono l (fun c : S.Claim => do let v ← S.verify c.1 c.2.1 c.2.2; let m ← M.at' c.1 c.2.1; pure (v, m))
      (P := fun _ r => (Verifier.seen (S.refusing list).toVerifier ({·}) (Verifier.only (S.seen list r.1))).Nonempty ∧
        Disjoint (Verifier.seen (S.refusing list).toVerifier ({·}) (Verifier.only (S.seen list r.1))) r.2)
      (P' := fun _ r => (S.seen list r.1).Nonempty ∧ Disjoint (S.seen list r.1) r.2) fun _ r u => by
        rcases e : Verifier.only (S.seen list r.1) with _ | y
        · rw [e] at u; exact absurd u.1 Finset.not_nonempty_empty
        · rw [e] at u; rwa [only_eq.1 e]
    simpa only [_root_.map_bind, map_pure, bind_map_left] using this
  · have : 1 - δ ≠ 0 := by linarith
    rw [show (1 + δ / (1 - δ)) * (1 - δ) = 1 by field_simp; ring, ENNReal.ofReal_one]
    refine mean_le_one _ fun u => ?_
    rw [Hop.fixed_eval _ (M.plain k x), mean_pure]
    exact_mod_cast leaves_eval _ (M.plain k x) (h.1 k x)
  · set p := (do S.finds [a] (← S.keygen) x : Prog Q R _)
    have b : (Env.random ν).Pr (Not <$> (Finset.Nonempty <$> p)) ≤ δ := by
      refine le_trans (pr_le (whole_tabled (whole_random ν) _) fun g => ?_) (h.2 x a)
      simp only [← mean_ind_true, p, Scheme.finds, Scheme.fails, List.foldr, _root_.map_bind, Hop.fixed_bind, mean_bind, map_pure,
        Hop.fixed_pure, mean_pure]
      refine mean_mono _ fun k _ => le_mean _ fun y _ => mean_mono _ fun r _ => ?_
      rcases r.1.1 with _ | π
      · simp [Hop.fixed_pure]
      · simp only [Option.elim, Hop.fixed_map, mean_map]
        exact mean_mono _ fun v _ => ind_mono (by cases v <;> simp)
    rw [Env.pr_not] at b
    refine (ENNReal.ofReal_le_ofReal (by linarith)).trans (((Env.random ν).ofReal_pr (Finset.Nonempty <$> p)).le.trans ?_)
    rw [Env.law_map, ← mean_ind_true, mean_map]
    refine mean_mono _ fun m _ => ?_
    by_cases e : m.Nonempty
    · rw [ind_pos e]; exact_mod_cast e.card_pos
    · simp [ind_neg e]
  · have e (B) : S.escapes (.fixed g) list M B = (Env.fixed g).Pr (B () >>= fun l => anyOf l fun c => S.verify c.1 c.2.1 c.2.2 >>= fun v =>
        pure (Hop.eval g (M.at' c.1 c.2.1)) >>= fun m => pure ((S.seen list v).Nonempty ∧ Disjoint (S.seen list v) m)) :=
      Agree.pr (Agree.after _ fun l => Agree.anyOf l fun c => Agree.after _ fun v =>
        (agree_eval g (M.plain c.1 c.2.1)).bind fun _ => Agree.refl _)
    show _ ≤ S.escapes _ list M _
    rw [e, Verifier.pair, thenDo_run, LawfulMonad.bind_assoc]
    refine Prog.Below.pr (Prog.Below.right _ fun ⟨c, p⟩ => ?_) _
    simp only [anyOf, List.foldr, pure_bind, LawfulMonad.bind_assoc]
    refine Prog.Below.right _ fun v => Prog.Below.right _ fun w => Prog.Below.pure fun ⟨a, b, d⟩ => ?_
    by_contra n
    simp only [not_or, not_and] at n
    obtain ⟨y, y1, y2⟩ := Finset.not_disjoint_iff.1 (n.1 a)
    obtain ⟨z, z1, z2⟩ := Finset.not_disjoint_iff.1 (n.2.1 b)
    exact Finset.disjoint_left.1 d y1 (Finset.card_le_one.1 (leaves_eval g (M.plain _ _) (hM c.1 c.2.1)) y y2 z z2 ▸ z1)
end Vrf.Core.Proof
