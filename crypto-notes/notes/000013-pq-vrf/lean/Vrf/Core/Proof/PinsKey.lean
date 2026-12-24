import Vrf.Core.Proof.PinsBase
import Vrf.Core.Statement.PinsScheme
import Vrf.Core.Statement.PinsGroup
/-! # Pins on verifiers, grades and hard problems -/
noncomputable section
namespace Vrf.Core.Pins
open Classical Common Quantum Matrix
open scoped ENNReal
variable {Q α β : Type} {R : Q → Type}

theorem anyKey : AnyKey := by
  intro K X P Y Z v k k' x x' p p' l S
  refine ⟨fun t => ?_, ?_, ?_, fun T => ?_, fun want => ?_, fun list => ⟨fun m => ?_, ?_⟩⟩
  · simp only [Verifier.wrong, S, truth, pure_bind, anyOf_pure]
    refine sure _ (exists_congr fun c => and_congr_right fun _ => ?_)
    cases v c.1 c.2.1 c.2.2 <;> simp [eq_comm]
  · refine sure _ ?_; cases v k x p <;> cases v k x p' <;> simp
  · refine sure _ ?_; cases v k x p <;> cases v k' x' p' <;> simp [eq_comm, ← not_and_or]
  · refine sure _ ?_; cases v k x p <;> simp
  · have (l : List (K × X × P)) : l.foldr (fun c (w : Closed _) => do
        let u ← S.verify c.1 c.2.1 c.2.2; pure ((u.map (c.1, c.2.1, ·)).toList ++ (← w))) (pure []) =
        pure (l.filterMap fun c => (v c.1 c.2.1 c.2.2).map (c.1, c.2.1, ·)) := by
      induction l with
      | nil => rfl
      | cons c l ih => rw [List.foldr_cons, ih, List.filterMap_cons]; cases h : v c.1 c.2.1 c.2.2 <;> simp [S, h]
    exact (congrArg (fun u => Sure (Env.closed.Pr (want <$> u)) _) (this l)).mpr (sure _ .rfl)
  · simp only [Verifier.escapes, S, menu, pure_bind, anyOf_pure]
    refine sure _ (exists_congr fun c => and_congr_right fun _ => ?_)
    cases v c.1 c.2.1 c.2.2 <;> simp [Verifier.seen, Finset.disjoint_left, Finset.nonempty_iff_ne_empty]
  · refine sure _ ?_
    cases v k x p <;> cases v k x p' <;> simp [Verifier.seen, Finset.disjoint_left, Finset.nonempty_iff_ne_empty]

theorem late_rest {V : Verifier Empty Nothing} {m N χ last} (l : List ((Fin m → V.PK) × N)) (a : α) (f : V.Fixed m N) :
    (makes (R := V.Fixes m N) (l.map .inr) a).serve (V.late χ last).host (some f) = pure (a, some f) := by
  induction l with
  | nil => rfl
  | cons x l ih => exact ih
theorem each_two (l : PMF α) : each 2 (fun _ => l) = l.bind fun a => l.map fun b => ![a, b] := by
  simp only [each, pure_bind]
  exact congrArg l.bind (funext fun a => (PMF.bind_bind ..).trans (congrArg l.bind (funext fun b => PMF.pure_bind _ _)))
theorem late : Late := by
  refine ⟨fun K X P Y N v m f l xs want y p => ?_, ?_⟩
  · intro S ok A
    have run (last) : (S.late (.pure xs) last).run A () = sample (.pure xs) >>= fun x =>
        if Function.Injective fun i => (f.1 i, x i) then last (f, x) (p x) else pure False := by
      simp only [Code.run, A, right_call, serve_seq, serve_call]
      refine congrArg (Prog.draw _) (funext fun x => ?_)
      exact congrArg (Prog.bind · _) (late_rest l (p x) (f, x))
    refine ⟨?_, ?_, (pr_zero _ False).2 id⟩
    · rw [Verifier.steers, run, pr_point]
      split_ifs with h
      · simp only [S, elim_pure, each_pure, map_pure]
        refine sure _ ⟨fun w => ⟨h, ?_⟩, fun w => ?_⟩ <;> convert (by first | exact w.2 | exact w) using 2 <;> cases p xs _ <;> rfl
      · exact sure _ ⟨False.elim, fun w => h w.1⟩
    · rw [Verifier.allowed, run, pr_point]
      split_ifs with h
      · have : each m (fun _ => PMF.pure y) = PMF.pure fun _ => y := by ext u; simp [each_apply, funext_iff, Finset.prod_ite_zero]
        rw [this, ← bind_pure_comp, pr_point]; exact sure _ (by simp [ok, h])
      · exact sure _ ⟨False.elim, fun w => h w.1⟩
  · have e (a b : Bool) : (∃ s : Set (Fin 2), (0 ∈ s) ∧ (if 0 ∈ s then some a else none) = if 1 ∈ s then some b else none) ↔ a = b :=
      ⟨fun ⟨s, h, e⟩ => by split_ifs at e; simp_all, fun h => ⟨.univ, by simp [h]⟩⟩
    simp [Verifier.allowed, Verifier.steers, elim_pure, each_pure, Verifier.late, Code.run, ← bind_pure_comp, pr_point, Function.Injective, each_two, pr_bound, pr_mapped,
      pr_bit, pr_pure, e, Subsingleton.elim (α := Fin 1) _ 0]

theorem pr_le (P : Prop) {δ : ℝ} (h : 0 ≤ δ) : Env.closed.Pr (pure P) ≤ δ ↔ 1 ≤ δ ∨ ¬ P := by rw [pr_pure]; split_ifs <;> simp [*]
theorem limits : Limits := by
  intro X Y Z y v η δ hη hδ
  have gap (x) {δ : ℝ} (h : 0 ≤ δ) : (plain y v).gapAt .closed x () ≤ δ ↔ 1 ≤ δ ∨ (v x ≠ none ∧ v x = y x) :=
    (pr_le _ h).trans (by simp [not_or])
  refine ⟨fun m => and_congr ⟨fun h => h (), fun h _ => h⟩ ?_, fun list m L => and_congr_right fun _ =>
    and_congr ⟨fun h => h (), fun h _ => h⟩ (and_congr ?_ ?_)⟩
  · simp only [Unique.forall_iff, gap _ hδ, forall_or_left]
  · refine ⟨fun h x u hu => ?_, fun h _ x _ => ?_⟩
    · have := h () x (); change ((plain y v).seen list (v x)).card ≤ L at this; rwa [hu] at this
    · change ((plain y v).seen list (v x)).card ≤ L
      cases e : v x; exacts [Nat.zero_le _, h x _ e]
  · simp only [Unique.forall_iff, gap _ hη, forall_and, forall_or_left]
    refine and_congr_right fun _ => Iff.trans (forall_congr' fun x => (pr_le _ hδ).trans (or_congr_right ?_)) forall_or_left
    cases y x <;> simp [Verifier.seen]
theorem counts : Counts := by
  refine ⟨⟨fun h => (by cases h () 0 0 true), fun _ _ _ _ => rfl, fun _ _ _ _ _ _ _ _ _ h => ⟨h.2.1, h.2.2.1, h.2.2.2.1⟩⟩, fun s ε => ?_⟩
  intro C
  have m : gated.Mean (fun _ _ => ()) (fun _ => bit) ((1 + ε) * s) ↔ 1 ≤ (1 + ε) * s := by
    have h (g : Unit → Bool) : Common.mean bit (fun u => Common.mean (fixed (@Function.update _ _ (fun _ _ => propDecidable _) g () u) (gated.at' () ())) (·.card)) = 1 := by
      simp [gated, ← bind_pure_comp, ← Prog.ask_eq, Prog.pure_eq, fixed, mean_unif, ENNReal.div_self]
    exact ⟨fun u => ENNReal.one_le_ofReal.1 ((h fun _ => true) ▸ u (fun _ => true) () ()),
      fun u g _ _ => (h g).le.trans (ENNReal.one_le_ofReal.2 u)⟩
  have st : gate.Stateless := fun _ _ _ _ => rfl
  have inj : Function.Injective (Function.uncurry fun (_ _ : Unit) => ()) := fun _ _ _ => Subsingleton.elim _ _
  have loc : gated.Local fun _ _ => () := fun _ _ _ _ _ _ h => (h rfl).elim
  refine ⟨?_, fun l hl => ?_⟩
  · simp only [C, Scheme.Counted, m, st, inj, loc, Env.law_random]
    simp [Scheme.finds, ← bind_pure_comp, ← Prog.ask_eq, Prog.pure_eq, Prog.ret_seq, Prog.ask_seq, lazy, mean_unif, ENNReal.div_self, and_comm]
  · have h : ENNReal.ofReal s ≤ 2⁻¹ ↔ s ≤ 2⁻¹ := by
      rw [ENNReal.ofReal_le_iff_le_toReal (by simp)]; simp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl <;> simp only [C, Scheme.Counted, m, st, inj, loc, Env.law_random] <;>
      simp [Scheme.finds, ← bind_pure_comp, ← Prog.ask_eq, Prog.pure_eq, Prog.ret_seq, Prog.ask_seq, lazy, mean_unif, h, and_comm]
theorem locals : Locals := by
  refine ⟨fun f => ⟨fun h => funext fun x => by_contra fun n => ?_, ?_⟩, fun s => ⟨fun h => ?_, fun h g _ x => ?_⟩⟩
  · have := h (fun _ => false) () x () (f x) true fun e => n (Prod.mk.inj e).2
    have := congrArg PMF.support this
    simp [← bind_pure_comp, ← Prog.ask_eq, Prog.pure_eq, fixed] at this
  · rintro rfl g _ x _ x' u n
    have : x ≠ x' := fun e => n (e ▸ rfl)
    simp [← bind_pure_comp, ← Prog.ask_eq, Prog.pure_eq, fixed, this]
  · simpa [← bind_pure_comp, ← Prog.ask_eq, Prog.pure_eq, fixed] using h (fun _ => true) () true
  · refine mean_le _ fun _ _ => mean_le _ fun m _ => le_trans ?_ (ENNReal.ofReal_le_ofReal h)
    simpa using Finset.card_le_univ m
theorem forms : Forms := by
  refine ⟨fun g x p => ⟨?_, rfl⟩, fun _ _ => rfl, by simp [System.mark, System.markTest], fun f k => ⟨fun h => ?_, ?_⟩,
    fun _ _ => .rfl, ?_, fun ε => ?_⟩
  · cases p <;> rfl
  · have (t : ℕ) : f t = t ∧ 1 ≤ k := by
      obtain ⟨p, pl, e⟩ := h (.inl ()) (t, []) rfl
      cases p with
      | ret _ => cases e
      | draw _ _ => cases e
      | ask x r =>
        obtain ⟨rfl, e⟩ := Prog.ask.inj e
        have := congrFun (eq_of_heq e) true
        cases hr : r true <;> rw [hr] at this
        · exact ⟨(Prod.mk.inj (Prod.mk.inj (Prog.ret.inj this)).2).1, pl.2.1⟩
        all_goals cases this
    exact ⟨funext fun t => (this t).1, (this 0).2⟩
  · rintro ⟨rfl, hk⟩ (x | _ | a | p) s h
    exacts [⟨.ask (.inl x) .ret, ⟨rfl, hk, fun _ => trivial⟩, rfl⟩, (by cases h), a.elim, p.elim]
  · simp [Core.mass, PMF.uniformOfFintype_apply]
  · simp [Spread, PMF.uniformOfFintype_apply]
theorem hashedTag : HashedTag := fun _ _ _ => ⟨by simp [outer, left, right, ← bind_pure_comp, ← Prog.ask_eq, Prog.pure_eq]; rfl, rfl, rfl⟩

theorem anyRing : AnyRing := by
  intro K X Y P v k p l S
  refine ⟨fun t => ?_, ?_, fun T c _ => ?_⟩
  · simp only [Ring.wrong, Ring.check, S, truth, pure_bind, map_pure, anyOf_pure]
    refine sure _ (exists_congr fun c => and_congr_right fun _ => ?_)
    cases v c.1 c.2.1 c.2.2.2 <;> simp [eq_comm]
  · have : l.mapM S.check = pure (l.map fun c => v c.1 c.2.1 c.2.2.2) := List.mapM_pure
    simp only [Ring.exceeds, pure_bind, this]
    refine sure _ (and_congr_right fun _ => ?_)
    rw [← Set.ncard_coe_finset, ← Set.ncard_coe_finset]
    congr! 2 <;> ext <;> simp <;> rfl
  · refine sure _ ?_; cases v c.1 c.2.1 c.2.2.2 <;> simp [and_comm]
theorem shown_pure {γ : Type} (l : List α) (f : α → Option β) (g : α → β → γ) : l.foldr (fun c (w : Prog Q R _) => do
    let u ← pure (f c); pure ((u.map (g c)).toList ++ (← w))) (pure []) = pure (l.flatMap fun c => ((f c).map (g c)).toList) := by
  induction l with
  | nil => rfl
  | cons c l ih => rw [List.foldr_cons, ih]; rfl
theorem anyProgram : AnyProgram := by
  intro Q K X P Y Z R E v u k p S S₀ T₀ T same
  have key {α : Type} {g : (Unit → Prog Q R α) → ℝ} {g₀ : (Unit → Closed α) → ℝ} (P : α → Prop)
      (h : ∀ A, g A = E.Pr (A () >>= fun a => pure (P a))) (h' : ∀ A, g₀ A = Env.closed.Pr (A () >>= fun a => pure (P a))) : same g g₀ :=
    fun A => by simp only [h, h', map_pure, pr_one, bind_pure_comp]
  refine ⟨fun t => ⟨key
    (fun l => ∃ c ∈ l, v c.1 c.2.1 c.2.2 ≠ none ∧ v c.1 c.2.1 c.2.2 ≠ t c.1 c.2.1) (fun A => ?_) fun A => ?_, key
    (fun l => ∃ c ∈ l, u c.1 c.2.1 c.2.2.2 ≠ none ∧ ¬ ∃ k ∈ c.1, u c.1 c.2.1 c.2.2.2 = t k c.2.1) (fun A => ?_) fun A => ?_⟩, key _ (fun _ => rfl) fun _ => rfl,
    key _ (fun _ => rfl) fun _ => rfl, fun W => key _ (fun _ => rfl) fun _ => rfl, fun w => key
    (fun l => w (l.flatMap fun c => ((v c.1 c.2.1 c.2.2).map (c.1, c.2.1, ·)).toList)) (fun A => ?_) fun A => ?_,
    key
    (fun l => (∃ x, ∀ c ∈ l, c.2.1 = x) ∧ (l.flatMap (·.1)).toFinset.card <
      ((l.map fun c => u c.1 c.2.1 c.2.2.2).filterMap id).toFinset.card) (fun A => ?_) fun A => ?_, fun W => key _ (fun _ => rfl) fun _ => rfl,
    fun list => ⟨key _ (fun _ => rfl) fun _ => rfl, fun m => key
    (fun l => ∃ c ∈ l, (S.seen list (v c.1 c.2.1 c.2.2)).Nonempty ∧ Disjoint (S.seen list (v c.1 c.2.1 c.2.2)) (m c.1 c.2.1)) (fun A => ?_) fun A => ?_⟩⟩
  · simp only [Verifier.wrong, S, pure_bind, anyOf_pure]
  · simp only [Verifier.wrong, S₀, truth, pure_bind, anyOf_pure]; rfl
  · simp only [Ring.wrong, Ring.check, T, pure_bind, map_pure, anyOf_pure]
  · simp only [Ring.wrong, Ring.check, T₀, truth, pure_bind, map_pure, anyOf_pure]; rfl
  · exact congrArg E.Pr (bind_congr fun l => congrArg (w <$> ·) (shown_pure l _ fun c y => (c.1, c.2.1, y)))
  · exact congrArg Env.closed.Pr (bind_congr fun l => congrArg (w <$> ·) (shown_pure l _ fun c y => (c.1, c.2.1, y)))
  · exact congrArg E.Pr (bind_congr fun l => congrArg (· >>= _) List.mapM_pure)
  · exact congrArg Env.closed.Pr (bind_congr fun l => congrArg (· >>= _) List.mapM_pure)
  · simp only [Verifier.escapes, S, pure_bind, anyOf_pure]
  · simp only [Verifier.escapes, S₀, menu, pure_bind, anyOf_pure]; rfl
theorem serve_left {M σ : Type} {RM : M → Type} {h : (x : Q ⊕ M) → σ → Prog Q R (Two R RM x × σ)} (e : ∀ x s, h (.inl x) s = (·, s) <$> call x)
    (p : Prog Q R α) (s : σ) : (left p).serve h s = (·, s) <$> p := by
  rw [left, serve_via]; simp only [serve_call, e]; rw [serve_still, via_self]
theorem passes : Passes := by
  intro Q α R p b
  refine ⟨fun S => ⟨fun win => ?_, ?_, fun μ r => ?_⟩, fun T win => ?_, fun S m N χ last f w => ?_⟩
  iterate 3
    refine (bind_map_left _ _ _).trans (bind_congr fun y => (congrArg (· >>= _) (serve_left (fun _ _ => rfl) _ _)).trans ?_)
    simp [System.game, System.bare, System.test]
  · simp only [Code.run, Tag.judged, pure_bind, Common.serve_map, serve_left (h := T.desk) fun _ _ => rfl]; simp
  · simp only [Code.run, serve_seq, Common.serve_map, right_call, serve_call, serve_left (h := (S.late χ last).host) fun _ _ => rfl]
    simp [Verifier.late]
theorem problems : Problems := by
  have one {α β : Type} (l : PMF α) (g : α → PMF β) : l >>= g = l.bind g := rfl
  have two {α : Type} (a : α) : (pure a : PMF α) = PMF.pure a := rfl
  have sum (f : Matrix (Fin 1) (Fin 1) (ZMod 2) → ℝ) : ∑ M, f M = f 0 + f 1 := by
    rw [show (Finset.univ : Finset (Matrix (Fin 1) (Fin 1) (ZMod 2))) = {0, 1} by decide, Finset.sum_pair (by decide)]
  have sum' (f : (Fin 1 → ZMod 2) → ℝ) : ∑ M, f M = f 0 + f 1 := by
    rw [show (Finset.univ : Finset (Fin 1 → ZMod 2)) = {0, 1} by decide, Finset.sum_pair (by decide)]
  have c1 : Fintype.card (Matrix (Fin 1) (Fin 1) (ZMod 2)) = 2 := by decide
  have e3 (i : Fintype (Equiv.Perm Bool)) (d : ∀ π : Equiv.Perm Bool, Decidable (π true = true)) :
      ∑ π ∈ @Finset.univ _ i, (@ite _ (π true = true) (d π) 1 0 : ℝ) = 1 := by
    obtain rfl : i = Equiv.instFintype := Subsingleton.elim _ _
    rw [show (Finset.univ : Finset (Equiv.Perm Bool)) = {1, .swap true false} by decide, Finset.sum_pair (by decide)]; simp
  unfold Problems; refine_ands
  any_goals simp [mlweShown, Common.tell, msis, oneWay, one, two, pr_bound, pr_point, pr_unif, pr_pure, sum, sum',
    ← bind_pure_comp, c1]
  any_goals norm_num
  · exact fun x => ⟨fun h => by simp [h], fun h => by simp [not_not.1 h]⟩
  · simp only [prp, via_map, map_pure, via_call, pr_unif, pr_pure]
    erw [e3 _ fun π => propDecidable (π true = true)]
    simp [Fintype.card_perm]; norm_num
end Vrf.Core.Pins
