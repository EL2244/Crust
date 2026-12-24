import BlackBoxHypothesis.Circuits

/-!
# Rising thresholds (Lemma 3.4)

A function is in `Z_θ` if it passes all of its infinitely many tests. Each test is more lenient than the last, by as much as the two
can disagree once both are accurate. So a function that passes one test that its circuit is too small to cheat on passes all later
ones. The size of a circuit decides when we stop, but never what we answer.
-/

noncomputable section

namespace BlackBoxHypothesis.DiscrepancySets

variable {A : DiscrepancySets} {θ : ℝ} {g : BoolFun} {i j : ℕ}

/-- **Lemma 3.4 (i).** The zero function passes every test. -/
theorem mem_nearlyZero_of_eq_zero (pos : 0 < θ) (zero : ∀ x, g.eval x = 0) : g ∈ A.nearlyZero θ := by
  rintro j ⟨-, long⟩
  have none : g.averageOn (A.set j) = 0 := by simp [BoolFun.averageOn, BoolFun.onString, zero]
  rwa [Passes, none, sub_nonneg, div_le_iff₀ (by positivity), ← div_le_iff₀' pos]

/-- A circuit that passes a test that it cannot cheat on does have a low acceptance probability. -/
theorem Passes.acceptance_le (passes : A.Passes θ g i) (small : g.HasSize (2 ^ i)) : g.acceptance ≤ θ - 2 / 2 ^ i := by
  have accurate := (abs_le.1 (A.accurate i g small)).1
  have split : (3 : ℝ) / 2 ^ i = 2 / 2 ^ i + 1 / 2 ^ i := by ring
  unfold Passes at passes
  linarith

/-- Such a circuit cannot fail a later test, which is more accurate and allows more. -/
theorem Passes.later (passes : A.Passes θ g i) (small : g.HasSize (2 ^ i)) (later : i < j) : A.Passes θ g j := by
  have accurate := (abs_le.1 (A.accurate j g (small.mono (Nat.pow_le_pow_right two_pos later.le)))).2
  have lenient : (3 : ℝ) / 2 ^ j + 1 / 2 ^ j ≤ 2 / 2 ^ i :=
    calc (3 : ℝ) / 2 ^ j + 1 / 2 ^ j = 4 / 2 ^ j := by ring
      _ ≤ 4 / 2 ^ (i + 1) := div_le_div_of_nonneg_left (by norm_num) (by positivity) (pow_le_pow_right₀ one_le_two later)
      _ = 2 / 2 ^ i := by rw [pow_succ]; field_simp; norm_num
  unfold Passes
  linarith [passes.acceptance_le small]

/-- Every function meets, sooner or later, a test that it cannot cheat on. -/
theorem exists_applies_hasSize (θ : ℝ) (g : BoolFun) : ∃ i, Applies θ g i ∧ g.HasSize (2 ^ i) := by
  obtain ⟨s, small⟩ := g.exists_hasSize
  obtain ⟨t, large⟩ := exists_nat_ge (3 / θ)
  have long : s + t < 2 ^ (s + t) := Nat.lt_two_pow_self
  have small := small.mono (show s ≤ 2 ^ (s + t) by omega)
  exact ⟨s + t, ⟨small.inputs_lt.le, large.trans (by exact_mod_cast (by omega : t ≤ 2 ^ (s + t)))⟩, small⟩

/-- **Lemma 3.4 (ii).** A function that passes every test is close to zero. -/
theorem acceptance_le_of_mem_nearlyZero (mem : g ∈ A.nearlyZero θ) : g.acceptance ≤ θ := by
  obtain ⟨i, applies, small⟩ := exists_applies_hasSize θ g
  exact ((mem i applies).acceptance_le small).trans (sub_le_self _ (by positivity))

/-- **Lemma 3.4 (iii).** The tests up to the size of any circuit for `g` settle all the others. -/
theorem mem_nearlyZero_iff (applies : Applies θ g i) (small : g.HasSize (2 ^ i)) :
    g ∈ A.nearlyZero θ ↔ ∀ j ≤ i, Applies θ g j → A.Passes θ g j := by
  refine ⟨fun mem j _ => mem j, fun early j hj => ?_⟩
  obtain le | later := le_or_gt j i
  · exact early j le hj
  · exact (early i le_rfl applies).later small later

/-- A small circuit that accepts often enough accepts some string of the set. -/
theorem exists_accepted (small : g.HasSize (2 ^ j)) (often : 1 / 2 ^ j < g.acceptance) : ∃ x ∈ A.set j, g.onString x = 1 := by
  by_contra! never
  have accurate := (abs_le.1 (A.accurate j g small)).1
  rw [BoolFun.averageOn, List.countP_eq_zero.2 (by simpa using never), Nat.cast_zero, zero_div] at accurate
  linarith

end BlackBoxHypothesis.DiscrepancySets
