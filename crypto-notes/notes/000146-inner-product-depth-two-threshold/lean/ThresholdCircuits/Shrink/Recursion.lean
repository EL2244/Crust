import ThresholdCircuits.Shrink.Step

/-!
# The recursion

Formulas of one large constant degree shrink by any factor. From there we go up in levels. Each level runs the previous
one four times in each region, and it squares the logarithm of the degree that can be handled. The gain and the growth
are raised to the fourth power while the losses of a step are only squared, so the ratio of their exponents does not
drift. This takes the place of the induction in the paper's section "Partitioning a region".
-/

noncomputable section

namespace ThresholdCircuits

open Filter Magnitude

/-- Formulas of degree `2 ^ 2 ^ u` shrink, and their gain is the `A`-th power of their growth, with enough to spare for
the losses of all later steps. The exponents of the gain, the blowup and the overhead are at most `x`. -/
def ShrinkingLevel (A u x rounds : ℕ) : Prop :=
  ∃ g, A * (g + 7 * u) + 5 * u ≤ x ∧
    Shrinks { degree := 2 ^ u, gain := A * (g + 7 * u) + 5 * u, growth := g, blowup := x, overhead := x, rounds }

namespace Tower.DividesIntoRegions

variable {𝒯 : Tower} (regions : 𝒯.DividesIntoRegions) {A : ℕ}
include regions

/-- The first level is one step above the base, which makes the blowup small compared to the degree. -/
theorem first_level (base : ConstantFormulasShrink) (A C u₀ : ℕ) :
    ∃ u > u₀, ∃ x q, C * x ≤ 2 ^ u ∧ x ≤ q ∧ ShrinkingLevel A u x q := by
  obtain ⟨c, c0, step⟩ := regions.step
  obtain ⟨u₁, step⟩ := eventually_atTop.1 step
  obtain ⟨a, ha⟩ : ∃ a, ∀ v, a * v = A * (36 * v + 7 * (4 * v)) + 45 * v := ⟨64 * A + 45, fun _ => by ring⟩
  have large : ∀ᶠ v : ℕ in atTop, u₀ + u₁ + C + 4 ≤ v ∧ c * (a * v) ≤ 2 ^ v := by clear * -; growth
  obtain ⟨v, base, hv, region⟩ := (base.and large).exists
  obtain ⟨q, base⟩ := base (A * (36 * v + 7 * (4 * v)) + 5 * (4 * v) + 5 * (4 * v))
  have := ha v
  have := Nat.le_mul_of_pos_left (a * v) c0
  have : 2 ^ v ≤ 2 ^ (3 * v) := le_two_pow le_rfl
  have next := step (4 * v) (by omega) _ base rfl
    (le_trans (Nat.mul_le_mul_left c (by dsimp only; omega)) region) (le_two_pow (x := v) le_rfl)
  exact ⟨4 * v, by omega, 2 ^ 2 * 2 ^ (3 * v), 2 ^ 2 * 2 ^ (3 * v) + 2 * q,
    mul_le_two_pow C.lt_two_pow_self.le (pow_add ..).ge, le_self_add, 36 * v, by omega, next.mono⟩

/-- From one level to the next, `u` doubles and the other exponents grow by a constant factor. -/
theorem next_level (A0 : 0 < A) : ∃ C > 0, ∀ᶠ u in atTop, ∀ {x q : ℕ}, C * x ≤ 2 ^ u → x ≤ q →
    ShrinkingLevel A u x q → ShrinkingLevel A (2 * u) (C * x) (C * q) := by
  obtain ⟨c, c0, step⟩ := regions.step
  obtain ⟨u₁, step⟩ := eventually_atTop.1 step
  refine ⟨24 * c + 30, by omega, ?_⟩
  filter_upwards [eventually_gt_atTop u₁] with u hu x q small hq ⟨g, hx, h⟩
  simp only [add_mul, mul_assoc] at small ⊢
  have := Nat.le_mul_of_pos_left (g + 7 * u) A0
  have := Nat.mul_le_mul_left c hq
  have : 2 ^ u ≤ 2 ^ (2 * u) := le_two_pow le_rfl
  have gain : A * (4 * g + 7 * (2 * u) + 7 * (2 * u)) = 4 * (A * (g + 7 * u)) := by ring
  have four := h.iterate 3 (12 * (c * x)) (by dsimp only; omega)
  have next := step (2 * u) (by omega) (4 * (A * (g + 7 * u)) + 5 * (2 * u)) four (by dsimp only; omega)
    (by dsimp only; rw [mul_left_comm 12]; exact Nat.mul_le_mul_left c (by omega)) (by dsimp only; omega)
  exact ⟨4 * g + 7 * (2 * u), by omega, next.mono⟩

/-- The `i`-th level handles a degree that is triply exponential in `i`, at rates that are only doubly exponential. -/
theorem exists_levels (base : ConstantFormulasShrink) (A0 : 0 < A) : ∃ C q, ∀ i, ∃ g > 0, g ≤ C ^ i * q ∧
    Shrinks { degree := 2 ^ 2 ^ i, gain := A * g, growth := g, blowup := C ^ i * q, overhead := C ^ i * q,
              rounds := C ^ i * q } := by
  obtain ⟨C, C0, next⟩ := regions.next_level A0
  obtain ⟨u₀, next⟩ := eventually_atTop.1 next
  obtain ⟨u, hu, x, q, first⟩ := regions.first_level base A C (u₀ + C)
  have all (i : ℕ) :
      ∃ u > u₀ + C, 2 ^ i ≤ u ∧ ∃ x, C * x ≤ 2 ^ u ∧ x ≤ C ^ i * q ∧ ShrinkingLevel A u x (C ^ i * q) := by
    induction i with
    | zero => exact ⟨u, hu, by omega, x, by simpa using first⟩
    | succ i ih =>
      obtain ⟨u, hu, hi, x, small, hq, h⟩ := ih
      rw [pow_succ' C, mul_assoc]
      exact ⟨2 * u, by omega, by omega, C * x, mul_le_two_pow C.lt_two_pow_self.le small, Nat.mul_le_mul_left C hq,
        next u (by omega) small hq h⟩
  refine ⟨C, q, fun i => ?_⟩
  obtain ⟨u, hu, hi, x, -, hq, g, hx, h⟩ := all i
  have := Nat.le_mul_of_pos_left (g + 7 * u) A0
  have := Nat.pow_le_pow_right two_pos hi
  exact ⟨g + 7 * u, by omega, by omega, h.mono⟩

/-- **Formulas shrink.** We take the first level that can handle their degree, and repeat it until the degree is
gone. -/
theorem formulasShrink (base : ConstantFormulasShrink) : FormulasShrink := by
  intro a
  obtain ⟨C, q, levels⟩ := regions.exists_levels base (A := 4 * a + 1) (by omega)
  have large : ∀ᶠ t : ℕ in atTop, 8 * ((6 * (Nat.log 2 t + 1)) ^ C * q) ≤ t ∧ a * t + t * t ≤ t ^ 3 := by
    clear * -; growth
  filter_upwards [large] with t ⟨large, cube⟩
  obtain ⟨i, -, low, high⟩ := exists_two_pow_near (n := (Nat.log 2 t + 1) * 3) (by omega) Nat.lt_two_pow_self.le
  have degree : t ^ 3 ≤ 2 ^ 2 ^ i :=
    le_two_pow ((Nat.pow_le_pow_left (Nat.lt_pow_succ_log_self one_lt_two t).le 3).trans (pow_mul ..).ge) low
  have rates : C ^ i * q ≤ (6 * (Nat.log 2 t + 1)) ^ C * q :=
    calc _ ≤ (2 ^ C) ^ i * q := by gcongr; exact C.lt_two_pow_self.le
      _ ≤ _ := by rw [pow_right_comm]; gcongr; omega
  obtain ⟨g, g0, hg, h⟩ := levels i
  obtain ⟨r, le, lt⟩ : ∃ r, 4 * (r * g) ≤ t ∧ t < 4 * g * (r + 1) :=
    ⟨t / (4 * g), by linarith only [Nat.mul_div_le t (4 * g)], Nat.lt_mul_div_succ t (by omega)⟩
  have := Nat.le_mul_of_pos_right r g0
  have gain : a * t ≤ (r + 1) * ((4 * a + 1) * g) := by
    linarith only [Nat.mul_le_mul_left a lt.le, Nat.zero_le ((r + 1) * g)]
  have blowup : (r + 1) * (C ^ i * q + 1) ≤ t * t := Nat.mul_le_mul (by omega) (by omega)
  exact (h.iterate r (a * t) (by rw [add_one_mul] at blowup; dsimp only; omega)).mono
    (by dsimp only; rw [sq, add_one_mul r g, mul_add_one r g]; omega)

end Tower.DividesIntoRegions

end ThresholdCircuits
