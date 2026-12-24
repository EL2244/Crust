import StatisticalDifference.UpperBound.Computing
import Shared.Complexity.Machines.Time

/-!
# The choice of parameters

The degree and the number of levels are both constant multiples of `R + log (1 / (α - β)) + 1`. The size of the combination, and
the time to find it, are exponential in that number.
-/

noncomputable section
namespace StatisticalDifference
open Complexity Cryptography

namespace Thresholds
variable (t : Thresholds)

/-- `R + log (1 / (α - β)) + 1`, rounded. -/
def order : ℕ := ⌈R t.α t.β⌉₊ + Nat.log 2 ⌈(1 / (t.α - t.β) : ℝ)⌉₊ + 1

theorem btime_order : BTime enc order :=
  .congr (f := fun t => ⌈t.β * (1 - t.α) / (t.α * (t.α - t.β))⌉.toNat + Nat.log 2 ⌈1 / (t.α - t.β)⌉.toNat + 1) (by polytime)
    fun t => by
      simp only [← Rat.ceil_cast (α := ℝ), Int.ceil_toNat, order, R]
      push_cast
      rfl

theorem R_add_one_le_order : R t.α t.β + 1 ≤ t.order := by
  rw [order]
  push_cast
  linarith [Nat.le_ceil (R t.α t.β), (Nat.log 2 ⌈(1 / (t.α - t.β) : ℝ)⌉₊).cast_nonneg (α := ℝ)]

theorem one_le_two_pow_order_mul : (1 : ℝ) ≤ 2 ^ t.order * (t.α - t.β) := by
  have le : ⌈(1 / (t.α - t.β) : ℝ)⌉₊ ≤ 2 ^ t.order :=
    (Nat.lt_pow_succ_log_self one_lt_two _).le.trans (Nat.pow_le_pow_right two_pos (Nat.succ_le_succ (Nat.le_add_left ..)))
  rw [← div_le_iff₀ (sub_pos.2 t.cast_bounds.2.1)]
  exact (Nat.ceil_le.1 le).trans_eq (by simp)

theorem two_pow_order_le_cost : 2 ^ t.order ≤ 8 * t.cost := by
  obtain ⟨β0, gap, α1⟩ := t.cast_bounds
  have γ0 := sub_pos.2 gap
  have first : (2 : ℝ) ^ ⌈R t.α t.β⌉₊ ≤ 2 ^ R t.α t.β * 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_add_one two_ne_zero]
    exact Real.rpow_le_rpow_of_exponent_le one_le_two (Nat.ceil_lt_add_one t.R_nonneg).le
  have second : (2 : ℝ) ^ Nat.log 2 ⌈(1 / (t.α - t.β) : ℝ)⌉₊ ≤ 2 * (1 / (t.α - t.β)) := by
    have le := (Nat.cast_le (α := ℝ)).2 (Nat.pow_log_le_self 2 (Nat.ceil_pos.2 (one_div_pos.2 γ0)).ne')
    push_cast at le
    linarith [Nat.ceil_lt_add_one (one_div_pos.2 γ0).le, (one_le_div γ0).2 (by linarith : (t.α - t.β : ℝ) ≤ 1)]
  have ceiling : (2 : ℝ) ^ R t.α t.β * (1 / (t.α - t.β)) ≤ t.cost := (mul_one_div ..).trans_le (Nat.le_ceil _)
  rw [← Nat.cast_le (α := ℝ), order, pow_succ, pow_add]
  push_cast
  linarith [mul_le_mul first second (by positivity) (by positivity)]

/-- The polynomial is `roundedV t.degree`. -/
def degree : ℕ := 8192 * t.order

/-- The number of levels is `K = 2 ^ t.logLevels`. -/
def logLevels : ℕ := Nat.log 2 (2 ^ 21 * t.order)

theorem levels_bounds : 2 ^ 20 * t.order < 2 ^ t.logLevels ∧ 2 ^ t.logLevels ≤ 2 ^ 21 * t.order ∧ 0 < t.order := by
  have pos : 0 < t.order := Nat.succ_pos _
  have lt : 2 ^ 21 * t.order < 2 ^ (t.logLevels + 1) := Nat.lt_pow_succ_log_self one_lt_two _
  exact ⟨by omega, Nat.pow_log_le_self 2 (by omega), pos⟩

theorem degree_lt_levels : 19 * (4 * t.degree + 1) < 2 ^ t.logLevels := by
  have := t.levels_bounds
  rw [degree]
  omega

theorem precise : (22 : ℝ) ≤ (2 ^ 2 ^ t.logLevels : ℕ) * (t.α - t.β) ^ 2 := by
  have le : 2 ^ 5 * (2 ^ t.order) ^ 2 ≤ 2 ^ 2 ^ t.logLevels := by
    rw [← pow_mul, ← pow_add]
    exact Nat.pow_le_pow_right two_pos (by have := t.levels_bounds; omega)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (Nat.cast_le.2 le) (sq_nonneg _))
  rw [Nat.cast_mul, Nat.cast_pow (2 ^ t.order), mul_assoc, ← mul_pow]
  exact le_trans (by norm_num)
    (le_mul_of_one_le_right (Nat.cast_nonneg _) (one_le_pow₀ (by simpa using t.one_le_two_pow_order_mul)))

/-- The combination that the reduction uses. -/
def combination : Combination := explicitCombination (offset t.β (2 ^ 2 ^ t.logLevels)) t.degree t.logLevels

theorem separates_combination : t.combination.Separates t.α t.β :=
  let ⟨β0, gap, α1⟩ := t.cast_bounds
  separates_explicitCombination β0 gap α1 (by rw [degree]; push_cast; linarith [t.R_add_one_le_order])
    t.degree_lt_levels t.precise

theorem offset_le : offset t.β (2 ^ 2 ^ t.logLevels) ≤ 3 * (2 ^ 2 ^ t.logLevels) ^ 2 := by
  obtain ⟨β0, gap, α1⟩ := t.cast_bounds
  have large := t.precise.trans (mul_le_of_le_one_right (Nat.cast_nonneg _) (pow_le_one₀ (by linarith) (by linarith)))
  generalize (2 ^ 2 ^ t.logLevels : ℕ) = M at *
  have ratio : t.β / Real.log 2 ≤ 2 := (div_le_iff₀ Real.log_two_pos).2 ((gap.le.trans α1).trans (by numerical))
  rw [← Nat.cast_le (α := ℝ)]
  push_cast
  linarith [(offset_bounds (M := M) β0 (by linarith) (by linarith)).2, mul_le_mul_of_nonneg_left ratio (sq_nonneg (M : ℝ)),
    mul_le_mul_of_nonneg_left large (M.cast_nonneg (α := ℝ))]

/-- `M` and the constant are polynomial in `2 ^ order`. -/
theorem pbound_parameters {e : Thresholds → Tree} (h : PBound e fun t => 2 ^ t.order) :
    (PBound e fun t => 2 ^ 2 ^ t.logLevels) ∧ PBound e fun t => offset t.β (2 ^ 2 ^ t.logLevels) :=
  have hM := h.two_pow_of_le_mul _ fun t => t.levels_bounds.2.1
  ⟨hM, ((PBound.const 3).mul (hM.pow 2)).of_le offset_le⟩

/-- Given `2 ^ order` in unary, the combination is computed in polynomial time. -/
theorem ptime_combination {e : Thresholds → Tree} (ht : PTime e fun t => t) (h : PTime e fun t => 2 ^ t.order) :
    PTime e combination := by
  have horder : PTime e order := BTime.ptime (PTime.pull btime_order id ht) (h.pbound.of_le fun _ => Nat.lt_two_pow_self.le)
  have hs : PTime e logLevels := BTime.log (PTime.btime (.const 2)) ((PTime.const (2 ^ 21)).mulNat horder).btime
  have hK : PTime e fun t => 2 ^ t.logLevels :=
    .powNat (.const 2) hs (((PBound.const _).mul horder.pbound).of_le fun t => t.levels_bounds.2.1)
  have hM : PTime e fun t => 2 ^ 2 ^ t.logLevels := .powNat (.const 2) hK (pbound_parameters h.pbound).1
  have hβ : BTime e fun t => t.β := PTree.snd ht
  exact ptime_explicitCombination degree_lt_levels ((btime_offset hβ hM).ptime (pbound_parameters h.pbound).2)
    ((PTime.const 8192).mulNat horder) hs hM

/-- The machine first counts up to `2 ^ order`. -/
theorem polyTimeIn_combination : PolyTimeIn cost combination := by
  have compare : PDec (enc : Thresholds × ℕ → Tree) fun p => p.1.order ≤ Nat.log 2 p.2 :=
    .leBinary (PTime.pull btime_order Prod.fst PTime.self.fst) (by polytime)
  have clock : PDec (enc : Thresholds × ℕ → Tree) fun p => 2 ^ p.1.order ≤ p.2 := compare.congr fun ⟨t, k⟩ => by
    rcases eq_or_ne k 0 with rfl | ne
    · simp [t.levels_bounds.2.2.ne']
    · simp [Nat.le_log_iff_pow_le one_lt_two ne]
  have padded := ptime_combination .paddedBy_self (.paddedBy_bound fun t : Thresholds => 2 ^ t.order)
  exact ((polyTimeIn_iff_ptime clock).2 padded).mono
    (pbound_paddedBy_iff.1 (((PBound.const 8).mul (PTime.paddedBy_bound cost).pbound).of_le two_pow_order_le_cost))

/-- The size of the combination does not depend on the number of digits of the thresholds. -/
theorem exists_codeLength_combination_le : ∃ k, ∀ t : Thresholds, codeLength t.combination ≤ (t.cost + 1) ^ k := by
  have cost : PTime (fun t : Thresholds => enc (t.cost + 1)) fun t => t.cost + 1 := PTree.self
  obtain ⟨hM, hN₀⟩ := pbound_parameters (((PBound.const 8).mul cost.pbound).of_le fun t =>
    t.two_pow_order_le_cost.trans (Nat.mul_le_mul_left 8 (Nat.le_succ _)))
  simp only [combination]
  exact (pbound_explicitCombination degree_lt_levels hN₀ hM).exists_le_pow fun t => by
    have := t.order.two_pow_pos.trans_le t.two_pow_order_le_cost
    omega

end Thresholds

/-- For any rational thresholds, a separating combination of size `2 ^ O(R) · poly(1 / (α - β))` can be found in time
polynomial in that size and in the number of their digits. -/
theorem exists_fast_combination : ∃ c : Thresholds → Combination, PolyTimeIn Thresholds.cost c ∧
    (∃ k, ∀ t, codeLength (c t) ≤ (t.cost + 1) ^ k) ∧ ∀ t, (c t).Separates t.α t.β :=
  ⟨_, Thresholds.polyTimeIn_combination, Thresholds.exists_codeLength_combination_le, Thresholds.separates_combination⟩

end StatisticalDifference
