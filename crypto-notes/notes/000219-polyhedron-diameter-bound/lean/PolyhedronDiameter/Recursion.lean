import Shared.LinearAlgebra.GrowthTactic
import PolyhedronDiameter.LargestLength
import PolyhedronDiameter.LongMinor

/-!
# The recursion and its solution (Theorem 2.6 and Section 9.1)

About (log n) / r applications of the recursion remove all the elements, and r of order √log d balances the two factors
of M(r, d).
-/

noncomputable section
namespace PolyhedronDiameter
open Finset Real Filter

/-- **Theorem 2.6.** The minor given by Proposition 2.5 is again a layer system. -/
theorem recursion : Recursion := by
  intro r d n hr hd hn
  have hM : 0 < M r d := by unfold M; positivity
  obtain ⟨𝒦, system, rank, e⟩ := (largest_length d n).1
  rw [← e]
  obtain short | long := le_total 𝒦.length (M r d)
  · exact short.trans (Nat.le_mul_of_pos_right _ (F_pos _ _))
  obtain ⟨ℳ, minor, length, few⟩ := long_minor r d n hr hd hn 𝒦 system.convex rank long
  rw [div_le_iff₀' (Nat.cast_pos.2 hM)] at length
  rw [le_div_iff₀ (by positivity)] at few
  calc 𝒦.length ≤ M r d * ℳ.length := by exact_mod_cast length
    _ ≤ M r d * F d (n / 2 ^ r) := Nat.mul_le_mul_left _ <| (minor.isLayerSystem system).length_le
        (fun T hT => rank T (minor.unionOf_subset system.convex hT))
        ((Nat.le_div_iff_mul_le (by positivity)).2 (by exact_mod_cast few))

/-- After `m` applications no elements are left, if there were fewer than `(2 ^ r) ^ m`. -/
theorem F_le_pow {r d : ℕ} (hr : 1 ≤ r) (hd : 1 ≤ d) (m : ℕ) : ∀ n < (2 ^ r) ^ m, F d n ≤ M r d ^ m := by
  have hM : 0 < M r d := by unfold M; positivity
  induction m with
  | zero => simpa using F_zero_le d
  | succ m ih =>
    intro n lt
    obtain rfl | hn := n.eq_zero_or_pos
    · exact (F_zero_le d).trans (Nat.pow_pos hM)
    rw [pow_succ'] at lt ⊢
    exact (recursion r d n hr hd hn).trans (Nat.mul_le_mul_left _ (ih _ (Nat.div_lt_of_lt_mul lt)))

/-- **Corollary 9.1(a).** -/
theorem iterated_bound : IteratedBound := fun r d n hr hd hn => F_le_pow hr hd _ n <| by
  have := Nat.lt_floor_add_one (logb 2 n / r)
  rw [div_lt_iff₀' (Nat.cast_pos.2 hr), ← Nat.cast_succ, ← Nat.cast_mul,
    logb_lt_iff_lt_pow one_lt_two (Nat.cast_pos.2 (hd.trans hn)), pow_mul] at this
  exact_mod_cast this

/-- The number of levels that balances the two factors of M(r, d). -/
def levels (d : ℕ) : ℕ := ⌈√(logb 2 (2 * d) / 6)⌉₊

theorem logb_two_mul {d : ℕ} (hd : 1 ≤ d) : logb 2 (2 * d) = 1 + logb 2 d := by
  rw [logb_mul two_ne_zero (Nat.cast_pos.2 hd).ne', logb_two_two]

theorem one_le_levels {d : ℕ} (hd : 1 ≤ d) : 1 ≤ levels d :=
  Nat.ceil_pos.2 (sqrt_pos.2 (by linarith [logb_two_mul hd, logb_two_natCast_nonneg d]))

/-- **Corollary 9.1(b).** -/
theorem logarithmic_bound : LogarithmicBound := by
  intro r d n hd hn e
  have hr : 1 ≤ r := e ▸ one_le_levels hd
  have pos : (0 : ℝ) < r := Nat.cast_pos.2 hr
  have dpos : (0 : ℝ) < d := Nat.cast_pos.2 hd
  have balance : logb 2 (2 * d) / 6 ≤ r ^ 2 := (sqrt_le_left pos.le).1 (e ▸ Nat.le_ceil _)
  have cost : logb 2 (M r d) ≤ r * (60 * r + 245 + 30 * logb 2 r) := by
    rw [M]
    push_cast
    rw [logb_mul (by positivity) (by positivity), logb_pow, logb_mul (by positivity) (by positivity), logb_two_two_pow,
      logb_pow, logb_pow]
    push_cast
    linarith [logb_two_mul hd]
  calc logb 2 (F d n) ≤ logb 2 (M r d ^ (⌊logb 2 n / r⌋₊ + 1) : ℕ) :=
        logb_natCast_le_logb_natCast one_le_two (iterated_bound r d n hr hd hn)
    _ ≤ (logb 2 n / r + 1) * (r * (60 * r + 245 + 30 * logb 2 r)) := by
        rw [Nat.cast_pow, logb_pow, Nat.cast_succ]
        exact mul_le_mul (add_le_add (Nat.floor_le (by positivity)) le_rfl) cost (logb_two_natCast_nonneg _) (by positivity)
    _ = _ := by field_simp

/-- The first bound of Theorem 1.1, for F, with the constant `3 * 670` of the paper's proof. -/
theorem F_le_rpow {d n : ℕ} (hd : 1 ≤ d) (hn : d ≤ n) : (F d n : ℝ) ≤ (2 * n : ℝ) ^ (2010 * √(logb 2 (2 * d))) := by
  have npos : (0 : ℝ) < n := Nat.cast_pos.2 (hd.trans hn)
  have one : 1 ≤ logb 2 (2 * d) := by linarith [logb_two_mul hd, logb_two_natCast_nonneg d]
  have root : 1 ≤ √(logb 2 (2 * d)) := one_le_sqrt.2 one
  have few : (levels d : ℝ) ≤ 2 * √(logb 2 (2 * d)) := by
    have := sqrt_le_sqrt (show logb 2 (2 * d) / 6 ≤ logb 2 (2 * d) by linarith)
    exact (Nat.ceil_lt_add_one (sqrt_nonneg _)).le.trans (by linarith)
  have first : logb 2 n + levels d ≤ 3 * logb 2 (2 * n) := by
    have := (le_mul_of_one_le_left (sqrt_nonneg _) root).trans_eq (mul_self_sqrt (zero_le_one.trans one))
    linarith [logb_two_mul hd, logb_two_mul (hd.trans hn), logb_natCast_le_logb_natCast one_le_two hn]
  have second : 60 * levels d + 245 + 30 * logb 2 (levels d) ≤ 670 * √(logb 2 (2 * d)) := by
    linarith [logb_two_le_self (Nat.cast_nonneg (levels d))]
  rw [← two_rpow_mul_logb (by positivity)]
  refine le_rpow_of_logb_le one_lt_two ((logarithmic_bound (levels d) d n hd hn rfl).trans ?_)
  exact (mul_le_mul first second (by positivity) (le_trans (by positivity) first)).trans_eq (by ring)

theorem length_bound : LengthBound := ⟨2010, fun _ _ => F_le_rpow⟩

theorem levels_le {d : ℕ} (hd : 1 ≤ d) : levels d ≤ √6 / 6 * √(logb 2 d) + 2 := by
  have square : (√6 / 6 * √(logb 2 d)) ^ 2 = logb 2 d / 6 := by
    rw [mul_pow, div_pow, sq_sqrt (by norm_num), sq_sqrt (logb_two_natCast_nonneg d)]
    ring
  have nonneg : 0 ≤ √6 / 6 * √(logb 2 d) := by positivity
  have : √(logb 2 (2 * d) / 6) ≤ √6 / 6 * √(logb 2 d) + 1 := (sqrt_le_left (by linarith)).2 (by linarith [logb_two_mul hd])
  exact (Nat.ceil_lt_add_one (sqrt_nonneg _)).le.trans (by linarith)

/-- The second bound of Theorem 1.1, for F. In Corollary 9.1(b) the first factor is (1 + o(1)) log n, and the second is
(10√6 + o(1)) √log d. -/
theorem asymptotic_length_bound : AsymptoticLengthBound := by
  intro ε hε
  have total : 0 < 10 * √6 + ε / 2 := by positivity
  obtain ⟨η, hη, e⟩ : ∃ η : ℝ, 0 < η ∧ (1 + η) * (10 * √6 + ε / 2) = 10 * √6 + ε :=
    ⟨ε / 2 / (10 * √6 + ε / 2), by positivity, by rw [add_mul, div_mul_cancel₀ _ total.ne']; ring⟩
  obtain ⟨d₀, negligible⟩ : ∃ d₀ : ℕ, ∀ d ≥ d₀,
      1 ≤ d ∧ (levels d : ℝ) ≤ η * logb 2 d ∧ 365 + 30 * logb 2 (levels d) ≤ ε / 2 * √(logb 2 d) := by
    growth
  refine ⟨d₀, fun d n large hn => ?_⟩
  obtain ⟨hd, few, overhead⟩ := negligible d large
  have first : logb 2 n + levels d ≤ (1 + η) * logb 2 n := by
    linarith [mul_le_mul_of_nonneg_left (logb_natCast_le_logb_natCast one_le_two hn) hη.le]
  have second : 60 * levels d + 245 + 30 * logb 2 (levels d) ≤ (10 * √6 + ε / 2) * √(logb 2 d) := by
    linarith [levels_le hd]
  rw [← two_rpow_mul_logb (Nat.cast_pos.2 (hd.trans hn)), ← e]
  refine le_rpow_of_logb_le one_lt_two ((logarithmic_bound (levels d) d n hd hn rfl).trans ?_)
  exact (mul_le_mul first second (by positivity) (by positivity)).trans_eq (by ring)

end PolyhedronDiameter
