import PRFDepth.Definitions
import Shared.Cryptography.Asymptotics
import Shared.LinearAlgebra.Exponents
import Shared.LinearAlgebra.GrowthTactic
/-! # Rates of growth -/
namespace PRFDepth
open Cryptography Shared Filter Asymptotics

/-! ## Polynomials -/

theorem polyBounded_eval (p : Polynomial ℕ) : PolyBounded p.eval := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simpa using hp.add hq
  | monomial d a => simpa using (PolyBounded.const a).mul (PolyBounded.id.pow d)

theorem eval_pos {p : Polynomial ℕ} (nonzero : p ≠ 0) {n : ℕ} (pos : 0 < n) : 0 < p.eval n := by
  rw [Polynomial.eval_eq_sum]
  exact Finset.sum_pos (fun d hd => Nat.mul_pos (Nat.pos_of_ne_zero (Polynomial.mem_support_iff.1 hd)) (pow_pos pos d))
    (Polynomial.support_nonempty.2 nonzero)

/-! ## Negligible functions -/

section
variable {δ : ℕ → ℝ} {c : ℝ}

theorem eventually_lt_of_negligible (h : Negligible δ) (hc : 0 < c) : ∀ᶠ k in atTop, δ k < c := by
  simpa only [pow_zero, one_mul] using (h 0).eventually_lt_const hc

/-- A function that is not negligible is infinitely often as large as some inverse polynomial. -/
theorem not_negligible_iff : ¬Negligible δ ↔ ∃ c : ℕ, ∃ᶠ k : ℕ in atTop, 1 / (k : ℝ) ^ c ≤ |δ k| := by
  simp only [Filter.Frequently, ← not_forall, not_iff_not, not_le]
  refine ⟨fun h c => ?_, fun h => negligible_def.2 fun c => (h c).mono fun _ => le_of_lt⟩
  filter_upwards [h.abs_le_inv_pow (c + 1), eventually_gt_atTop 1] with k small large
  exact small.trans_lt (one_div_pow_lt_one_div_pow_of_lt (Nat.one_lt_cast.2 large) c.lt_succ_self)

/-- A negligible function is summable, so its tails are small. -/
theorem exists_small_tail (h : Negligible δ) (hc : 0 < c) : ∃ K, ∀ s : Finset ℕ, (∀ k ∈ s, K ≤ k) → ∑ k ∈ s, δ k ≤ c := by
  have summable : Summable δ :=
    .of_norm_bounded_eventually_nat (Real.summable_one_div_nat_pow.2 one_lt_two) (h.abs_le_inv_pow 2)
  obtain ⟨head, small⟩ := summable.vanishing (Iic_mem_nhds hc)
  obtain ⟨K, below⟩ := head.exists_nat_subset_range
  exact ⟨K, fun s large => small s (Finset.disjoint_left.2 fun k hk mem => (large k hk).not_gt (Finset.mem_range.1 (below mem)))⟩

end

/-! ## Subpolynomial functions -/

variable {r P : ℕ → ℕ}

/-- If `r = n ^ o(1)`, then every polynomial in `r` is eventually below `n`. -/
theorem eventually_poly_le_self (h : ExponentAtMost r 0) (hP : PolyBounded P) : ∀ᶠ n in atTop, P (r n) ≤ n := by
  obtain ⟨c, hc⟩ := hP
  simpa only [Real.rpow_one, Nat.cast_le] using
    (((h.pow_small c).add_const le_rfl c).of_le fun n => hc (r n)).eventually_le one_pos

/-- On the parameters that are polynomial in `k`, a subpolynomial function stays below `k`. -/
theorem eventually_subpolynomial_le (h : ExponentAtMost r 0) (hP : PolyBounded P) : ∀ᶠ k in atTop, ∀ n ≤ P k, r n ≤ k := by
  obtain ⟨Q, hQ, mono, le⟩ := hP.exists_monotone
  obtain ⟨N, hN⟩ := eventually_atTop.1 (eventually_poly_le_self h hQ.succ)
  filter_upwards [(eventually_all_finset (Finset.range N)).2 fun n _ => eventually_ge_atTop (r n)] with k first n hn
  rcases lt_or_ge n N with small | large
  · exact first n (Finset.mem_range.2 small)
  · exact (mono.reflect_lt (Nat.lt_of_succ_le ((hN n large).trans (hn.trans (le k))))).le

/-- If `2 ^ r` is polynomial, then `r = n ^ o(1)`. -/
theorem subpolynomial_of_two_pow (h : PolyBounded fun n => 2 ^ r n) : ExponentAtMost r 0 := by
  obtain ⟨c, hc⟩ := h
  simpa only [Nat.log_pow one_lt_two] using (((ExponentAtMost.id.pow c).add_const (by positivity) c).of_le hc).log

/-! ## Superlogarithmic functions -/

/-- `r = ω(log n)`, in natural numbers. -/
theorem superlogarithmic_iff : Superlogarithmic r ↔ ∀ c, ∀ᶠ n in atTop, c * Nat.log 2 n ≤ r n := by
  have same : (fun n : ℕ => Real.log n) =Θ[atTop] fun n => (Nat.log 2 n : ℝ) := ⟨by growth, by growth⟩
  rw [Superlogarithmic, same.isLittleO_congr_left, isLittleO_iff_nat_mul_le]
  simp only [Real.norm_natCast, ← Nat.cast_mul, Nat.cast_le]

theorem superlogarithmic_id : Superlogarithmic fun n => n := Real.isLittleO_log_id_atTop.natCast_atTop

protected theorem Superlogarithmic.min {s : ℕ → ℕ} (hr : Superlogarithmic r) (hs : Superlogarithmic s) :
    Superlogarithmic fun n => min (r n) (s n) :=
  superlogarithmic_iff.2 fun c => ((superlogarithmic_iff.1 hr c).and (superlogarithmic_iff.1 hs c)).mono fun _ => le_min_iff.2

theorem superlogarithmic_mul_log (h : Tendsto r atTop atTop) : Superlogarithmic fun n => r n * Nat.log 2 n :=
  superlogarithmic_iff.2 fun c => (h.eventually_ge_atTop c).mono fun _ => Nat.mul_le_mul_right _

theorem Superlogarithmic.superpolynomial (h : Superlogarithmic r) : Superpolynomial fun n => 2 ^ r n := fun c => by
  filter_upwards [superlogarithmic_iff.1 h (2 * c), eventually_ge_atTop 2] with n deep large
  have := Nat.log_pos one_lt_two large
  calc n ^ c ≤ (2 ^ (Nat.log 2 n + 1)) ^ c := Nat.pow_le_pow_left (Nat.lt_pow_succ_log_self one_lt_two n).le c
    _ ≤ 2 ^ r n := by rw [← pow_mul]; exact Nat.pow_le_pow_right two_pos (by nlinarith)

theorem Superlogarithmic.negligible (h : Superlogarithmic r) : Negligible fun n => 1 / 2 ^ r n := negligible_def.2 fun c => by
  filter_upwards [h.superpolynomial c, eventually_gt_atTop 0] with n large pos
  rw [abs_of_pos (by positivity)]
  exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast large)

/-- If `2 ^ b` is polynomial, then `r b = ω(log n)` does not need its last `b`. -/
theorem Superlogarithmic.pred_mul {b : ℕ → ℕ} (deep : Superlogarithmic fun n => r n * b n)
    (h : PolyBounded fun n => 2 ^ b n) : Superlogarithmic fun n => (r n - 1) * b n := superlogarithmic_iff.2 fun c => by
  obtain ⟨d, small⟩ := h.exists_le_pow
  filter_upwards [superlogarithmic_iff.1 deep (c + 2 * d), eventually_ge_atTop 2] with n deep two
  have := Nat.log_pos one_lt_two two
  have narrow : b n ≤ (Nat.log 2 n + 1) * d := (Nat.pow_le_pow_iff_right one_lt_two).1 <| (small n two).trans <| by
    rw [pow_mul]
    exact Nat.pow_le_pow_left (Nat.lt_pow_succ_log_self one_lt_two n).le d
  rw [Nat.sub_one_mul]
  exact Nat.le_sub_of_add_le (by nlinarith)

end PRFDepth
