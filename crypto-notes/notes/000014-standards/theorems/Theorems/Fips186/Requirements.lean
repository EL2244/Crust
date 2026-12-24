import Standards.Fips186.Requirements
import Theorems.Fips186.Numbers
import Theorems.Rfc7748.Primes
import Theorems.Sp800186.Auxiliary

/-! FIPS 186-5: the two ways to a root in 7.3, and the bounds on lengths in B.9 and B.10, with the logarithms of the
text. -/
namespace Standards.Fips186
open Real

open Sp800186 in
private theorem select {p : ℕ} [NeZero p] [GF.OddPrime p] {u v : GF p} {r : Option (GF p)} (hv : v ≠ 0)
    (sound : ∀ x, r = some x → v * x ^ 2 = u) (fails : r = none ↔ ¬IsSquare (u / v)) (x₀ : Fin 2) :
    (sqrt (u / v)).bind (selectRoot · x₀) = r.bind (selectRoot · x₀) := by
  rcases e : sqrt (u / v) with _ | x
  · rw [fails.2 (sqrt_eq_none_iff.1 e)]
  rcases r with _ | y
  · exact absurd (sqrt_eq_none_iff.2 (fails.1 rfl)) (by simp [e])
  have : x ^ 2 = y ^ 2 := by rw [sqrt_sound e, ← sound y rfl, mul_div_cancel_left₀ _ hv]
  ext z
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 this with rfl | rfl <;> simp [selectRoot_eq_some_iff, or_comm]

open Sp800186 in
/-- 7.3: the Tonelli-Shanks algorithm and the routines a) and b) lead to the same `x`. -/
theorem EdDSA.TonelliShanks.select_root (E : EdDSA) {u v : GF E.p} (hv : v ≠ 0) (x₀ : Fin 2) :
    (root E u v).bind (selectRoot · x₀) = (E.root u v).bind (selectRoot · x₀) := by
  cases E
  · have h : Ed25519.p % 8 = 5 := by decide +kernel
    exact select hv (fun _ e => sqrtRatio5Mod8_sound h e) (sqrtRatio5Mod8_eq_none_iff h u hv) x₀
  · have h : Ed448.p % 4 = 3 := by decide +kernel
    exact select hv (fun _ e => sqrtRatio3Mod4_sound h e) (sqrtRatio3Mod4_eq_none_iff h u hv) x₀

private theorem ceilLog2_le {a k : ℕ} : ceilLog2 a ≤ k ↔ logb 2 a ≤ k := by
  rw [(ceilLog2_eq a).2, Nat.ceil_le]

private theorem add_ceilLog2_le {a x L : ℕ} (ha : 0 < a) : x + ceilLog2 a ≤ L ↔ x + logb 2 a ≤ L := by
  have : 0 ≤ logb 2 a := logb_nonneg one_lt_two (by exact_mod_cast ha)
  by_cases h : x ≤ L
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [add_le_add_iff_left, ceilLog2_le, Nat.cast_add, add_le_add_iff_left]
  · have : (L : ℝ) < x := by exact_mod_cast not_le.1 h
    exact iff_of_false (by omega) (by linarith)

/-- B.9. -/
theorem probablePrimeFactor.permittedInputs_iff {r₁ r₂ L : ℕ} (c : Residue) (hL : 0 < L) :
    PermittedInputs r₁ r₂ (2 * L) c ↔ (IsPrime r₁ ∧ r₁ % 2 = 1) ∧ (IsPrime r₂ ∧ r₂ % 2 = 1) ∧
      (len r₁ + len r₂ : ℝ) ≤ L - logb 2 L - (if c.isSome then 10 else 7) := by
  rw [PermittedInputs, Nat.mul_div_cancel_left _ two_pos, Nat.add_right_comm, add_ceilLog2_le hL]
  refine and_congr_right' (and_congr_right' ?_)
  split <;> push_cast <;> constructor <;> intro <;> linarith

/-- B.10. -/
theorem Provable_Prime_Construction.recommendedLengths_iff {L N₁ N₂ : ℕ} (hL : 0 < L) :
    RecommendedLengths L N₁ N₂ ↔ (N₁ + N₂ : ℝ) ≤ L / 2 - logb 2 L - 7 := by
  rw [RecommendedLengths, add_ceilLog2_le (by positivity)]
  push_cast
  rw [logb_pow]
  push_cast
  constructor <;> intro <;> linarith

end Standards.Fips186
