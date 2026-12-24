import AffineExtractors.Recursion.Analysis
import AffineExtractors.Recursion.Time
import Shared.Complexity.PolyTime.Binary.Nat

/-!
# A recursive affine extractor

Appendix A. The extractor is level `H = ⌈log n / log m⌉` of the recursion, on an input that is padded with zeros.
-/

noncomputable section

namespace AffineExtractors

open Complexity Real

/-- The extractor of Construction A.3. Outside the range of Theorem A.1 the tree of calls can be too large, and then the
output is zero. -/
def recursiveExtractor (n m : ℕ) (x : BitString n) : BitString m :=
  let C : Recursion := ⟨chi n, m / chi n⟩
  let H := Nat.clog m n
  if 0 < C.m ∧ C.K ^ H ≤ n ^ 2 then resize m (C.level H (resize _ x)) else 0

theorem explicit_recursiveExtractor : Explicit recursiveExtractor := by
  refine PTime.polyTime (.dite ?_ (ptime_resize (by polytime) ?_) (by polytime))
  · simp only [Recursion.K, Recursion.m]
    exact .and (by polytime) (PDec.leBinary (by polytime) (by polytime))
  · refine Recursion.ptime_level (fun a => a.2.1) (.of_le (PTime.pbound ?_) fun a => a.2.2)
      (ptime_two_pow_chi ?_) ?_ ?_ ?_ ?_
    all_goals polytime

/-- **Theorem A.1,** for the extractor of Construction A.3. -/
theorem recursiveExtractor_extracts :
    ∀ n m : ℕ, chi n ∣ m → (2 : ℝ) ^ (2 * √(logb 2 n * logb 2 (logb 2 n))) ≤ m → m ^ 40 ≤ n →
      IsAffineExtractor (m ^ 39) (2 ^ (-(m / 3 : ℝ))) (recursiveExtractor n m) := by
  intro n m multiple large short
  have long := Recursion.large_of_range multiple large short
  have hn : 1 < n := (Nat.one_lt_two_pow (by norm_num)).trans_le long
  have shallow := Recursion.shallow_of_large long large
  clear long
  unfold recursiveExtractor
  extract_lets C H
  have hm : C.m = m := Nat.div_mul_cancel multiple
  obtain ⟨fits, padding, leaves⟩ :=
    Recursion.fits_of_shallow (C := C) (H := H) hn rfl (by rw [hm]) (hm.symm ▸ shallow) (hm.symm ▸ short)
  simp only [fits.m_pos, leaves, and_self, ite_true]
  have depth : 2 ^ H * 128 ≤ m :=
    (pow_add 2 H 7).ge.trans ((Nat.pow_le_pow_left (Nat.le_mul_of_pos_right 2 fits.χ_pos) _).trans shallow)
  refine (((Recursion.level_extracts fits).pad_input padding).cut_output hm.ge).mono ?dimension ?error
  case dimension =>
    rw [Recursion.e, hm, pow_succ' m 38]
    exact Nat.mul_le_mul_right _ (by omega)
  case error =>
    have levels : (H + 1 : ℝ) ≤ 2 ^ H := by exact_mod_cast H.lt_two_pow_self
    have depth : (2 ^ H * 128 : ℝ) ≤ m := by exact_mod_cast depth
    calc _ ≤ (2 : ℝ) ^ H * (2 * 2 ^ (-(m / 2 : ℝ))) := by rw [hm]; gcongr
      _ = 2 ^ (H + (1 + -(m / 2)) : ℝ) := by rw [rpow_add two_pos, rpow_add two_pos, rpow_natCast, rpow_one]
      _ ≤ _ := rpow_le_rpow_of_exponent_le one_le_two (by linarith [m.cast_nonneg (α := ℝ)])

theorem recursive_extractor : RecursiveExtractor :=
  ⟨recursiveExtractor, explicit_recursiveExtractor, recursiveExtractor_extracts⟩

end AffineExtractors
