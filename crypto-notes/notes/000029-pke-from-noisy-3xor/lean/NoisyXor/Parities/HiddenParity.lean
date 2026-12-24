import NoisyXor.Notions
import Shared.Probability.Bernoulli
import Shared.Probability.Fourier.Cube
import Shared.Complexity.Math.F2

/-! # Every predicate hides a noisy parity

Take a minimal nonempty set of arguments whose sum is correlated with the predicate. When the other arguments are uniform,
the mean of the output depends only on this sum. Drawing the output again, with suitable odds, gives the noise the same
rate for both values of the sum. -/

noncomputable section
namespace NoisyXor.Parities
open Complexity Cryptography Cube

variable {k : ℕ}

/-- The string `z` with its bits outside `S` replaced by uniform ones. -/
def forget (S : Finset (Fin k)) (z : Str k) : Law (Str k) := Law.pi fun l => if l ∈ S then .pure (z l) else unif F2

/-- If the arguments outside `set` are forgotten and the output is redrawn, then `P` is a parity with noise of rate `μ`. -/
structure HiddenParity (P : Predicate k) (μ : ℝ) where
  set : Finset (Fin k)
  nonempty : set.Nonempty
  redraw : F2 → Law F2
  parity (z) : ((forget set z).bind P).bind redraw = (bernoulliBit μ).map (∑ l ∈ set, z l + ·)

/-! ## Bits with a given bias -/

theorem eq_of_bias_eq {μ ν : Law F2} (h : μ.ex bitSign = ν.ex bitSign) : μ = ν := Law.ext' fun φ => by
  have affine (b : F2) : φ b = (φ 0 + φ 1) / 2 + (φ 0 - φ 1) / 2 * bitSign b := by
    rcases F2.eq_zero_or_one b with rfl | rfl
    · rw [bitSign_zero]; ring
    · rw [bitSign_one]; ring
  rw [μ.ex_congr affine, ν.ex_congr affine]
  simp only [Law.ex_add, Law.ex_const, Law.ex_const_mul, h]

/-- A bit of bias `b`. -/
def biased (b : ℝ) : Law F2 := bernoulliBit ((1 - b) / 2)

theorem bias_biased {b : ℝ} (h : |b| ≤ 1) : (biased b).ex bitSign = b := by
  obtain ⟨lower, upper⟩ := abs_le.1 h
  rw [biased, ex_bernoulliBit (by linarith) (by linarith), bitSign_zero, bitSign_one]
  ring

/-! ## A minimal set -/

theorem exists_minimal_set {f : Str k → ℝ} (varies : ∃ z z', f z ≠ f z') :
    ∃ S, S.Nonempty ∧ coeff f S ≠ 0 ∧ ∀ T ⊂ S, T.Nonempty → coeff f T = 0 := by
  have some : ∃ S, S.Nonempty ∧ coeff f S ≠ 0 := by
    obtain ⟨z, z', ne⟩ := varies
    by_contra none
    refine ne ((sum_coeff_mul_chi f z).symm.trans (.trans (Finset.sum_congr rfl fun S _ => ?_) (sum_coeff_mul_chi f z')))
    rcases S.eq_empty_or_nonempty with rfl | hS
    · rw [chi_empty, chi_empty]
    · rw [show coeff f S = 0 from by_contra fun h => none ⟨S, hS, h⟩, zero_mul, zero_mul]
  obtain ⟨S, minimal⟩ := exists_minimal_of_wellFoundedLT _ some
  exact ⟨S, minimal.1.1, minimal.1.2, fun T sub hT => by_contra fun h => minimal.not_prop_of_lt sub ⟨hT, h⟩⟩

/-- Forgetting keeps the characters inside `S` and kills the others. -/
theorem ex_forget_chi (S T : Finset (Fin k)) (z : Str k) : (forget S z).ex (chi T) = if T ⊆ S then chi T z else 0 := by
  refine (Law.ex_pi_prod_finset _ T fun _ (b : F2) => bitSign b).trans ?_
  split_ifs with sub
  · exact Finset.prod_congr rfl fun l hl => by rw [ite_eq_left (sub hl), Law.ex_pure]
  · obtain ⟨l, hl, out⟩ := Finset.not_subset.1 sub
    exact Finset.prod_eq_zero hl (by rw [ite_eq_right out, ex_unif_bitSign])

theorem ex_forget_of_minimal {f : Str k → ℝ} {S : Finset (Fin k)} (hS : S.Nonempty)
    (minimal : ∀ T ⊂ S, T.Nonempty → coeff f T = 0) (z : Str k) : (forget S z).ex f = coeff f ∅ + coeff f S * chi S z := by
  have term (T : Finset (Fin k)) : coeff f T * (forget S z).ex (chi T) =
      (if T = ∅ then coeff f ∅ else 0) + if T = S then coeff f S * chi S z else 0 := by
    rw [ex_forget_chi]
    rcases T.eq_empty_or_nonempty with rfl | hT
    · simp [hS.ne_empty.symm, chi_empty]
    rcases eq_or_ne T S with rfl | ne
    · simp [hT.ne_empty]
    by_cases sub : T ⊆ S
    · simp [hT.ne_empty, ne, minimal T (Finset.ssubset_iff_subset_ne.2 ⟨sub, ne⟩) hT]
    · simp [hT.ne_empty, ne, sub]
  rw [ex_eq_sum_coeff, Finset.sum_congr rfl fun T _ => term T]
  simp [Finset.sum_add_distrib]

/-- **Every nonconstant predicate hides a noisy parity.** If `c` is the Fourier coefficient of the minimal set, then the
parity has the bias `c ^ 2 / 2`. -/
theorem exists_hiddenParity {P : Predicate k} (varies : ∃ z z', P z ≠ P z') :
    ∃ μ, 0 ≤ μ ∧ μ < 1 / 2 ∧ Nonempty (HiddenParity P μ) := by
  let f (z : Str k) : ℝ := (P z).ex bitSign
  obtain ⟨S, hS, correlated, minimal⟩ := exists_minimal_set (f := f) <|
    let ⟨z, z', ne⟩ := varies; ⟨z, z', mt eq_of_bias_eq ne⟩
  have bounded (T : Finset (Fin k)) : |coeff f T| ≤ 1 :=
    (abs_coeff_le f T).trans (Law.ex_le_const _ fun z => Law.abs_ex_le_const _ fun b => (abs_bitSign b).le)
  have mean := ex_forget_of_minimal hS minimal
  obtain ⟨lower₀, upper₀⟩ := abs_le.1 (bounded ∅)
  obtain ⟨lower, upper⟩ := abs_le.1 (bounded S)
  generalize coeff f S = c at *
  generalize coeff f ∅ = c₀ at *
  have pos : 0 < c ^ 2 := by positivity
  have small : c ^ 2 ≤ 1 := by nlinarith
  refine ⟨(1 - c ^ 2 / 2) / 2, by linarith, by linarith, ⟨S, hS, fun y => biased (c / 2 * (bitSign y - c₀)), fun z => ?_⟩⟩
  have allowed (y : F2) : |c / 2 * (bitSign y - c₀)| ≤ 1 := by
    rcases bitSign_eq_or y with h | h <;> rw [h, abs_le] <;> constructor <;> nlinarith
  apply eq_of_bias_eq
  calc _ = c / 2 * ((forget S z).ex f - c₀) := by
        simp only [Law.ex_bind, bias_biased (allowed _), Law.ex_const_mul, Law.ex_sub, Law.ex_const, f]
    _ = chi S z * (biased (c ^ 2 / 2)).ex bitSign := by
        rw [mean, bias_biased (abs_le.2 ⟨by linarith, by linarith⟩)]; ring
    _ = _ := by simp only [Law.ex_map, bitSign_add, Law.ex_const_mul, chi_eq_bitSign_sum, biased]

end NoisyXor.Parities
