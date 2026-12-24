import NumberPartitioning.Scheme.Noise

/-!
# A test that notices one honest entry has a large Fourier coefficient

An honest entry and a uniform pair differ by a sum of `4k` characters, at the frequencies `(h s, h)` with `0 < |h| ≤ 2k`. Any
one of these frequencies reveals the secret `s`.
-/

noncomputable section
namespace NumberPartitioning.Parameters
open Finset
open ZMod (stdAddChar)
variable (P : Parameters) {q : ℕ} [NeZero q]

/-- The Fourier coefficient `G(y, h)` of a function `g` of a pair. -/
def coefficient (g : P.Pair q → ℝ) (y : ZMod q) (h : ZMod P.p) : ℂ :=
  (unif (P.Pair q)).cex fun v => g v * (stdAddChar (y * v.1) * stdAddChar (-(h * v.2)))

/-- The change in the mean of `g key v` when the uniform pair `v` is replaced by one more entry for the secret of `key`. -/
def meanChange (g : P.Key q → P.Pair q → ℝ) : ℝ :=
  (P.keyGen q).ex fun k => (P.entry k.2).ex (g k.1) - (unif (P.Pair q)).ex (g k.1)

theorem ex_entry (g : P.Pair q → ℝ) (s : ZMod q) :
    ((P.entry s).ex g : ℂ) = ∑ h ∈ P.frequencies, P.correlation h * P.coefficient g (h * s) h := by
  simp only [coefficient, ← Law.cex_const_mul, ← Law.cex_sum]
  rw [← Law.cex_ofReal, entry_eq, unif_prod, Law.cex_bind, Law.cex_bind]
  refine Law.cex_congr _ fun a => ?_
  rw [Law.cex_map, Law.cex_map, Law.cex_eq_sum_mass, Law.cex_eq_sum_mass, mass_noise]
  refine sum_congr rfl fun b _ => ?_
  rw [blur_eq_sum, mass_unif, ZMod.card, sum_div, sum_mul, mul_sum]
  refine sum_congr rfl fun h _ => ?_
  rw [fourierChar_mul_position, mul_assoc (h : ZMod q)]
  push_cast
  ring

theorem abs_change_le (g : P.Pair q → ℝ) (s : ZMod q) :
    |(P.entry s).ex g - (unif (P.Pair q)).ex g| ≤ ∑ h ∈ P.frequencies.erase 0, ‖P.coefficient g (h * s) h‖ := by
  have constant : P.correlation 0 * P.coefficient g ((0 : ℤ) * s) (0 : ℤ) = (unif (P.Pair q)).ex g := by
    simp [correlation_zero, coefficient, Law.cex_ofReal]
  rw [← Real.norm_eq_abs, ← Complex.norm_real, Complex.ofReal_sub, ex_entry,
    ← add_sum_erase _ _ (show 0 ∈ P.frequencies by rw [mem_Icc]; omega), constant, add_sub_cancel_left]
  refine (norm_sum_le _ _).trans (sum_le_sum fun h hh => ?_)
  rw [norm_mul, Complex.norm_real]
  exact mul_le_of_le_one_left (norm_nonneg _) (P.abs_correlation_le (mem_of_mem_erase hh))

/-- One of the `4k` frequencies accounts for its share of the change. -/
theorem exists_large_coefficient {q : Modulus P.m} {g : P.Key q → P.Pair q → ℝ} {δ : ℝ}
    (gap : 4 * P.k * δ < |P.meanChange g|) :
    ∃ h : ℤ, (h : ZMod q) ≠ 0 ∧ δ < (P.keyGen q).ex fun k => ‖P.coefficient (g k.1) (h * k.2) h‖ := by
  contrapose! gap with small
  have count : #(P.frequencies.erase 0) = 4 * P.k := by
    rw [card_erase_of_mem (by rw [mem_Icc]; omega), Int.card_Icc]
    omega
  have unit (h : ℤ) (hh : h ∈ P.frequencies.erase 0) : (h : ZMod q) ≠ 0 := fun zero => by
    rw [mem_erase, mem_Icc] at hh
    have : 8 * P.k < q.val := P.p_lt q
    exact hh.1 (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 zero) (by omega))
  calc |P.meanChange g| ≤ (P.keyGen q).ex fun k => ∑ h ∈ P.frequencies.erase 0, ‖P.coefficient (g k.1) (h * k.2) h‖ :=
        (Law.abs_ex_le _ _).trans (Law.ex_mono _ fun k => P.abs_change_le _ _)
    _ ≤ ∑ _h ∈ P.frequencies.erase 0, δ := by
        rw [Law.ex_sum]
        exact sum_le_sum fun h hh => small h (unit h hh)
    _ = 4 * P.k * δ := by rw [sum_const, count, nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat]

end NumberPartitioning.Parameters
