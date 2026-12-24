import EkexMemory.Definitions.Dialogue

/-!
# The public power series

Λ is odd and satisfies Λ = (X / 2) (1 - Λ²), and ω is even. A party knows its series only at the times of one parity, so it can
compute coefficient `T` of a product exactly when the other factor is even or odd, as the case may be.
-/

noncomputable section
namespace EkexMemory
open PowerSeries Finset

theorem succ_div_two (i : ℕ) : (i + 1) / 2 = if i.bodd then i / 2 + 1 else i / 2 := by grind [Nat.bodd]

namespace Dialogue
variable {F : Type} [Field F] {T : ℕ} {c d : Bool} {f g : F⟦X⟧}

theorem coeff_mul_eq_zero {t : ℕ} (h : ∀ i j, i + j = t → coeff i f = 0 ∨ coeff j g = 0) : coeff t (f * g) = 0 := by
  rw [coeff_mul]
  exact sum_eq_zero fun p hp => mul_eq_zero.2 (h _ _ (HasAntidiagonal.mem_antidiagonal.1 hp))

/-- Up to degree `T`, the series has only powers of parity `c`. -/
def HasParity (T : ℕ) (c : Bool) (f : F⟦X⟧) : Prop := ∀ t ≤ T, t.bodd ≠ c → coeff t f = 0

namespace HasParity

theorem add (hf : HasParity T c f) (hg : HasParity T c g) : HasParity T c (f + g) := fun t le ne => by
  rw [map_add, hf t le ne, hg t le ne, add_zero]

theorem neg (hf : HasParity T c f) : HasParity T c (-f) := fun t le ne => by rw [map_neg, hf t le ne, neg_zero]

theorem sub (hf : HasParity T c f) (hg : HasParity T c g) : HasParity T c (f - g) := sub_eq_add_neg f g ▸ hf.add hg.neg

theorem mul (hf : HasParity T c f) (hg : HasParity T d g) : HasParity T (c ^^ d) (f * g) := fun t le ne =>
  coeff_mul_eq_zero fun i j h => by
    by_cases hi : i.bodd = c
    · exact .inr (hg j (by omega) fun hj => ne (by rw [← h, Nat.bodd_add, hi, hj]))
    · exact .inl (hf i (by omega) hi)

theorem one : HasParity T false (1 : F⟦X⟧) := fun t _ ne => by
  rw [coeff_one, ite_eq_right]; rintro rfl; exact ne rfl

protected theorem X : HasParity T true (X : F⟦X⟧) := fun t _ ne => by
  rw [coeff_X, ite_eq_right]; rintro rfl; exact ne rfl

protected theorem halfX : HasParity T true (halfX : F⟦X⟧) := fun t le ne => by
  rw [halfX, coeff_C_mul, HasParity.X t le ne, mul_zero]

protected theorem Λ : HasParity T true (Λ : F⟦X⟧) := by
  rintro t -
  rw [Λ, coeff_mk]
  induction t using Nat.strong_induction_on with | _ t ih => ?_
  intro even
  obtain _ | i := t
  · rw [lambda]
  rw [lambda, ite_eq_right (by rintro rfl; exact even rfl), sum_eq_zero, sub_zero, zero_div]
  intro j _
  by_cases hj : j.val.bodd = true
  · rw [ih (i - j) (by omega) (by grind [Nat.bodd]), mul_zero]
  · rw [ih j j.2 hj, zero_mul]

protected theorem ω : HasParity T false (ω : F⟦X⟧) := (HasParity.Λ.mul .halfX).neg

protected theorem series (hf : HasParity T false f) (hg : HasParity T true g) (i : ℕ) : HasParity T i.bodd (series f g i) := by
  have power (l : ℕ) : HasParity T false (ω ^ l : F⟦X⟧) := by
    induction l with
    | zero => simpa using one
    | succ l ih => exact pow_succ (ω : F⟦X⟧) l ▸ ih.mul .ω
  unfold series
  cases i.bodd
  exacts [(power _).mul hf, (power _).mul hg]

/-- Two series that differ only at times of the wrong parity give the same message. -/
theorem coeff_mul_congr {g' : F⟦X⟧} {i : ℕ} (hf : HasParity T i.bodd f) (hg : HasParity T (!c) (g - g'))
    (h : (T + i).bodd = c) : coeff T (f * g) = coeff T (f * g') := by
  rw [← sub_eq_zero, ← map_sub, ← mul_sub]
  refine hf.mul hg T le_rfl ?_
  rw [← h, Nat.bodd_add]
  cases T.bodd <;> cases i.bodd <;> simp

end HasParity

/-! ## The equation for Λ -/

theorem Λ_eq : (Λ : F⟦X⟧) = halfX * (1 - Λ * Λ) := by
  ext t
  rw [halfX, mul_assoc, coeff_C_mul]
  obtain _ | i := t
  · rw [coeff_zero_X_mul, mul_zero, Λ, coeff_mk, lambda]
  rw [coeff_succ_X_mul, map_sub, coeff_one, coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk, ← Fin.sum_univ_eq_sum_range]
  simp only [Λ, coeff_mk]
  rw [lambda, div_eq_inv_mul]

theorem X_eq_two_mul [NeZero (2 : F)] : (X : F⟦X⟧) = 2 * halfX := by
  rw [two_mul, halfX, ← add_mul, ← map_add, ← two_mul, mul_inv_cancel₀ (NeZero.ne _), map_one, one_mul]

/-- Number `i` of a dialogue comes from a multiple of `Xⁱ`. -/
theorem X_pow_dvd_series (hg : X ∣ g) (i : ℕ) : X ^ i ∣ series f g i := by
  have half : (X : F⟦X⟧) ∣ halfX := dvd_mul_left _ _
  have : (X : F⟦X⟧) ^ 2 ∣ ω := by
    rw [ω, dvd_neg, pow_two, Λ_eq]
    exact mul_dvd_mul (half.mul_right _) half
  conv_lhs => rw [← Nat.div_add_mod i 2, pow_add, pow_mul]
  refine mul_dvd_mul (pow_dvd_pow_of_dvd this _) ?_
  obtain h | h := Nat.mod_two_eq_zero_or_one i <;> simp [Nat.bodd, h, hg]

end Dialogue
end EkexMemory
