import Vrf.Math.Cosets.Main
/-! # The premises hold together, and the one on x is needed -/
noncomputable section
namespace Vrf.Math.Cosets.Witness
open Common Digest Vrf.Math.Ring

instance : Pow2 32768 := ⟨15, by norm_num⟩
/-- The vector (2) is nonzero modulo 4. -/
theorem nonzero : Nonzero (2 ^ 2) fun _ : Fin 1 => (const 2 : Poly 256 ℤ) := ⟨0, 0, by decide⟩
/-- The vector (1) is a multiple of no positive power of 1 + X. -/
theorem shallow : Shallow 32768 (256 - 4 + 1) fun _ : Fin 1 => (1 : Poly 256 ℤ) := ⟨0, fun h => by
  rw [map_one, ← gen_eq (by norm_num)] at h
  haveI : Fact (1 < 32768) := ⟨by norm_num⟩
  exact gen_nilpotent.not_isUnit ((isUnit_pow_iff (by norm_num)).1 (isUnit_of_dvd_one h))⟩
/-- Some character modulo 2^15 is not trivial on the multiples of 4. -/
theorem character : ∃ (χ : AddChar (ZMod 32768) ℂ) (w : ZMod 32768), χ (2 ^ 2 * w) ≠ 1 :=
  ⟨ZMod.stdAddChar, 1, fun h => by
    have := ZMod.injective_stdAddChar (h.trans (AddChar.map_zero_eq_one _).symm)
    revert this; decide⟩
/-- At x = 0 the mean of a character is 1: the premise on x is needed. -/
theorem needed (χ : AddChar (Fin 1 → Poly 256 (ZMod 32768)) ℂ) :
    ∑ A : Mat (Fin 1) (Fin 1) 256 32768, χ (app A 0) ≠ 0 := by
  have (A : Mat (Fin 1) (Fin 1) 256 32768) : app A 0 = 0 := funext fun _ => by simp [app]
  simp only [this, AddChar.map_zero_eq_one, Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_univ]
  exact_mod_cast Fintype.card_ne_zero
end Vrf.Math.Cosets.Witness
