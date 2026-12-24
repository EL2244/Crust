import Mathlib

/-!
# Laurent series

A function on the curve is given by its expansions at `n` rational points, that is, by one Laurent series with
coefficients in the ring `𝔸 = Kⁿ`. The points are the poles of a function `v`, and `X = 1 / v` is the local parameter.
We read a series in powers of `v`. It has finitely many positive ones, and the highest, its *degree*, is the order of
its pole.
-/

noncomputable section

namespace RigidMatrices.Curve.Laurent

open scoped LaurentSeries
open PowerSeries (X)

variable {𝔸 : Type} [CommRing 𝔸]

/-- A power series as a Laurent series. -/
abbrev ofSeries : PowerSeries 𝔸 →+* 𝔸⸨X⸩ := HahnSeries.ofPowerSeries ℤ 𝔸

theorem algebraMap_eq {K : Type} [Field K] [Algebra K 𝔸] (a : K) :
    algebraMap K 𝔸⸨X⸩ a = ofSeries (PowerSeries.C (algebraMap K 𝔸 a)) := by
  rw [HahnSeries.algebraMap_apply', PowerSeries.algebraMap_apply]

/-! ## Powers of `v` -/

/-- The inverse of the local parameter. -/
def v : 𝔸⸨X⸩ := HahnSeries.single (-1) 1

/-- The power `v ^ d`, for an integer `d`. -/
def vpow (d : ℤ) : 𝔸⸨X⸩ := HahnSeries.single (-d) 1

theorem vpow_add (d e : ℤ) : (vpow (d + e) : 𝔸⸨X⸩) = vpow d * vpow e := by simp [vpow, add_comm]

theorem vpow_pow (d : ℤ) (q : ℕ) : (vpow d : 𝔸⸨X⸩) ^ q = vpow (q * d) := by simp [vpow]

@[simp] theorem vpow_natCast (d : ℕ) : (vpow d : 𝔸⸨X⸩) = v ^ d := by simp [vpow, v]

@[simp] theorem vpow_zero : (vpow 0 : 𝔸⸨X⸩) = 1 := rfl

@[simp] theorem vpow_one : (vpow 1 : 𝔸⸨X⸩) = v := rfl

theorem isUnit_vpow (d : ℤ) : IsUnit (vpow d : 𝔸⸨X⸩) := .of_mul_eq_one (vpow (-d)) (by simp [← vpow_add])

theorem vpow_mul_X (d : ℤ) (s : PowerSeries 𝔸) : vpow (d + 1) * ofSeries (X * s) = vpow d * ofSeries s := by
  simp [vpow, ← mul_assoc]

/-! ## Coefficients -/

/-- The coefficient of `v ^ k`. -/
def coeff (k : ℤ) : 𝔸⸨X⸩ →+ 𝔸 := HahnSeries.coeff.addMonoidHom (-k)

protected theorem ext {f g : 𝔸⸨X⸩} (h : ∀ k, coeff k f = coeff k g) : f = g := by
  ext k
  simpa [coeff] using h (-k)

theorem coeff_eq (k d : ℤ) (s : PowerSeries 𝔸) :
    coeff k (vpow d * ofSeries s) = if k ≤ d then PowerSeries.coeff (d - k).toNat s else 0 := by
  rw [coeff, HahnSeries.coeff.addMonoidHom_apply, vpow, HahnSeries.coeff_single_mul, one_mul, PowerSeries.coeff_coe]
  grind

/-- The coefficients can be prescribed. -/
theorem coeff_mk {c : ℤ → 𝔸} {d : ℤ} (bounded : ∀ k, d < k → c k = 0) (k : ℤ) :
    coeff k (vpow d * ofSeries (PowerSeries.mk fun i => c (d - i))) = c k := by
  rw [coeff_eq, PowerSeries.coeff_mk]
  split_ifs
  · congr 1; omega
  · exact (bounded k (by omega)).symm

end RigidMatrices.Curve.Laurent
