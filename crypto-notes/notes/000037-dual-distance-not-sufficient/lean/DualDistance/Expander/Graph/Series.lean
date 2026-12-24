import DualDistance.Background.Filtration
import Shared.Algebra.Polynomial.Taylor

/-!
# Power series in which both variables can be translated

The variable `x` of a series in `x` and `y` can be translated if the coefficient of each power of `y`, which we call a
*row*, is a polynomial. Section 6.2 works with series that have this property for both variables. Such a series can be
read in rows in two ways, with the names of the variables exchanged, so everything about rows is proved once and used
twice.

The main result is `Rows.sum_order_lt`: since a row has no more roots than its degree, the translates of a series cannot
all be divisible by high powers of `x`.
-/

noncomputable section
namespace DualDistance
open Finset Polynomial

variable (K : Type) [Field K]

/-- Power series in `y` whose coefficients are polynomials in `x`. -/
abbrev Rows : Type := PowerSeries K[X]

namespace Rows
variable {K} {s s' : Rows K} {i j : ℕ}

/-- The variable in which the rows are polynomials. -/
def x : Rows K := PowerSeries.C X

/-- The variable whose powers number the rows. -/
def y : Rows K := PowerSeries.X

/-- The coefficient of `xⁱ yʲ`. -/
def coeff (i j : ℕ) : Rows K →ₗ[K] K := lcoeff K i ∘ₗ (PowerSeries.coeff j).restrictScalars K

theorem coeff_apply : coeff i j s = (PowerSeries.coeff j s).coeff i := rfl

theorem coeff_mul :
    coeff i j (s * s') = ∑ b ∈ antidiagonal j, ∑ a ∈ antidiagonal i, coeff a.1 b.1 s * coeff a.2 b.2 s' := by
  simp [coeff_apply, PowerSeries.coeff_mul, Polynomial.coeff_mul]

theorem coeff_x_pow_mul (a : ℕ) : coeff i j (x ^ a * s) = if a ≤ i then coeff (i - a) j s else 0 := by
  rw [coeff_apply, x, ← map_pow, PowerSeries.coeff_C_mul, coeff_X_pow_mul', coeff_apply]

theorem coeff_y_pow_mul (b : ℕ) : coeff i j (y ^ b * s) = if b ≤ j then coeff i (j - b) s else 0 := by
  rw [coeff_apply, y, PowerSeries.coeff_X_pow_mul']
  split_ifs <;> rfl

theorem coeff_monomial (a b : ℕ) : coeff i j (x ^ a * y ^ b : Rows K) = if i = a ∧ j = b then 1 else 0 := by
  rw [coeff_apply, x, y, ← map_pow, PowerSeries.coeff_C_mul_X_pow]
  by_cases h : j = b <;> simp [h]

/-- The constant term. -/
def constant : Rows K →ₐ[K] K where
  __ := constantCoeff.comp PowerSeries.constantCoeff
  commutes' c := by simp [PowerSeries.algebraMap_apply]

theorem constant_apply : constant s = coeff 0 0 s := by simp [constant, coeff_apply]

@[simp] theorem constant_x : constant (x : Rows K) = 0 := by simp [constant_apply, coeff_apply, x]

@[simp] theorem constant_y : constant (y : Rows K) = 0 := by simp [constant_apply, coeff_apply, y]

/-- The substitution of `x + t` for `x`. -/
def translate (t : K) : Rows K →ₐ[K] Rows K := PowerSeries.mapAlgHom (taylorAlgHom t)

theorem row_translate (t : K) : PowerSeries.coeff j (translate t s) = taylor t (PowerSeries.coeff j s) := rfl

@[simp] theorem translate_x (t : K) : translate t x = x + algebraMap K (Rows K) t := by
  simp [translate, x, PowerSeries.mapAlgHom_apply, PowerSeries.algebraMap_apply]

@[simp] theorem translate_y (t : K) : translate t y = y := by simp [translate, y, PowerSeries.mapAlgHom_apply]

variable (K) in
/-- `slope K ν D` consists of the series whose monomials `xⁱ yʲ` all satisfy `i ≤ D + ν j`. -/
def slope (ν : ℕ) : Filtration K (Rows K) where
  level D :=
    { carrier := {s | ∀ i j : ℕ, D + ν * j < i → coeff i j s = 0}
      zero_mem' := fun _ _ _ => map_zero _
      add_mem' := fun hs hs' i j h => by rw [map_add, hs i j h, hs' i j h, add_zero]
      smul_mem' := fun c _ hs i j h => by rw [map_smul, hs i j h, smul_zero] }
  monotone _ _ le _ hs i j h := hs i j (by omega)
  one_mem' i j h := by
    have := coeff_monomial (K := K) (i := i) (j := j) 0 0
    rwa [pow_zero, pow_zero, mul_one, ite_eq_right] at this
    rintro ⟨rfl, rfl⟩
    simp at h
  mul_mem {D D' s s'} hs hs' i j h := by
    refine coeff_mul.trans (sum_eq_zero fun b hb => sum_eq_zero fun a ha => ?_)
    rw [← HasAntidiagonal.mem_antidiagonal.1 ha, ← HasAntidiagonal.mem_antidiagonal.1 hb, Nat.cast_add, mul_add] at h
    by_cases first : D + ν * b.1 < a.1
    · rw [hs _ _ first, zero_mul]
    · rw [hs' a.2 b.2 (by omega), mul_zero]

theorem monomial_mem_slope (ν a b : ℕ) : x ^ a * y ^ b ∈ slope K ν (a - ν * b) := fun i j h => by
  rw [coeff_monomial, ite_eq_right]
  rintro ⟨rfl, rfl⟩
  omega

theorem x_mem_slope (ν : ℕ) : x ∈ slope K ν 1 := by simpa using monomial_mem_slope (K := K) ν 1 0

theorem y_mem_slope (ν : ℕ) : y ∈ slope K ν (-ν) := by simpa using monomial_mem_slope (K := K) ν 0 1

/-- The *order* of a series is the exponent of the largest power of `y` that divides it. Translation preserves it. -/
@[simp] theorem order_translate (t : K) : (translate t s).order = s.order :=
  PowerSeries.order_eq.2 <| by
    simpa only [row_translate, ne_eq, taylor_eq_zero] using PowerSeries.order_eq.1 (rfl : s.order = _)

/-- `s'` is `s` with the two variables exchanged. -/
def Transposes (s s' : Rows K) : Prop := ∀ i j, coeff i j s = coeff j i s'

theorem Transposes.symm (h : Transposes s s') : Transposes s' s := fun i j => (h j i).symm

theorem Transposes.eq_zero (h : Transposes s s') (zero : s' = 0) : s = 0 :=
  PowerSeries.ext fun j => Polynomial.ext fun i => by simpa [zero, coeff_apply] using h i j

theorem transposes_monomial (a b : ℕ) : Transposes (x ^ a * y ^ b : Rows K) (x ^ b * y ^ a) := fun i j => by
  simp only [coeff_monomial, and_comm]

/-- Let `s` have no monomial with `i ≥ μ j`. Then its first nonzero row has degree less than `μ` times its order. At
each point `t`, this row vanishes at least to the order of the translate of `s` in the other variable. -/
theorem sum_order_lt [Fintype K] {μ : ℕ} {s' : K → Rows K} (hs : s ≠ 0) (steep : s ∈ slope K μ (-1))
    (h : ∀ t, Transposes (translate t s) (s' t)) : ∑ t, (s' t).order.toNat < μ * s.order.toNat := by
  have row := PowerSeries.coeff_order hs
  refine (sum_le_natDegree_of_hasseDeriv_eq_zero row fun t _ i hi => ?_).trans_lt ?_
  · rw [← taylor_coeff, ← row_translate, ← coeff_apply, h t, coeff_apply, PowerSeries.coeff_of_lt_order_toNat i hi,
      coeff_zero]
  · by_contra! large
    exact leadingCoeff_ne_zero.2 row (steep _ s.order.toNat (by zify at large; omega))

end Rows

/-- Series in `x` and `y` in which the coefficient of each power of either variable is a polynomial in the other. Such a
series is given by its two readings in rows. -/
def seriesAlgebra : Subalgebra K (Bool → Rows K) where
  carrier := {s | (s true).Transposes (s false)}
  zero_mem' _ _ := by simp
  one_mem' := by simpa using Rows.transposes_monomial (K := K) 0 0
  add_mem' hs hs' i j := by simp only [Pi.add_apply, map_add, hs i j, hs' i j]
  mul_mem' hs hs' i j := by
    rw [Pi.mul_apply, Pi.mul_apply, Rows.coeff_mul, Rows.coeff_mul, Finset.sum_comm]
    exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => congrArg₂ _ (hs _ _) (hs' _ _)
  algebraMap_mem' c i j := by
    simpa [Algebra.algebraMap_eq_smul_one] using congrArg (c * ·) (Rows.transposes_monomial (K := K) 0 0 i j)

@[inherit_doc seriesAlgebra] def Series : Type := seriesAlgebra K

instance : CommRing (Series K) := inferInstanceAs (CommRing (seriesAlgebra K))
instance : Algebra K (Series K) := inferInstanceAs (Algebra K (seriesAlgebra K))

namespace Series
variable {K}

/-- The reading whose rows are polynomials in `x`. -/
def inX : Series K →ₐ[K] Rows K := (Pi.evalAlgHom K _ true).comp (seriesAlgebra K).val

/-- The reading whose rows are polynomials in `y`. -/
def inY : Series K →ₐ[K] Rows K := (Pi.evalAlgHom K _ false).comp (seriesAlgebra K).val

theorem transposes (s : Series K) : (inX s).Transposes (inY s) := s.2

/-- The series with two given readings. -/
def mk (s s' : Rows K) (h : s.Transposes s') : Series K := ⟨fun first => bif first then s else s', h⟩

/-- The first variable. -/
def x : Series K := mk Rows.x Rows.y (by simpa using Rows.transposes_monomial (K := K) 1 0)

/-- The second variable. -/
def y : Series K := mk Rows.y Rows.x x.transposes.symm

@[simp] theorem inX_x : inX (x : Series K) = Rows.x := rfl
@[simp] theorem inX_y : inX (y : Series K) = Rows.y := rfl
@[simp] theorem inY_x : inY (x : Series K) = Rows.y := rfl
@[simp] theorem inY_y : inY (y : Series K) = Rows.x := rfl

end Series
end DualDistance
