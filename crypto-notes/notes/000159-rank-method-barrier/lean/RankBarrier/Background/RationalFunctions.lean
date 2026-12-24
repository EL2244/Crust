import Mathlib

/-!
# Rational functions and their Taylor series

The field `K = F(z₁, …, z_h)`. A rational function `c` can be expanded around the generic point `z`, since no denominator
vanishes there. In particular it has an expansion `c(z + sx)` along every line.
-/

noncomputable section

namespace RankBarrier

/-- The field `K = F(z₁, …, z_h)`. -/
abbrev RationalFn (F : Type) [Field F] (h : ℕ) := FractionRing (MvPolynomial (Fin h) F)

variable {F τ ν : Type} [Field F] {h : ℕ}

local notation "K" => RationalFn F h

instance [Infinite F] : Infinite K := .of_injective _ (algebraMap F K).injective

/-- The generic point `z`. -/
def genericPoint (i : Fin h) : K := algebraMap (MvPolynomial (Fin h) F) K (.X i)

theorem algebraMap_C (a : F) : algebraMap (MvPolynomial (Fin h) F) K (.C a) = algebraMap F K a :=
  (IsScalarTower.algebraMap_apply F (MvPolynomial (Fin h) F) K a).symm

/-- Power series with constant terms `z₁, …, z_h` can be substituted into every rational function. -/
theorem exists_expansion (w : Fin h → MvPowerSeries τ K) (hw : ∀ i, (w i).constantCoeff = genericPoint i) :
    ∃ T : K →+* MvPowerSeries τ K, (∀ a : F, T (algebraMap F K a) = .C (algebraMap F K a)) ∧
      (∀ i, T (genericPoint i) = w i) ∧ ∀ c, (T c).constantCoeff = c := by
  let f := MvPolynomial.eval₂Hom (MvPowerSeries.C.comp (algebraMap F K)) w
  have constant : MvPowerSeries.constantCoeff.comp f = algebraMap _ K :=
    MvPolynomial.ringHom_ext (by simp [f, algebraMap_C]) (by simp [f, hw, genericPoint])
  have unit (b : nonZeroDivisors (MvPolynomial (Fin h) F)) : IsUnit (f b) := by
    rw [MvPowerSeries.isUnit_iff_constantCoeff, ← RingHom.comp_apply, constant]
    exact IsLocalization.map_units K b
  have identity : MvPowerSeries.constantCoeff.comp (IsLocalization.lift unit) = .id K :=
    IsLocalization.ringHom_ext (nonZeroDivisors (MvPolynomial (Fin h) F)) <| by
      rw [RingHom.comp_assoc, IsLocalization.lift_comp, constant, RingHom.id_comp]
  refine ⟨IsLocalization.lift unit, fun a => ?_, fun i => ?_, RingHom.congr_fun identity⟩
  · conv_lhs => rw [← algebraMap_C, IsLocalization.lift_eq]
    simp [f]
  · simp [genericPoint, f]

/-- An `F`-linear operator on `K` that commutes with the variables is multiplication by its value at `1`. -/
theorem eq_mul_of_commute_genericPoint (D : K →ₗ[F] K) (commute : ∀ i c, D (genericPoint i * c) = genericPoint i * D c)
    (c : K) : D c = c * D 1 := by
  have polynomial (a : MvPolynomial (Fin h) F) : ∀ c, D (algebraMap _ K a * c) = algebraMap _ K a * D c := by
    induction a using MvPolynomial.induction_on with
    | C a => exact fun c => by simpa only [algebraMap_C, Algebra.smul_def] using D.map_smul a c
    | add a b ha hb => simp only [map_add, add_mul, ha, hb, implies_true]
    | mul_X a i ha => exact fun c => by rw [RingHom.map_mul, mul_assoc, ha, mul_assoc]; exact congrArg _ (commute i c)
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (MvPolynomial (Fin h) F) c
  have hb : algebraMap _ K b ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hb
  apply mul_left_cancel₀ hb
  rw [← polynomial, ← mul_assoc, mul_div_cancel₀ _ hb, ← polynomial, mul_one]

/-! ## Expansion along a line -/

open PowerSeries

private theorem exists_alongLine (x : Fin h → K) :
    ∃ T : K →+* PowerSeries K, (∀ a : F, T (algebraMap F K a) = C (algebraMap F K a)) ∧
      (∀ i, T (genericPoint i) = C (genericPoint i) + C (x i) * X) ∧ ∀ c, constantCoeff (T c) = c :=
  exists_expansion (τ := Unit) _ fun i => (by simp : constantCoeff (C (genericPoint i) + C (x i) * X) = genericPoint i)

/-- `alongLine x c` is the power series `c(z + sx)` in `s`. -/
def alongLine (x : Fin h → K) : K →+* PowerSeries K := (exists_alongLine x).choose

@[simp] theorem alongLine_algebraMap (x : Fin h → K) (a : F) : alongLine x (algebraMap F K a) = C (algebraMap F K a) :=
  (exists_alongLine x).choose_spec.1 a

@[simp] theorem alongLine_genericPoint (x : Fin h → K) (i : Fin h) :
    alongLine x (genericPoint i) = C (genericPoint i) + C (x i) * X :=
  (exists_alongLine x).choose_spec.2.1 i

@[simp] theorem constantCoeff_alongLine (x : Fin h → K) (c : K) : constantCoeff (alongLine x c) = c :=
  (exists_alongLine x).choose_spec.2.2 c

/-- The coefficient of `s ^ k` in `u(z + sx)`, for a vector `u` of rational functions. -/
def lineDeriv (x : Fin h → K) (k : ℕ) (u : ν → K) : ν → K := fun i => coeff k (alongLine x (u i))

theorem lineDeriv_zero (x : Fin h → K) (u : ν → K) : lineDeriv x 0 u = u := funext fun _ => by simp [lineDeriv]

end RankBarrier
