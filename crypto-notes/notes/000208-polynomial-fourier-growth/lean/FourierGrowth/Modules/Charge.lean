import FourierGrowth.Existence.Setting
import FourierGrowth.Modules.Euler
/-!
# The central charge (Definition 4.1)

Z(E) is 1 - q times the Hilbert series of `E`, at q = e^(-iϑ). So each dimension that is new in degree `j` counts as the
unit arrow of phase -jϑ, as in Section 2.2.
-/
noncomputable section
namespace FourierGrowth
open CategoryTheory Limits GradedModule Module Filter

variable {K : Type} [Field K] {n : ℕ} (ϑ : ℝ)

/-- The coefficient of z^j in the Hilbert series. -/
def hilbert (E : 𝒟 K n) (j : ℤ) : ℤ := euler ((evaluation _ _).obj ⟨j⟩) E

/-- The central charge Z(E). -/
def charge (E : 𝒟 K n) : ℂ := ∑ᶠ j : ℤ, (hilbert E j - hilbert E (j - 1)) * Complex.exp ((-j * ϑ : ℝ) * Complex.I)

theorem charge_of {M : GradedModule K n} (finite : M.IsFinite) : charge ϑ (.of finite) =
    ∑ᶠ j : ℤ, (finrank K (M.obj ⟨j⟩) - finrank K (M.obj ⟨j - 1⟩)) * Complex.exp ((-j * ϑ : ℝ) * Complex.I) := by
  simp only [charge, hilbert, euler_of, Int.cast_natCast]
  rfl

theorem GradedModule.IsFinite.eventually_finrank_eq {M : GradedModule K n} (finite : M.IsFinite) :
    ∀ᶠ j : ℤ in cofinite, finrank K (M.obj ⟨j + 1⟩) = finrank K (M.obj ⟨j⟩) := by
  rw [Int.cofinite_eq, eventually_sup]
  refine ⟨?_, finite.high.mono fun j h => (LinearEquiv.ofBijective _ h).finrank_eq.symm⟩
  filter_upwards [finite.low, (finite.twist 1).low] with j _ (_ : Subsingleton (M.obj ⟨j + 1⟩))
  rw [finrank_zero_of_subsingleton, finrank_zero_of_subsingleton]

/-- The sum that defines Z(E) is finite. -/
theorem finite_support_charge (E : 𝒟 K n) (z : ℤ → ℂ) :
    (Function.support fun j => (hilbert E j - hilbert E (j - 1)) * z j).Finite := by
  have constant : ∀ᶠ j in cofinite, hilbert E (j + 1) = hilbert E j := by
    filter_upwards [E.finite_support.eventually_all.2 fun i _ => (E.isFinite_H i).eventually_finrank_eq] with j h
    refine congrArg alternating (funext fun i => ?_)
    by_cases zero : IsZero (E.H i)
    exacts [(finrank_of_isZero (zero.obj _)).trans (finrank_of_isZero (zero.obj _)).symm, h i zero]
  refine eventually_cofinite.1 (((sub_left_injective (b := 1)).tendsto_cofinite.eventually constant).mono fun j h => ?_)
  simp [← h]

theorem charge_additive : IsAdditive (charge (K := K) (n := n) ϑ) := fun X E Y t => by
  have add (j) : hilbert E j = hilbert X j + hilbert Y j := euler_additive _ (fun _ h => h.finiteDimensional j) t
  refine .trans (finsum_congr fun j => ?_) (finsum_add_distrib (finite_support_charge X _) (finite_support_charge Y _))
  simp only [add, Int.cast_add]
  ring

/-- Equation (4.1). -/
theorem charge_twist (d : ℤ) (E : 𝒟 K n) :
    charge ϑ ((𝒟.twist d).obj E) = Complex.exp ((d * ϑ : ℝ) * Complex.I) * charge ϑ E := by
  have move (j) : hilbert ((𝒟.twist d).obj E) j = hilbert E (j + d) := euler_lift ..
  rw [charge, charge, mul_finsum]
  refine finsum_eq_of_bijective (· + d) (Equiv.addRight _).bijective fun j => ?_
  rw [move, move, sub_add_eq_add_sub, mul_left_comm, ← Complex.exp_add]
  congr 2
  push_cast
  ring

theorem charge_Res (E : 𝒟 K (n + 1)) : charge ϑ (𝒟.Res.obj E) = charge ϑ E := by
  have same (j) : hilbert (𝒟.Res.obj E) j = hilbert E j := euler_lift ..
  simp only [charge, same]

/-- The field and the angle that are fixed throughout Sections 4 and 5. -/
structure Parameters where
  K : Type
  [field : Field K]
  ϑ : ℝ
  pos : 0 < ϑ
  small : ϑ < Real.pi / 5

attribute [instance] Parameters.field

instance (σ : Parameters) : Arrows (𝒟 σ.K n) σ.ϑ where
  Z := charge σ.ϑ
  Z_additive := charge_additive σ.ϑ
  twist := 𝒟.twist
  Z_twist := charge_twist σ.ϑ
  standard := 𝒟.standard
  bounded E :=
    ⟨E.property.1.1.imp fun _ => (ObjectProperty.tStructure_isGE_iff ..).2,
      E.property.1.2.imp fun _ => (ObjectProperty.tStructure_isLE_iff ..).2⟩
  twist_isLE _ E _ h := 𝒟.isLE_iff.2 fun i lt =>
    (Functor.map_isZero _ (𝒟.isLE_iff.1 h i lt)).of_iso (𝒟.homologyLift _ E i)

end FourierGrowth
