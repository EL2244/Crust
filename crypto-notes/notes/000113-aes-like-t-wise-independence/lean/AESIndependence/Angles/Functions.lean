import AESIndependence.Angles.Representation

/-!
# The representation on functions, and what it contains

A group that permutes a finite set acts on the functions on that set. The functions on tuples of states are one example,
and the regular representation is another. `Embedding` carries inequalities from these to other representations.
-/

noncomputable section
namespace AESIndependence.OrthRep
open scoped RealInnerProductSpace

variable {G H E E' : Type} [Group G] [Group H] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup E'] [InnerProductSpace ℝ E'] {Ω : Type} [Fintype Ω]

theorem _root_.AESIndependence.inner_eq_sum (f f' : EuclideanSpace ℝ Ω) : ⟪f, f'⟫ = ∑ x, f x * f' x := by
  simp [PiLp.inner_apply, mul_comm]

variable (G Ω) in
/-- The action on the functions on `Ω`. For `Ω = G` it is the regular representation. -/
def onFunctions [MulAction G Ω] : OrthRep G (EuclideanSpace ℝ Ω) where
  act.toFun g := (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (MulAction.toPerm g)).toLinearMap
  act.map_one' := by ext; simp
  act.map_mul' g h := by ext; simp [mul_smul]
  inner_map_map _ := LinearIsometryEquiv.inner_map_map _
  finite := inferInstance

@[simp] theorem onFunctions_apply [MulAction G Ω] (g : G) (f : EuclideanSpace ℝ Ω) (x : Ω) :
    onFunctions G Ω g f x = f (g⁻¹ • x) := rfl

/-- `ρ` lies in a sum of copies of `σ`. -/
def EmbedsIn (ρ : OrthRep G E) (σ : OrthRep G E') : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (φ : ι → E →ₗ[ℝ] E'),
    (∀ i g f, φ i (ρ g f) = σ g (φ i f)) ∧ ∀ f, ‖f‖ ^ 2 = ∑ i, ‖φ i f‖ ^ 2

end AESIndependence.OrthRep
