import Mathlib

/-!
# Quadratic families of matrices (Definition 7.1)

A family of matrices `M x` is *quadratic* if one fixed operator `G`, whose blocks are symmetric, can use a copy of a
state `u x` to apply `M x` without knowing `x`:

    G (v ⊗ u x) = M x v ⊗ u x + noise.

The paper records the dimension `N` of the states. We record a bound `L` on its natural logarithm.
-/

noncomputable section

namespace ThreeQueryLCC

open Matrix

variable {X Y m m' U : Type} [Fintype U]

/-- Unit vectors `state x` and symmetric matrices `block i j`, such that each entry of `M x` is the value of the
corresponding quadratic form at `state x`. -/
structure Realization (M : X → Matrix m m' ℝ) (U : Type) [Fintype U] where
  state : X → U → ℝ
  block : m → m' → Matrix U U ℝ
  unit : ∀ x, state x ⬝ᵥ state x = 1
  symm : ∀ i j, (block i j).IsSymm
  entry : ∀ x i j, state x ⬝ᵥ block i j *ᵥ state x = M x i j

variable [Fintype m] [Fintype m'] {M : X → Matrix m m' ℝ} {L L' ω ω' : ℝ}

/-- The `i`th block of the vector `G (v ⊗ u x)`. -/
def Realization.image (G : Realization M U) (x : X) (v : m' → ℝ) (i : m) : U → ℝ :=
  ∑ j, v j • G.block i j *ᵥ G.state x

/-- The squared length of the noise. Since the noise is orthogonal to `M x v ⊗ u x`, this is
`‖G (v ⊗ u x)‖² - ‖M x v‖²`. -/
def Realization.noise (G : Realization M U) (x : X) (v : m' → ℝ) : ℝ :=
  ∑ i, G.image x v i ⬝ᵥ G.image x v i - (M x *ᵥ v) ⬝ᵥ (M x *ᵥ v)

/-- **Definition 7.1.** The family `M` is `(N, ω)`-quadratic for some `N` with `ln N ≤ L`. -/
def IsQuadratic (M : X → Matrix m m' ℝ) (L ω : ℝ) : Prop :=
  ∃ (U : Type) (_ : Fintype U) (G : Realization M U),
    Real.log (Fintype.card U) ≤ L ∧ ∀ x v, G.noise x v ≤ ω * (v ⬝ᵥ v)

theorem dotProduct_self_nonneg (v : m → ℝ) : 0 ≤ v ⬝ᵥ v := dotProduct_self_star_nonneg v

theorem IsQuadratic.nonneg (h : IsQuadratic M L ω) : 0 ≤ L :=
  let ⟨_, _, _, hL, _⟩ := h
  (Real.log_natCast_nonneg _).trans hL

theorem IsQuadratic.mono (h : IsQuadratic M L ω) (hL : L ≤ L') (hω : ω ≤ ω') : IsQuadratic M L' ω' :=
  let ⟨U, _, G, size, noise⟩ := h
  ⟨U, _, G, size.trans hL, fun x v => (noise x v).trans (mul_le_mul_of_nonneg_right hω (dotProduct_self_nonneg v))⟩

/-- A subfamily of a quadratic family is quadratic. -/
theorem IsQuadratic.comp (h : IsQuadratic M L ω) (f : Y → X) : IsQuadratic (fun y => M (f y)) L ω :=
  let ⟨U, _, G, size, noise⟩ := h
  ⟨U, _, ⟨fun y => G.state (f y), G.block, fun _ => G.unit _, G.symm, fun _ => G.entry _⟩, size, fun y => noise (f y)⟩

end ThreeQueryLCC
