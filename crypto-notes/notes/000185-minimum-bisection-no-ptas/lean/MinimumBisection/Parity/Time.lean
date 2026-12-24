import MinimumBisection.Parity.Cubes

/-!
# The second system is explicit

Every random choice is a point of the table, a direction, a constraint, or an element of a fixed finite set, and an
equation depends on a constant number of choices.
-/

noncomputable section

namespace MinimumBisection

open Complexity

variable {I : Type} [Coded I]

/-- Scattering keeps a test explicit, because its arity is constant. -/
theorem Explicit.scatter {U : I → Type} [∀ a, Coded (U a)] [∀ a, AddCommGroup (U a)] {n r : ℕ}
    {T : ∀ a, Law (Equation n (U a))} {κ : ∀ a, Law (Fin r → U a)} (hT : Explicit T) (hκ : Explicit κ)
    (add : PAdd enc U) : Explicit fun a => (T a).bind (Equation.scatter (κ a)) :=
  (hT.prod (.pi fun _ : Fin n => hκ)).map (fun _ p => Equation.ofTable (fun i c => p.1.var i + p.2 i c) p.1.rhs)
    (by polytime)

variable {F : Type} [Field F] [Fintype F] [Algebra (ZMod 2) F] [Coded F]

local notation "𝒬" => Quad (Fin 4 → F)
local notation "𝒜" => Aff (Fin 4 → F)

/-! Each test is a polynomial-time function of a tuple of independent choices. -/

section Tests
variable {X : I → Type} [∀ a, Coded (X a)] {S : ∀ a, Law (QuadraticConstraint F (X a))}

theorem explicit_constraintTest (hS : Explicit S) : Explicit fun a => constraintTest (S a) :=
  ((hS.prod (.prod (.const F) (.const (Fin 11 → 𝒬)))).map (γ := fun a => Equation (11 * 2) (Var F (X a)))
    (fun _ (s, c, p) => valuesEquation s.point (fun i => traceBit c (s.Q i)) p) (by polytime) :)

variable [∀ a, Finite (X a)] [∀ a, Nonempty (X a)] (point : Explicit fun a => unif (X a))
include point

theorem explicit_affineTest : Explicit fun a => affineTest (X a) (Fin 4 → F) :=
  ((point.prod (.prod (.const 𝒬) (.prod (.const 𝒬) (.const 𝒬)))).map (γ := fun a => Equation 4 (Var F (X a)))
    (fun _ (x, p, p', p'') => ⟨![(x, p), (x, p'), (x, p''), (x, p + p' + p'')], 0⟩) (by polytime) :)

theorem explicit_complementTest : Explicit fun a => complementTest (X a) (Fin 4 → F) :=
  ((point.prod (.const 𝒬)).map (γ := fun a => Equation 2 (Var F (X a)))
    (fun _ (x, p) => ⟨![(x, p), (x, p + 1)], 1⟩) (by polytime) :)

theorem explicit_productTest : Explicit fun a => productTest (X a) (Fin 4 → F) :=
  -- The product is looked up in a fixed table.
  have lookUp (table : 𝒜 → 𝒜 → 𝒬) :=
    (point.prod (.prod (.const 𝒜) (.prod (.const 𝒜) (.const 𝒬)))).map (γ := fun a => Equation 2 (Var F (X a)))
      (fun _ (x, l, l', p) => ⟨![(x, p), (x, p + table l l')], 0⟩) (by polytime)
  lookUp (Aff.times · ·)

theorem explicit_test (hS : Explicit S) : ∀ t, Explicit fun a => test (S a) t
  | .affine => explicit_affineTest point
  | .complement => explicit_complementTest point
  | .product => explicit_productTest point
  | .constraint => explicit_constraintTest hS

end Tests

variable {m : I → ℕ} {H : ∀ a, Law (Fin (m a) → F)} (τ : (Fin 8 → ZMod 2) →ₗ[ZMod 2] F)

theorem explicit_cube (hH : Explicit H) : Explicit fun a => cube τ (H a) :=
  ((hH.prod (.prod (.const F) (.const (Fin 8 → 𝒬)))).map (γ := fun a => Fin 255 → Var F (Fin (m a) → F))
    (fun _ ω c => ((τ (corner c) * ω.2.1) • ω.1, ∑ i, (corner c).1 i • ω.2.2 i)) (by polytime) :)

/-- The second system is a mixture of the four scattered tests. -/
theorem explicit_scatter_firstSystem {S : ∀ a, Law (QuadraticConstraint F (Fin (m a) → F))} (hm : PTime enc m)
    (hX : Listed enc fun a => Fin (m a) → F) (hH : Explicit H) (hS : Explicit S) :
    Explicit fun a => scatter (cube τ (H a)) (firstSystem (S a)) :=
  Explicit.mixture fun c : Σ t, Fin (Kind.weight t) =>
    ((explicit_test (.unif hX) hS c.1).scatter (explicit_cube τ hH) (by ptime)).map
      (fun _ E => (⟨_, E⟩ : Σ n, Equation n _)) (by ptime)

end MinimumBisection
