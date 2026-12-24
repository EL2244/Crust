import LatticeGap.LatticeAlgorithms.Gram
import LatticeGap.Statements
/-! # Parity queries and simulators (Definitions 9.1 and 9.3) -/
noncomputable section
namespace LatticeGap
open Complexity Matrix

variable {n : ℕ}

theorem Gram.isUnit_det_rat (G : Gram n) : IsUnit G.rat.det := isUnit_iff_ne_zero.2 fun zero =>
  G.posDef.det_pos.ne' (((Rat.castHom ℝ).map_det G.rat).symm.trans (by simp [zero]))

/-- The offset `x = t - y` of a target from a lattice point. -/
def offset (t : Fin n → Binary ℚ) (y : Fin n → ℤ) : Fin n → ℝ := fun i => (t i).val - y i

/-- A normalized instance with the solution `y`: the minimum distance is at least `3 n ^ (3/4)`, and the target `t` is
within distance 1 of `y`. -/
structure IsNormalized (G : Gram n) (t : Fin n → Binary ℚ) (y : Fin n → ℤ) : Prop where
  sparse : ∀ z : Fin n → ℤ, z ≠ 0 → gap n ^ 2 ≤ quad G.real (ofInt z)
  near : quad G.real (offset t y) ≤ 1

/-- What a simulator is given: an instance, a question about the parity of `mask ⬝ᵥ y`, and the share `τ` of the noise
that it is to add itself. The paper's `p` is half of `mask`. -/
structure Query (n : ℕ) where
  gram : Gram n
  target : Fin n → Binary ℚ
  mask : Fin n → F2
  τ : Binary ℚ

instance : Coded (Query n) :=
  .comap (fun Q => (Q.gram, Q.target, Q.mask, Q.τ)) fun ⟨_, _, _, _⟩ ⟨_, _, _, _⟩ h => by cases h; rfl

/-- `sim` draws from `H 0` or `H 1`, as the unknown parity decides, up to the error `δ`. The second argument of `H` is a
factor on the variance of the noise, and it depends on the unknown length of the offset. -/
def Simulates {X : Type} (δ : ℝ) (sim : Query n → Law X) (H : F2 → ℝ → Law X) : Prop :=
  ∀ (Q : Query n) (y : Fin n → ℤ), IsNormalized Q.gram Q.target y → 1 / 2 ≤ Q.τ.val →
    Close δ (sim Q) (H (Q.mask ⬝ᵥ ofInt y) (Q.τ.val + quad Q.gram.real (offset Q.target y) / 2))

end LatticeGap
