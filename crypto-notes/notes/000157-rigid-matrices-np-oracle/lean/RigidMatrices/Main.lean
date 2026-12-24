import RigidMatrices.Claims
import RigidMatrices.Curve
import RigidMatrices.Halving
import RigidMatrices.Output
import RigidMatrices.Prover
import RigidMatrices.Round
import RigidMatrices.Valiant
import Shared.Algebra.Fields.Defs

/-!
# The main theorem and its corollary

Each step of the proof comes from one of the files imported above. The second theorem is in `AlmostLinear.lean`.
-/

noncomputable section

namespace RigidMatrices

open Filter FiniteField

/-- The prover decomposes a matrix over a quadratic extension by decomposing its two coordinates. -/
theorem decomposes_extension {F K : Type} [Field F] [Fintype F] [Field K] [Fintype K] [Algebra F K]
    (θ : Module.Basis (Fin 2) F K) (c : ℕ) : Decomposes K (Incompressible (F := F) c) c := by
  intro Γ _ M hM
  have examine (f : K → F) := OrAborts.examine (Hard := Incompressible c) (fun γ => (M γ).map f)
    (by checkable) (by checkable) (by checkable)
  have coordinates := OrAborts.forall_finite fun i => examine fun x => θ.repr x i
  refine coordinates.mono fun _ easy => .mono ?_ (Nat.mul_div_le _ 2) (Nat.mul_div_le _ 2)
  exact .of_coordinates θ fun i => not_not.1 fun no => easy i ⟨rfl, no⟩

/-- **Rigid matrices with an NP oracle** (Theorem 1.1). -/
theorem rigid_at_linear_rank : RigidAtLinearRank := by
  intro F _ _ _
  -- Over the quadratic extension of the field there are curves with many points.
  have θ := Module.finBasisOfFinrankEq F (ExtensionOfDegree F 2) (finrank_extensionOfDegree F two_ne_zero)
  have curves := hasCurves (ExtensionOfDegree F 2) ⟨Fintype.card F, by rw [card_extension F two_ne_zero, sq]⟩
  -- With their help any number of equations reduce to a fixed number of claims,
  obtain ⟨claims⟩ := few_claims curves
  -- so a round can halve any system.
  obtain ⟨halving⟩ := claims.halvingReduction
  -- Repeated halving gives a verifier, and at the end of its chain of proofs the prover aborts.
  obtain ⟨c, pos, aborts⟩ := halving.aborts
  obtain ⟨ν₀, aborts⟩ := aborts (decomposes_extension θ c)
  -- The prover is an algorithm. We pad the matrix at which it aborts,
  obtain ⟨A, algorithm, incompressible⟩ := aborts.algorithm (fun _ _ _ => by checkable)
    polyTime_logOrderFor two_pow_logOrderFor_le (fun n M => ⟨n, pad n M⟩) polyTime_pad
  -- and that matrix is rigid.
  obtain ⟨ε, ε_pos, rigid⟩ := rigid_of_incompressible (F := F) pos
  refine ⟨ε, ε_pos, fun n => pad n (A n), algorithm, ?_⟩
  filter_upwards [rigid, eventually_le_logOrderFor ν₀] with n rigid large
  exact rigid (A n) (incompressible n fun no => no large (Nat.dvd_mul_right ..))

/-- **The lower bound for linear circuits** (Corollary 1.2). -/
theorem circuit_lower_bound : CircuitLowerBound := by
  intro F _ _ _
  obtain ⟨ε, pos, M, algorithm, rigid⟩ := rigid_at_linear_rank F
  refine ⟨ε, pos, M, algorithm, rigid, fun c => ?_⟩
  obtain ⟨δ, δ_pos, large⟩ := valiants_argument F M (fun n => ε * n) 1.03 (by norm_num) rigid c
  exact ⟨δ * ε, mul_pos δ_pos pos, by simpa only [mul_assoc] using large⟩

end RigidMatrices
