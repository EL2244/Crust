import Choiceless.Systems.Action
/-! The coefficients and the right-hand side of the equation `⟨v, r, z⟩`. -/
namespace Choiceless
open Finset
noncomputable section

variable {p m : ℕ} [NeZero p] (c : C₀ p m) (v : Vertex m) (r : C₂ p m) (z : C₁ p m)

/-- At each edge, the equation uses the one unknown whose labels and value agree with its own. -/
theorem coeff_restrict (u : Unknown p m) :
    (system c).coeff ⟨v, restrict _ r z⟩ u = if u.2 = restrict _ r z then u.1.boundary p v else 0 := by
  classical
  simp only [Matrix.of_apply]
  by_cases h : v ∈ u.1.vertices
  · refine if_congr ⟨?_, fun same => ⟨r, z, rfl, same⟩⟩ rfl rfl
    rintro ⟨r', z', atVertex, atEdge⟩
    -- A cell that contains the edge contains the vertex.
    have sub := singleton_subset_iff.2 h
    obtain ⟨labels, values⟩ := restrict_eq_iff.1 atVertex.symm
    exact atEdge.trans (restrict_eq_iff.2 ⟨fun f hf => labels f (sub.trans hf), fun e he => values e (sub.trans he)⟩)
  · simp only [Edge.boundary_eq_zero h, ite_self]

theorem coeff_ne_zero_iff [Fact (1 < p)] (u : Unknown p m) :
    (system c).coeff ⟨v, restrict _ r z⟩ u ≠ 0 ↔ v ∈ u.1.vertices ∧ u.2 = restrict _ r z := by
  rw [coeff_restrict, ← Edge.boundary_ne_zero_iff (p := p)]
  split_ifs with h <;> simp [h]

/-- The left-hand side of Equation 5.1. -/
theorem lhs_restrict (X : Unknown p m → ZMod p) :
    ∑ u, (system c).coeff ⟨v, restrict _ r z⟩ u * X u = ∂₁ (fun e => X ⟨e, restrict _ r z⟩) v := by
  rw [sum_congr rfl fun u _ => by rw [coeff_restrict], boundary₁_apply]
  refine (Fintype.sum_sigma _).trans (sum_congr rfl fun e _ => ?_)
  rw [Fintype.sum_eq_single (restrict _ r z) fun x h => by rw [ite_eq_right h, zero_mul], ite_eq_left rfl, mul_comm]

/-- The right-hand side of Equation 5.1. -/
theorem rhs_restrict : (system c).rhs ⟨v, restrict _ r z⟩ = ∂₁ z v - c v := by
  rw [boundary₁_apply]
  refine congrArg (· - c v)
    (Fintype.sum_of_injective Subtype.val Subtype.val_injective _ _ (fun e h => ?_) fun _ => rfl)
  rw [Edge.boundary_eq_zero fun mem => h ⟨⟨e, singleton_subset_iff.2 mem⟩, rfl⟩, mul_zero]

end
end Choiceless
