import Choiceless.Grid.Routes
/-!
# The topology of the grid

Lemmas 5.1 and 6.3. A union of planes that has a plane in each direction is connected, and every cycle in it can be
filled in without leaving it. This is the step that needs three dimensions.

The paper adds the planes one at a time, by the Mayer–Vietoris argument. Here we contract their union to a point where
three planes meet: `Grid/Routes.lean` gives every vertex a route from that point, so that each edge closes up to a
boundary with the routes to its ends. In a cycle the routes cancel.
-/
namespace Choiceless
open Finset
noncomputable section

variable {p m : ℕ} {K : Set (Plane m)}

/-- **Lemma 6.3, first half.** A union of planes in all three directions is connected. -/
theorem exists_path (p : ℕ) (hK : AllDirections K) {u v : Vertex m} (hu : LiesIn {u} K) (hv : LiesIn {v} K) :
    ∃ π ∈ chainsIn p K, ∂₁ π = point p v - point p u := by
  choose o base using hK
  have reach (w : Vertex m) : LiesIn {w} K → ∃ π ∈ chainsIn p K, ∂₁ π = point p w - point p o := by
    rintro ⟨⟨i, t⟩, plane, inside⟩
    obtain rfl : w i = t := inside w (mem_singleton_self w)
    have axes : Axes i (i + 1) (i + 2) := by constructor <;> omega
    exact ⟨_, route_mem base axes plane, boundary_route axes o w⟩
  obtain ⟨π, inside, toU⟩ := reach u hu
  obtain ⟨π', inside', toV⟩ := reach v hv
  exact ⟨π' - π, sub_mem inside' inside, by rw [map_sub, toU, toV, sub_sub_sub_cancel_right]⟩

/-- **Lemma 6.3, second half.** Every cycle in it is a linear combination of the boundaries of its faces. -/
theorem cycle_is_boundary (hK : AllDirections K) {ζ : C₁ p m} (inside : ζ ∈ chainsIn p K) (cycle : ∂₁ ζ = 0) :
    ζ ∈ Submodule.span (ZMod p) (Face.boundary p '' {f | LiesIn f.vertices K}) := by
  obtain ⟨ρ, closes⟩ := exists_routes p hK
  have cancel : ∑ e, ζ e • (ρ e.head - ρ e.tail) = 0 := by
    simpa [boundary₁_def, Edge.boundary] using congrArg (Fintype.linearCombination (ZMod p) ρ) cycle
  have loops : ζ = ∑ e, ζ e • (Pi.single e 1 - (ρ e.head - ρ e.tail)) := by
    rw [sum_congr rfl fun e _ => smul_sub .., sum_sub_distrib, cancel, sub_zero, ← pi_eq_sum_univ']
  rw [loops]
  refine Submodule.sum_mem _ fun e _ => ?_
  by_cases h : LiesIn e.vertices K
  · exact Submodule.smul_mem _ _ (closes e h)
  · simp [mem_chainsIn.1 inside e h]

/-- **Lemma 5.1**, for the whole grid. A 0-chain is a boundary if and only if its coefficients sum to zero. -/
theorem exists_boundary_iff (c : C₀ p m) : (∃ φ, ∂₁ φ = c) ↔ ∑ v, c v = 0 := by
  refine ⟨fun ⟨φ, h⟩ => h ▸ sum_boundary φ, fun zero => ⟨∑ v, c v • route p 0 v 0 1 2, ?_⟩⟩
  have axes : Axes 0 1 2 := by constructor <;> decide
  simp only [map_sum, map_smul, boundary_route axes, smul_sub, sum_sub_distrib, ← sum_smul, zero]
  rw [zero_smul, sub_zero, ← pi_eq_sum_univ']

end
end Choiceless
