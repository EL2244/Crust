import HyperbolicNonsofic.Complex.Group
import Shared.Algebra.Codes.ReedSolomon

/-!
# The codes at an edge and at a vertex

The definitions of Section 5. A function on the triangles at a vertex is treated as a function on all of `G` that
vanishes elsewhere.
-/

noncomputable section

namespace HyperbolicNonsofic

open Finset

/-- The Reed–Solomon code: the functions on `K` that are polynomials of degree less than `q / 2`. -/
def RS : LinearCode K K := LinearCode.reedSolomon id (2 ^ 15)

theorem mem_RS {f : K → K} {p : Polynomial K} (c : K) (degree : p.natDegree < 2 ^ 15) (h : ∀ t, f t = c * p.eval t) :
    f ∈ RS := by
  have : f = c • fun t => p.eval (id t) := by ext t; simp [h]
  exact this ▸ RS.smul_mem c (LinearCode.eval_mem_reedSolomon degree)

/-- The triangles at a vertex. -/
def Vertex.triangles (v : Vertex) : Finset G := {g | vertex g v.type = v}

@[simp] theorem Vertex.mem_triangles {v : Vertex} {g : G} : g ∈ v.triangles ↔ vertex g v.type = v := by
  simp [Vertex.triangles]

/-- The paper's `L_v`: the functions on the triangles at `v` that have degree less than `q / 2` on each edge at `v`. -/
def localCode (v : Vertex) : Submodule K (G → K) where
  carrier := {f | (∀ g, vertex g v.type ≠ v → f g = 0) ∧ ∀ g j, j = v.type ∨ j = v.type + 1 → f ∘ page g j ∈ RS}
  zero_mem' := ⟨fun _ _ => rfl, fun _ _ _ => RS.zero_mem⟩
  add_mem' h h' := ⟨fun g hg => by simp [h.1 g hg, h'.1 g hg], fun g j hj => RS.add_mem (h.2 g j hj) (h'.2 g j hj)⟩
  smul_mem' c _ h := ⟨fun g hg => by simp [h.1 g hg], fun g j hj => RS.smul_mem c (h.2 g j hj)⟩

/-- The paper's `ρ_ik`, a lower bound on the code angle as a fraction of a full turn. -/
def ρ (i : Fin 3) : ℚ := if i = 0 then (1 - 5 / 256) / 4 else (1 - 2 / 256) / 4

end HyperbolicNonsofic
