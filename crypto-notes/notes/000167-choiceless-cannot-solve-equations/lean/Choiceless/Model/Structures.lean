import Choiceless.Definitions
/-! The inputs: solvability equation by equation, and isomorphisms of finite relational structures. -/
namespace Choiceless

theorem LinearSystem.solvable_def {p : ℕ} (L : LinearSystem p) :
    L.Solvable ↔ ∃ X : L.Unknown → ZMod p, ∀ q, ∑ u, L.coeff q u * X u = L.rhs q := exists_congr fun _ => funext_iff

/-! Two members of a grid family have the same universe, so Lean cannot infer an interpretation from a universe. In the
following forms of Mathlib's lemmas it is taken from the structure. -/

namespace Iso

variable {τ : Vocabulary} {𝔄 𝔅 : FinStructure τ}

/-- A bijection that preserves the relations. -/
def ofEquiv [τ.IsRelational] (g : 𝔄.Elem ≃ 𝔅.Elem) (h : ∀ {j} (R : τ.Relations j) x, 𝔅.rel R (g ∘ x) ↔ 𝔄.rel R x) :
    Iso 𝔄 𝔅 := ⟨g, isEmptyElim, h⟩

variable (g : Iso 𝔄 𝔅)

theorem rel_iff {j : ℕ} (R : τ.Relations j) (x : Fin j → 𝔄.Elem) : 𝔅.rel R (g ∘ x) ↔ 𝔄.rel R x := g.map_rel R x

theorem unary_iff (R : τ.Relations 1) (x : 𝔄.Elem) : 𝔅.rel R ![g x] ↔ 𝔄.rel R ![x] := by
  have h := g.map_rel R ![x]
  rwa [← FinVec.map_eq] at h

theorem binary_iff (R : τ.Relations 2) (x y : 𝔄.Elem) : 𝔅.rel R ![g x, g y] ↔ 𝔄.rel R ![x, y] := by
  have h := g.map_rel R ![x, y]
  rwa [← FinVec.map_eq] at h

include g in
theorem mem_iff {K : Set (FinStructure τ)} (closed : ClosedUnderIso K) : 𝔄 ∈ K ↔ 𝔅 ∈ K :=
  ⟨closed 𝔄 𝔅 g, closed 𝔅 𝔄 g.symm⟩

end Iso
end Choiceless
