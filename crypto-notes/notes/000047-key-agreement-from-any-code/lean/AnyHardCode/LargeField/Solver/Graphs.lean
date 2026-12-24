import AnyHardCode.Definitions

/-! # From colored pairs to a graph with colored vertices

Each ordered pair of points becomes a path from the first point to the second, through two new vertices. The second of
these carries the color of the pair. -/

noncomputable section
namespace AnyHardCode.LargeField

/-- The points, and two vertices for each pair. -/
abbrev Vertex (Ω : Type) : Type := Ω ⊕ (Ω × Ω) × Bool

variable {Ω : Type} {v : ℕ} {color color' : Ω × Ω → ℕ}

/-- The edges of the paths. -/
def Adjacent : Vertex Ω → Vertex Ω → Prop
  | .inl _, .inl _ => False
  | .inl α, .inr w | .inr w, .inl α => α = cond w.2 w.1.2 w.1.1
  | .inr w, .inr w' => w.1 = w'.1 ∧ w.2 ≠ w'.2

/-- The points have the color 0, and the first new vertex of each path has the color 1. -/
def vertexColor (color : Ω × Ω → ℕ) : Vertex Ω → ℕ
  | .inl _ => 0
  | .inr w => cond w.2 (color w.1 + 2) 1

/-- The graph of a coloring, with its vertices numbered by `name`. -/
def pairGraph (name : Fin v ≃ Vertex Ω) (color : Ω × Ω → ℕ) : ColoredGraph v where
  graph :=
    { Adj i j := Adjacent (name i) (name j)
      symm.symm i j := by
        rcases name i with _ | _ <;> rcases name j with _ | _
        exacts [id, id, id, fun h => ⟨h.1.symm, h.2.symm⟩]
      loopless.irrefl i := by
        rcases name i with _ | _
        exacts [id, fun h => h.2 rfl] }
  color i := ⟨vertexColor color (name i) % v, Nat.mod_lt _ i.pos⟩

/-- What a permutation of the vertices does to the points. -/
def onPoints (name : Fin v ≃ Vertex Ω) (π : Equiv.Perm (Fin v)) (α : Ω) : Ω :=
  Sum.elim (fun β => β) (fun _ => α) (name (π (name.symm (.inl α))))

/-- A permutation of the points that preserves the colors gives an isomorphism of the graphs. -/
theorem exists_isIso (name : Fin v ≃ Vertex Ω) (g : Equiv.Perm Ω) (h : ∀ γ, color' (g γ.1, g γ.2) = color γ) :
    ∃ π, (pairGraph name color).IsIso (pairGraph name color') π := by
  refine ⟨name.symm.permCongr (g.sumCongr ((g.prodCongr g).prodCongr (.refl Bool))), ?_, ?_⟩
  · ext i j
    simp only [pairGraph, SimpleGraph.comap_adj, Equiv.permCongr_apply, Equiv.apply_symm_apply, Equiv.symm_symm]
    rcases name i with _ | ⟨⟨_, _⟩, _ | _⟩ <;> rcases name j with _ | ⟨⟨_, _⟩, _ | _⟩ <;> simp [Adjacent]
  · ext i
    simp only [pairGraph, Function.comp_apply, Equiv.permCongr_apply, Equiv.apply_symm_apply, Equiv.symm_symm]
    rcases name i with _ | ⟨⟨α, β⟩, _⟩
    · rfl
    · simp [vertexColor, h (α, β)]

/-- Conversely, an isomorphism of the graphs preserves the colors of the pairs. -/
theorem color_onPoints {name : Fin v ≃ Vertex Ω} {π : Equiv.Perm (Fin v)}
    (few : ∀ γ, color γ + 2 < v) (few' : ∀ γ, color' γ + 2 < v)
    (iso : (pairGraph name color).IsIso (pairGraph name color') π) (γ : Ω × Ω) :
    color' (onPoints name π γ.1, onPoints name π γ.2) = color γ := by
  obtain ⟨τ, hτ⟩ : ∃ τ : Vertex Ω → Vertex Ω, ∀ u, name (π (name.symm u)) = τ u := ⟨_, fun _ => rfl⟩
  have edges (u w) : Adjacent (τ u) (τ w) ↔ Adjacent u w := by
    simpa [pairGraph, hτ] using congr($(iso.1).Adj (name.symm u) (name.symm w))
  have small {color} (few : ∀ γ, color γ + 2 < v) (u : Vertex Ω) : vertexColor color u % v = vertexColor color u := by
    have := few γ
    refine Nat.mod_eq_of_lt ?_
    rcases u with _ | ⟨δ, _ | _⟩
    exacts [show 0 < v by omega, show 1 < v by omega, few δ]
  have colors (u) : vertexColor color' (τ u) = vertexColor color u := by
    simpa [pairGraph, hτ, small few, small few'] using congrFun iso.2 (name.symm u)
  have point (α) : τ (.inl α) = .inl (onPoints name π α) := by
    have := colors (.inl α)
    rw [onPoints, hτ]
    generalize τ (.inl α) = u at this
    rcases u with _ | ⟨_, _ | _⟩ <;> simp [vertexColor] at this ⊢
  have pair (b) : ∃ δ, τ (.inr (γ, b)) = .inr (δ, b) := by
    have := colors (.inr (γ, b))
    generalize τ (.inr (γ, b)) = u at this
    rcases u with _ | ⟨δ, _ | _⟩ <;> cases b <;> simp only [vertexColor, Bool.cond_true, Bool.cond_false] at this <;>
      first | exact ⟨_, rfl⟩ | omega
  obtain ⟨δ, first⟩ := pair false
  obtain ⟨δ', second⟩ := pair true
  have same := colors (.inr (γ, true))
  have left := (edges (.inl γ.1) (.inr (γ, false))).2 rfl
  have middle := (edges (.inr (γ, false)) (.inr (γ, true))).2 ⟨rfl, Bool.false_ne_true⟩
  have right := (edges (.inl γ.2) (.inr (γ, true))).2 rfl
  simp only [point, first, second, Adjacent, vertexColor, Bool.cond_true, Bool.cond_false] at same left middle right
  rw [left, right, middle.1]
  exact Nat.add_right_cancel same

end AnyHardCode.LargeField
