import Choiceless.Grid.Chains
/-! Unions of planes (Section 6.2). -/
namespace Choiceless
open Finset
noncomputable section

variable {p m : ℕ}

/-- The plane `(i, t)` consists of the points whose `i`th coordinate is `t`. -/
abbrev Plane (m : ℕ) := Fin 3 × Fin (m + 1)

/-- The cell `σ` lies in the union of the planes `K`. -/
def LiesIn (σ : Finset (Vertex m)) (K : Set (Plane m)) : Prop := ∃ P ∈ K, ∀ v ∈ σ, v P.1 = P.2

/-- The 1-chains in the union of the planes `K`. -/
def chainsIn (p : ℕ) (K : Set (Plane m)) : Submodule (ZMod p) (C₁ p m) := .pi {e | ¬LiesIn e.vertices K} fun _ => ⊥

/-- There is a plane in each direction. -/
def AllDirections (K : Set (Plane m)) : Prop := ∀ i, ∃ t, (i, t) ∈ K

variable {K K' : Set (Plane m)} {σ : Finset (Vertex m)}

theorem LiesIn.mono (h : LiesIn σ K) (sub : K ⊆ K') : LiesIn σ K' := h.imp fun _ h => ⟨sub h.1, h.2⟩

theorem mem_chainsIn {φ : C₁ p m} : φ ∈ chainsIn p K ↔ ∀ e : Edge m, ¬LiesIn e.vertices K → φ e = 0 := Iff.rfl

theorem chainsIn_mono (sub : K ⊆ K') : chainsIn p K ≤ chainsIn p K' := fun _ h e out => h e fun h => out (h.mono sub)

end
end Choiceless
