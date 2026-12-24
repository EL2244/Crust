import Choiceless.Gauss.Tables
/-! The two polynomial-time properties of Theorem 1.3. Each reads a linear system off a colored structure, in a way
that makes sense for every structure, and asks whether it is solvable. -/
namespace Choiceless
open Finset Matrix
open scoped Classical
noncomputable section

/-- Equations that are not wanted can be replaced by `0 = 0`. -/
theorem exists_solution_iff {ι κ F : Type} [Fintype κ] [CommRing F] (wanted : ι → Prop) (A : ι → κ → F) (b : ι → F) :
    (∃ X : κ → F, ∀ q, wanted q → ∑ u, A q u * X u = b q) ↔
      ∃ X, of (fun q u => if wanted q then A q u else 0) *ᵥ X = fun q => if wanted q then b q else 0 := by
  refine exists_congr fun X => (forall_congr' fun q => ?_).trans funext_iff.symm
  by_cases h : wanted q <;> simp [mulVec, dotProduct, h]

/-! ## The system that a colored graph describes -/

namespace FinStructure
variable (𝔄 : FinStructure coloredGraph)

/-- A vertex is an equation if it has a neighbor of an earlier color. Its neighbors are its unknowns. -/
def IsEquation (x : 𝔄.Elem) : Prop := ∃ y, 𝔄.Adj x y ∧ ¬𝔄.Le x y

/-- An equation has right-hand side 1 if the colors of its unknowns all occur in an equation of an earlier color. -/
def IsOdd (x : 𝔄.Elem) : Prop :=
  ∃ x', 𝔄.IsEquation x' ∧ ¬𝔄.Le x x' ∧ ∀ y, 𝔄.Adj x y → ∃ y', 𝔄.Adj x' y' ∧ 𝔄.Le y y' ∧ 𝔄.Le y' y

end FinStructure

/-- The colored graphs that describe a solvable system modulo 2. -/
def solvableGraphs : Set (FinStructure coloredGraph) :=
  {𝔄 | ∃ X : 𝔄.Elem → ZMod 2, ∀ x, 𝔄.IsEquation x →
    ∑ y, (if 𝔄.Adj x y then 1 else 0) * X y = if 𝔄.IsOdd x then 1 else 0}

theorem polyTimeProperty_solvableGraphs : PolyTimeProperty solvableGraphs := by
  constructor
  · rintro 𝔄 𝔅 g ⟨X, solves⟩
    have le (x y) : 𝔅.Le (g x) (g y) ↔ 𝔄.Le x y := g.binary_iff _ x y
    have adj (x y) : 𝔅.Adj (g x) (g y) ↔ 𝔄.Adj x y := g.binary_iff _ x y
    have equation (x) : 𝔅.IsEquation (g x) ↔ 𝔄.IsEquation x := by
      simp only [FinStructure.IsEquation, g.surjective.exists, le, adj]
    have odd (x) : 𝔅.IsOdd (g x) ↔ 𝔄.IsOdd x := by
      simp only [FinStructure.IsOdd, g.surjective.exists, g.surjective.forall, le, adj, equation]
    exact ⟨fun y => X (g.symm y), by
      simpa only [g.surjective.forall, ← g.bijective.sum_comp, equation, odd, adj, g.symm_apply_apply] using solves⟩
  · simp only [solvableGraphs, Set.mem_ofPred_eq, exists_solution_iff]
    unfold FinStructure.IsOdd FinStructure.IsEquation
    dsimp only [FinStructure.Le, FinStructure.Adj]
    polytime <;> exact .const (β := coloredGraph.Relations 2) _

/-! ## Equations as relations among the unknowns -/

/-- Besides `≤`, there is a symbol of arity 6 for each equation `γ₁ X₁ + … + γ₆ X₆ = b`, and one of arity `p ^ 5`. -/
inductive FormRel (p : ℕ) : ℕ → Type
  | le : FormRel p 2
  | equation (q : (Fin 6 → ZMod p) × ZMod p) : FormRel p 6
  | listing : FormRel p (p ^ 5)

def forms (p : ℕ) : Vocabulary := ⟨fun _ => Empty, FormRel p⟩
deriving FirstOrder.Language.IsRelational

variable {p : ℕ}

instance : (forms p).IsOrdered := ⟨.le⟩

instance [NeZero p] : Finite (forms p).Symbols := by
  refine .of_surjective (Sum.elim ![.inr ⟨_, .le⟩, .inr ⟨_, .listing⟩] fun q => .inr ⟨_, .equation q⟩) ?_
  rintro (⟨_, ⟨⟩⟩ | ⟨_, _ | q | _⟩)
  exacts [⟨.inl 0, rfl⟩, ⟨.inr q, rfl⟩, ⟨.inl 1, rfl⟩]

/-- The structure has the equation `∑ γᵢ X(xᵢ) = b`. -/
def FinStructure.HasEquation (𝔄 : FinStructure (forms p)) (γ : Fin 6 → ZMod p) (b : ZMod p) (x : Fin 6 → 𝔄.Elem) :
    Prop := 𝔄.rel (.equation (γ, b)) x

/-- The structures whose equations have a common solution. -/
def solvableForms (p : ℕ) : Set (FinStructure (forms p)) :=
  {𝔄 | ∃ X : 𝔄.Elem → ZMod p, ∀ γ b x, 𝔄.HasEquation γ b x → ∑ i, γ i * X (x i) = b}

theorem mem_solvableForms_iff (𝔄 : FinStructure (forms p)) : 𝔄 ∈ solvableForms p ↔
    ∃ X : 𝔄.Elem → ZMod p, ∀ q : (Fin 6 → ZMod p) × ZMod p × (Fin 6 → 𝔄.Elem), 𝔄.HasEquation q.1 q.2.1 q.2.2 →
      ∑ u, (∑ i, if q.2.2 i = u then q.1 i else 0) * X u = q.2.1 := by
  have collect (X : 𝔄.Elem → ZMod p) (γ : Fin 6 → ZMod p) (x : Fin 6 → 𝔄.Elem) :
      ∑ u, (∑ i, if x i = u then γ i else 0) * X u = ∑ i, γ i * X (x i) := by
    simp only [sum_mul]
    rw [sum_comm]
    simp
  simp only [collect, Prod.forall]
  rfl

theorem polyTimeProperty_solvableForms [Fact p.Prime] : PolyTimeProperty (solvableForms p) := by
  constructor
  · rintro 𝔄 𝔅 g ⟨X, solves⟩
    exact ⟨X ∘ g.symm, fun γ b x has => solves γ b (g.symm ∘ x) ((g.symm.map_rel _ x).2 has)⟩
  · simp only [mem_solvableForms_iff, exists_solution_iff]
    dsimp only [FinStructure.HasEquation]
    polytime [Complexity.Listed.piConst, polyTime_symbol (τ := forms p) .equation]

end
end Choiceless
