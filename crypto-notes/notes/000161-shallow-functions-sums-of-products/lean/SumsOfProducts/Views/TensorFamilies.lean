import SumsOfProducts.Knowledge

/-!
# Tensor families (Definition 11.1)

A parity of the input bits `X` is given by its vector of coefficients, so a view is a subspace of `X → 𝔽₂`. The simplest
family lays the input out in a grid, and gives a player the bits at prescribed positions on `l` of the axes. In general
a prescribed position is replaced by a small space of functions on the axis, a few axes may be disregarded, and several
layouts are added together.
-/

noncomputable section

namespace SumsOfProducts

open Module

/-- A space of parities of the bits `X`. -/
abbrev View (X : Type) := Submodule 𝔽₂ (X → 𝔽₂)

/-- A tensor family on `X` of side length `W` and order `l`. -/
structure TensorFamily (X : Type) (W l : ℕ) : Type 1 where
  /-- A chart is one way to lay out the input. -/
  Chart : Type
  /-- A player is named by a word of `l` symbols, one for each axis. -/
  Symbol : Type
  [finiteCharts : Fintype Chart]
  [finiteSymbols : Fintype Symbol]
  /-- The number of axes that a spanning vector may disregard. -/
  tolerance : ℕ
  /-- The position of an input bit on an axis. -/
  position : Chart → Fin l → X → Fin W
  /-- The functions of the rest of the grid. -/
  rest : Chart → View X
  /-- The functions on an axis that a symbol allows. -/
  allowed : Chart → Fin l → Symbol → View (Fin W)

attribute [instance] TensorFamily.finiteCharts TensorFamily.finiteSymbols

namespace TensorFamily

variable {X : Type} {W l : ℕ} (F : TensorFamily X W l)

/-- The names of the players. -/
abbrev Word := Fin l → F.Symbol

/-- The `a`-tensors with the chart `φ` and the exceptional set `Z`. -/
def tensors (a : F.Word) (φ : F.Chart) (Z : Finset (Fin l)) : Set (X → 𝔽₂) :=
  {g | ∃ r ∈ F.rest φ, ∃ f : Fin l → Fin W → 𝔽₂,
    (∀ i ∉ Z, f i ∈ F.allowed φ i (a i)) ∧ r * ∏ i, f i ∘ F.position φ i = g}

/-- The view of the player `a`. -/
def view (a : F.Word) : View X :=
  Submodule.span 𝔽₂ {g | ∃ φ Z, Z.card ≤ F.tolerance ∧ g ∈ F.tensors a φ Z}

/-- The family is `(Q, N, E)`-bounded and has tolerance at most `z`. -/
structure Bounded [Fintype X] (Q N E z : ℕ) : Prop where
  charts : Fintype.card F.Chart ≤ Q
  symbols : Fintype.card F.Symbol ≤ N
  allowed : ∀ φ i a, finrank 𝔽₂ (F.allowed φ i a) ≤ E
  rest : ∀ φ, W ^ l * finrank 𝔽₂ (F.rest φ) ≤ 2 * Fintype.card X
  tolerance : F.tolerance ≤ z

variable {F} [Fintype X] {Q N E z Q' N' E' z' : ℕ}

theorem Bounded.mono (h : F.Bounded Q N E z) (hQ : Q ≤ Q') (hN : N ≤ N') (hE : E ≤ E') (hz : z ≤ z') :
    F.Bounded Q' N' E' z' :=
  ⟨h.charts.trans hQ, h.symbols.trans hN, fun φ i a => (h.allowed φ i a).trans hE, h.rest, h.tolerance.trans hz⟩

theorem Bounded.card_word (h : F.Bounded Q N E z) : Fintype.card F.Word ≤ N ^ l := by
  rw [Fintype.card_fun, Fintype.card_fin]
  exact Nat.pow_le_pow_left h.symbols l

end TensorFamily

end SumsOfProducts
