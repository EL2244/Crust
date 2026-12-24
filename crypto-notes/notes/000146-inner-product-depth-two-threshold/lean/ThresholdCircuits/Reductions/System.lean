import ThresholdCircuits.Definitions

/-!
# Loads, and systems of reductions

A load is a collection of wires between points. A reduction `σ ≼ B` says that many copies of the wires `σ` can be
written as a sum of few networks, each with many copies of some load in `B`. The proof uses two such notions, which
differ in their precision. This file lists the rules that both obey. The geometry uses only these rules.
-/

noncomputable section

namespace ThresholdCircuits

/-- A load on `V` lists the two ends of each wire. -/
abbrev Load (V : Type) : Type := Multiset (V × V)

variable {V V' : Type}

/-- Move each end `v` of a wire to `π v`. -/
def push (π : V → V') (y : Load V) : Load V' := y.map fun e => (π e.1, π e.2)

/-- The total length of the wires, when `ρ` measures distance. -/
def len (ρ : V → V → ℝ) (y : Load V) : ℝ := (y.map fun e => ρ e.1 e.2).sum

/-- The points `a` and `b` send `n₁` and `n₂` bits to `o`, the points `c` and `d` send as many to `o'`, and `r` bits run
between `o` and `o'`. -/
def merged (n₁ n₂ r : ℕ) (a b c d o o' : V) : Load V :=
  n₁ • {(a, o), (c, o')} + n₂ • {(b, o), (d, o')} + r • {(o, o')}

/-- The rules of a notion of reduction. -/
structure System where
  /-- The wires `σ` can be replaced by a load in `B`, which an adversary chooses. -/
  Reduces : {V : Type} → Load V → Set (Load V) → Prop
  finite {V : Type} {σ : Load V} {B} : Reduces σ B → ∃ B' ⊆ B, B'.Finite ∧ Reduces σ B'
  /-- Wires can be added. -/
  pad {V : Type} {σ β : Load V} {B} : σ ≤ β → β ∈ B → Reduces σ B
  /-- Other wires can stand by. -/
  add {V : Type} {σ : Load V} {B} (τ : Load V) : Reduces σ B → Reduces (σ + τ) ((· + τ) '' B)
  trans {V : Type} {σ : Load V} {B B'} : Reduces σ B → (∀ β ∈ B, Reduces β B') → Reduces σ B'
  /-- The points can be moved. Those at which no wire of `σ` ends can be moved after the outcome is known. -/
  push {V V' : Type} {σ : Load V} {B} {B' : Set (Load V')} (π : V → V') : Reduces σ B →
    (∀ β ∈ B, ∃ π' : V → V', (∀ e ∈ σ, π' e.1 = π e.1 ∧ π' e.2 = π e.2) ∧ push π' β ∈ B') → Reduces (push π σ) B'
  loop {V : Type} (u : V) : Reduces {(u, u)} {0}
  subdivide {V : Type} (u v w : V) : Reduces {(u, v)} {{(w, u), (w, v)}}
  /-- The crossing identity. The adversary chooses the two ranks of a summand, and then we choose how to draw it. -/
  crossing {V : Type} (n₁ n₂ : ℕ) (a b c d o o' w w' : V) {B : Set (Load V)} :
    (∀ r r' : ℕ, √(r ^ 2 + r' ^ 2) ≤ √(2 * (n₁ ^ 2 + n₂ ^ 2)) + 4 →
      merged (n₁ + 1) (n₂ + 1) r a b c d o o' ∈ B ∨ merged (n₁ + 1) (n₂ + 1) r' a d c b w w' ∈ B) →
    Reduces (n₁ • {(a, c)} + n₂ • {(b, d)}) B

/-- Some reduction makes a load in the plane shorter, whatever the outcome. -/
def System.ShortensPlane (S : System) : Prop := ∃ σ : Load Plane, S.Reduces σ {β | len dist β < len dist σ}

end ThresholdCircuits
