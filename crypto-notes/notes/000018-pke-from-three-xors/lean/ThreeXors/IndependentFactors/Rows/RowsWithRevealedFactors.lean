import ThreeXors.IndependentFactors.Rows.RowsAndTheirWindows
import ThreeXors.IndependentFactors.ShallowCircuit.AffineFormsInWires

/-! # Pseudorandom and strongly pseudorandom rows

The two auxiliary notions of Section 20.2. Rows are pseudorandom (`Rows.Plain`) if they look uniform, and strongly
pseudorandom (`Rows.Shown`) if they do so even when their own factors at the columns are revealed. The reduction proves
the strong form, for the scheme `wireRows` of one gate system. -/

open scoped Classical

noncomputable section

set_option synthInstance.maxSize 1024

namespace Pke.IndependentFactors

open Pke.Keys

variable {X Name Col Mask : Type} [Fintype X] [DecidableEq X] [Fintype Name] [Fintype Col] [Fintype Mask]

namespace Rows
variable (G : Rows X Name Col Mask)

/-- The scheme is pseudorandom on `I`: this is `Rows.Holds` for one set of rows and no additional sets. -/
def Plain (I : Type) [Fintype I] (s : ℕ) (ε : ℝ) : Prop :=
  ∃ (Ω : Type) (_ : Finite Ω) (_ : Nonempty Ω) (A : Ω → Name → Table X), (∀ ω y, A ω y ∈ Bl (G.common (.inl y))) ∧
    (law fun (p : (Ω × ∀ w, Bl (G.common (.inr w))) × (I → ∀ m, Bl (G.mask m)) × (I → ∀ y, Bl (G.own y))) i =>
      ∑ m, (p.2.1 i m : Table X) + ∑ y, (p.2.2 i y : Table X) * y.elim (A p.1.1) fun w => (p.1.2 w : Table X))
      ≈[s, ε] law fun (t : I → Bl G.base) i => (t i : Table X)

/-- The scheme is strongly pseudorandom on `I`: the rows look uniform even next to their own factors at the columns.
These factors are drawn uniformly from the tables blind to the base. -/
def Shown (I : Type) [Fintype I] (s : ℕ) (ε : ℝ) : Prop :=
  ∃ (Ω : Type) (_ : Finite Ω) (_ : Nonempty Ω) (A : Ω → Name → Table X), (∀ ω y, A ω y ∈ Bl (G.common (.inl y))) ∧
    (law fun p : (Col → I → Bl G.base) × (Ω × ∀ w, Bl (G.common (.inr w))) × (I → ∀ m, Bl (G.mask m)) ×
        (I → ∀ y, Bl (G.own (.inl y))) =>
      (fun w i => (p.1 w i : Table X), fun i => ∑ m, (p.2.2.1 i m : Table X) +
        ∑ y, (p.2.2.2 i y : Table X) * A p.2.1.1 y + ∑ w, (p.2.1.2 w : Table X) * (p.1 w i : Table X)))
      ≈[s, ε] law fun p : (Col → I → Bl G.base) × (I → Bl G.base) =>
        (fun w i => (p.1 w i : Table X), fun i => (p.2 i : Table X))

/-- The scheme that gluing along `Sg` produces. Every table may now depend on `Sg`, except for the own factors at the
columns. -/
def erase (Sg : Finset X) : Rows X Name Col Mask where
  base := G.base \ Sg
  common y := G.common y \ Sg
  own y := y.elim (fun y => G.own (.inl y) \ Sg) fun _ => G.base
  mask m := G.mask m \ Sg

end Rows

variable {V : Type}

/-- The window of an item is that of the left factor of its product. -/
def itemWin (T : PadTree X) (D : Finset X) (S : V × V → T.Node → Finset X) (i : Item T V) : Finset X :=
  T.win D (S i.1) i.2 0

/-- The window of every item, and so of every wire, contains the base. -/
theorem subset_itemWin {T : PadTree X} {D : Finset X} {S : V × V → T.Node → Finset X} (o : Option (Item T V)) :
    D ⊆ o.elim Finset.univ (itemWin T D S) := by
  cases o
  exacts [D.subset_univ, Finset.subset_union_left]

/-- The scheme `rows` with Σ empty, indexed by the wires of the gate system `w`. Each wire `u` has a column, and a pad
with the cuts `S u`. -/
def wireRows (T : PadTree X) (w : Wiring (Item T V)) (D : Finset X) (S : w.Wire V → T.Node → Finset X) :
    Rows X (w.Wire V × T.Node) (w.Wire V) (RowMask T V) where
  base := D
  common
    | .inl y => (w.wireItem y.1).elim Finset.univ (itemWin T D fun p => S (.inl p)) ∩ T.win D (S y.1) y.2 0
    | .inr u => (w.wireItem u).elim Finset.univ (itemWin T D fun p => S (.inl p))
  own
    | .inl y => T.win D (S y.1) y.2 1
    | .inr _ => D
  mask m := (D ∪ T.leaf m.1) ∩ m.2.elim Finset.univ (itemWin T D fun p => S (.inl p))

end Pke.IndependentFactors
