import MerklePuzzles.Definitions.Construction.Numbering

/-!
# The function that replaces the random oracle (Sections 10.1 and 10.2)

Triples and cliques are both the hyperedges of a partite hypergraph. A table has an entry at each position, and the sum
of a hyperedge is the sum of the entries on it. So a small table defines a function on many hyperedges.
-/

noncomputable section
namespace MerklePuzzles
open Matrix

/-! ## Hypergraphs and tables -/

/-- A partite hypergraph. A position is a class in `C` together with a place in `P`, and each hyperedge has one place in
every class. The hyperedges form a group `J`, whose translations move any hyperedge to any other. (Mathlib's
`Hypergraph`, which we do not use, has neither classes nor translations.) -/
structure Hypergraph (J C P : Type) [AddCommGroup J] [AddCommGroup P] where
  place : C → J → P
  place_add : ∀ t j j', place t (j + j') = place t j + place t j'
  eq_of_place : ∀ j j', (∀ t, place t j = place t j') → j = j'

/-- Three arrays, indexed by a group `G`. A *triple* has one place in each, and the three places add up to zero. It is
given by its first two places. -/
def triples (G : Type) [AddCommGroup G] : Hypergraph (G × G) (Fin 3) G where
  place t j := if t = 0 then j.1 else if t = 1 then j.2 else -(j.1 + j.2)
  place_add t j j' := by split_ifs; exacts [rfl, rfl, by dsimp; abel]
  eq_of_place _ _ same := Prod.ext (same 0) (same 1)

/-- The pairs among `k` parts. -/
abbrev Pair (k : ℕ) : Type := {p : Fin k × Fin k // p.1 < p.2}

instance {k : ℕ} : Numbered (Pair k) := ⟨_, Fintype.equivFin _⟩

/-- The complete graph with `k` parts of `b` vertices. The positions are its edges, and the hyperedges are its
`k`-cliques. -/
def Hypergraph.clique (k b : ℕ) [h : Fact (2 ≤ k)] : Hypergraph (Fin k → ZMod b) (Pair k) (ZMod b × ZMod b) where
  place t j := (j t.val.1, j t.val.2)
  place_add _ _ _ := rfl
  eq_of_place j j' same := funext fun p => by
    rcases Nat.eq_zero_or_pos p with zero | pos
    · exact congrArg Prod.fst (same ⟨(p, ⟨1, h.out⟩), show p.val < 1 by omega⟩)
    · exact congrArg Prod.snd (same ⟨(⟨0, p.pos⟩, p), pos⟩)

instance : Fact (2 ≤ 3) := ⟨by norm_num⟩

/-- A table with entries in `V`. -/
abbrev Table (C P V : Type) : Type := C × P → V

/-- The sum `W(j)` of the entries on a hyperedge. -/
def Hypergraph.sum {J C P V : Type} [AddCommGroup J] [AddCommGroup P] (H : Hypergraph J C P) [Fintype C]
    [AddCommMonoid V] (W : Table C P V) (j : J) : V := ∑ t, W (t, H.place t j)

/-! ## The function (Definition 10.1)

An index consists of a table `U` and `D` masks `R i`, with entries in `F ^ (D + κ)`. The value at a hyperedge `j` is
`U(j)` modulo the span of the `R i (j)`, which is a vector of `κ` coordinates. (The paper calls these two numbers
`D - 1` and `κ + 1`.) -/

variable {F : Type} [Field F] {D κ : ℕ}

open Classical in
/-- The vector `U` modulo the rows of `R`. We subtract the combination of the rows that clears the first `D`
coordinates, and keep the others. The result is undefined where this elimination fails. -/
def modulo (U : Fin (D + κ) → F) (R : Matrix (Fin D) (Fin (D + κ)) F) : Option (Fin κ → F) :=
  let (U', U'') := (U ∘ Fin.castAdd κ, U ∘ Fin.natAdd D)
  let (R', R'') := (R.submatrix id (Fin.castAdd κ), R.submatrix id (Fin.natAdd D))
  if IsUnit R' then some (U'' - U' ᵥ* R'⁻¹ ᵥ* R'') else none

/-- What an index holds at one position: the entry of `U` and the entries of the masks. -/
abbrev Entry (F : Type) (D κ : ℕ) : Type := (Fin (D + κ) → F) × (Fin D → Fin (D + κ) → F)

variable (F D κ) in
/-- **The function of the protocol.** -/
def Hypergraph.Φ {J C P : Type} [AddCommGroup J] [AddCommGroup P] [Fintype C] (H : Hypergraph J C P)
    (s : Table C P (Entry F D κ)) (j : J) : Option (Fin κ → F) :=
  let (U, R) := H.sum s j
  modulo U (.of R)

end MerklePuzzles
