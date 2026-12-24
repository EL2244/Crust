import MerklePuzzles.Method.Tables

/-!
# Triples, and the pieces of a table

A table for sums has three arrays, indexed by a group `G`. A triple takes one place in each, and the three places add up
to zero. If `G` is a product `G₀ × G₁`, then each triple of `G₀` cuts out a small table over `G₁`, which is a *piece*.
Figure 1 shows the two ways to go through all the triples: piece by piece, and across the pieces.
-/

namespace MerklePuzzles

variable {G G₀ G₁ V : Type} [AddCommGroup G] [AddCommGroup G₀] [AddCommGroup G₁] [AddCommGroup V]

theorem triples_sum (W : Table (Fin 3) G V) (j : G × G) :
    (triples G).sum W j = W (0, j.1) + W (1, j.2) + W (2, -(j.1 + j.2)) := Fin.sum_univ_three _

namespace Sums

/-- The piece that consists of the three segments named by the triple `g`. -/
def piece (W : Table (Fin 3) (G₀ × G₁) V) (g : G₀ × G₀) : Table (Fin 3) G₁ V :=
  fun e => W (e.1, (triples G₀).place e.1 g, e.2)

/-- The entries that the triple `j` meets in all the pieces. They form a table over `G₀`. -/
def across (W : Table (Fin 3) (G₀ × G₁) V) (j : G₁ × G₁) : Table (Fin 3) G₀ V :=
  fun e => W (e.1, e.2, (triples G₁).place e.1 j)

/-- Both ways give the same sums. -/
theorem sum_piece (W : Table (Fin 3) (G₀ × G₁) V) (g : G₀ × G₀) (j : G₁ × G₁) :
    (triples G₁).sum (piece W g) j = (triples G₀).sum (across W j) g := rfl

/-- Every triple of the table is a triple of a piece. -/
theorem exists_zero_iff_piece (W : Table (Fin 3) (G₀ × G₁) V) :
    (∃ j g, (triples G₁).sum (piece W g) j = 0) ↔ ∃ j, (triples (G₀ × G₁)).sum W j = 0 := by
  simp only [triples_sum]
  exact ⟨fun ⟨j, g, h⟩ => ⟨((g.1, j.1), g.2, j.2), h⟩, fun ⟨j, h⟩ => ⟨(j.1.2, j.2.2), (j.1.1, j.2.1), h⟩⟩

end Sums
end MerklePuzzles
