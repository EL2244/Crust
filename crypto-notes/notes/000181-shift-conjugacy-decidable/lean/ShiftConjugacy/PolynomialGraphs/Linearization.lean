import ShiftConjugacy.Equivalences
import ShiftConjugacy.PolynomialGraphs.Presentations
/-!
Three notions that the construction of conjugacies shares with the computation of residues in `Winding`: words that
change only long edges, the word that carries a loop from one vertex to another, and a graph cut into unit steps.
-/
namespace ShiftConjugacy
open PowerSeries Matrix
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- The value of a polynomial word that is congruent to I modulo t^q. -/
structure CongruentWord (q : ℕ) (P : SeriesMatrix ι) : Prop where
  word : Word polys P
  dvd : ∀ i j, X ^ q ∣ (P - 1) i j

/-- The word w_ij(a, b), which carries the loops ab from place `i` to place `j`. Here `v` stands for 1 / (1 - ab). -/
noncomputable def transfer {R : Type} [CommRing R] (i j : ι) (a b v : R) : Matrix ι ι R :=
  𝐞 i j (a * v) * 𝐞 j i b * 𝐞 i j (-a) * 𝐞 j i (-(b * v))

/-- `L` is the graph of `N` with its edges cut into unit steps. The vertices of `L` are these steps. From a vertex of
`N` an edge begins by `Z`, goes from step to step by the acyclic matrix `M`, and ends at a vertex by `U`. -/
def Linearization (N : SeriesMatrix ι) (L : Matrix κ κ ℤ) (Z : Matrix ι κ ℤ) : Prop :=
  ∃ (M : Matrix κ κ ℤ) (U : Matrix κ ι ℤ) (height : κ → ℕ), Nonneg Z ∧ Nonneg M ∧ Nonneg U ∧
    (∀ i j, height i ≤ height j → M i j = 0) ∧ L = M + U * Z ∧
    ∀ (s : ℕ) (i j : ι), coeff (s + 1) ((1 - N) i j) = (Z * M ^ s * U) i j

end ShiftConjugacy
