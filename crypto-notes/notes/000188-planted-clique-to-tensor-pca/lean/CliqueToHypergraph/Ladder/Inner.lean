import CliqueToHypergraph.Signs.Basic

/-!
# The part of the graph from which the scores are built
-/

noncomputable section

namespace CliqueToHypergraph

open Finset

/-- The inner vertices: `h` parts of size `n`, one for each stage of the ladder. -/
abbrev Inner (h n : ℕ) := Fin h × Fin n

/-- A sign for each inner vertex. This is what a score reads. -/
abbrev Row (h n : ℕ) := Inner h n → Bool

/-- A vertex and a vertex of an earlier part. -/
abbrev InnerPair (h n : ℕ) := {e : Inner h n × Inner h n // e.2.1 < e.1.1}

/-- The signs of the pairs between different inner parts. -/
abbrev InnerGraph (h n : ℕ) := InnerPair h n → Bool

/-- A score that is computed from the inner graph. -/
abbrev GraphScore (h n : ℕ) := InnerGraph h n → Row h n → ℝ

variable {h n : ℕ}

/-- The vertices of `Y` in the part `b`. -/
def inPart (Y : Finset (Inner h n)) (b : Fin h) : Finset (Fin n) := univ.filter fun v => (b, v) ∈ Y

/-- A random inner graph with a clique on `Y`. -/
def innerGraph (Y : Finset (Inner h n)) : Law (InnerGraph h n) := planted 1 fun e => e.1.1 ∈ Y ∧ e.1.2 ∈ Y

/-- What the ladder asks of the parameters. -/
structure LadderBounds (α : ℝ) (h n Γ : ℕ) : Prop where
  pos : 0 < α
  small : α ≤ 1 / 100
  stages : 1 ≤ h
  /-- Clipping costs less than the response at the top. -/
  clipping : Real.exp (-1 / α) ≤ α ^ (6 * h)
  /-- A chance `3 / Γ` of failure at each stage is small in total. -/
  reliable : 6000 * h ≤ Γ
  /-- The auxiliary cliques leave nearly all rows random. -/
  room : 2 ^ h ^ 2 * (Γ : ℝ) ^ 5 ≤ √n

end CliqueToHypergraph
