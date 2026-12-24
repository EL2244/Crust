import CliqueToHypergraph.Signs.Basic

/-!
# Forging a table from a graph (Section 2, steps 1 and 2 of Construction 5.2)

An entry `J` of the table belongs to a set of vertices of the part `C`. We multiply their rows on a part `B i`, which
gives something like the row of a new vertex. For each vertex of `A` we take the inner product of this row with its own,
under random weights, and toss a sign with a proportional mean. The entry is a coin toss, biased by the score of these
signs. There are `t` parts `B i`, one for each factor of the score.
-/

noncomputable section

namespace CliqueToHypergraph

open Finset

variable {A C E : Type} [Fintype A] [Fintype C] [Fintype E] {t n : ℕ}

/-- A weight is the magnitude of a sum of `n` fair signs, scaled so that `n` weights have length about 1. -/
def weight (n : ℕ) : Law ℝ := law fun e : Fin n → Bool => |∑ j, sgn (e j)| / n

/-- The mean of the sign that a weighted row `ξ` gives to the product of rows `w`. -/
def rowMean (α : ℝ) (ξ w : Fin n → ℝ) : ℝ := clip (α * ∑ q, ξ q * w q) / 2

/-- A row that is +1 on `Y` and random elsewhere, multiplied by independent weights. -/
def weightedRow (Y : Finset (Fin n)) : Law (Fin n → ℝ) :=
  Law.pi fun q => (randomSign (if q ∈ Y then 1 else 0)).bind fun x => (weight n).map fun ω => sgn x * ω

/-- The factor that brings the lean on the clique to exactly `α³`, if `k` vertices of the clique are in `B i`. -/
def tuning (α : ℝ) (n k : ℕ) : ℝ :=
  α ^ 3 / (weightedRow (univ.filter fun q : Fin n => q.val < k)).ex fun ξ => rowMean α ξ fun _ => 1

/-- The signs of the pairs between `A` and the parts `B i`. -/
abbrev CrossEdges (t n : ℕ) (A : Type) := (Fin t × A) × Fin n → Bool

/-- Their law, if the clique meets `A` in `YA` and `B i` in `YB i`. -/
def crossEdges (YA : Finset A) (YB : Fin t → Finset (Fin n)) : Law (CrossEdges t n A) :=
  planted 1 fun x => x.1.2 ∈ YA ∧ x.2 ∈ YB x.1.1

/-- The product of the rows of the vertices `S`, on the part `B i`. -/
def rowProduct (cb : CrossEdges t n C) (i : Fin t) (S : Finset C) (q : Fin n) : ℝ := ∏ c ∈ S, sgn (cb ((i, c), q))

/-- The forged table, from the score `φ` and the edges `ab` and `cb`. -/
def forge (α : ℝ) (ρ : Fin t → ℝ) (verts : E → Finset C) (φ : (Fin t × A → Bool) → ℝ) (ab : CrossEdges t n A)
    (cb : CrossEdges t n C) : Law (E → Bool) :=
  ((weight n).iid ((Fin t × A) × Fin n)).bind fun ω => signs fun J =>
    (signs fun u => ρ u.1 * rowMean α (fun q => sgn (ab (u, q)) * ω (u, q)) (rowProduct cb u.1 (verts J))).ex φ

/-- The table that is forged from a random graph with a clique, when the sizes `|YB i|` are guessed correctly. -/
def forged (α : ℝ) (verts : E → Finset C) (φ : (Fin t × A → Bool) → ℝ) (YA : Finset A) (YB : Fin t → Finset (Fin n))
    (YC : Finset C) : Law (E → Bool) :=
  (crossEdges YA YB).bind fun ab => (crossEdges YC YB).bind fun cb =>
    forge α (fun i => tuning α n (YB i).card) verts φ ab cb

/-- What the forgery asks of the parameters and of the clique. -/
structure ForgeryBounds (α : ℝ) (YA : Finset A) (YB : Fin t → Finset (Fin n)) : Prop where
  pos : 0 < α
  small : α ≤ 1 / 100
  large : 10000 ≤ n
  parts : 1 ≤ t
  dense : ∀ i, α * √n ≤ (YB i).card
  sparse : ∀ i, (YB i).card ≤ 2 * √n
  few_rows : α ^ 2 * t * Fintype.card A ≤ n / 10000
  few_clique_rows : α ^ 2 * t * YA.card ≤ √n / 10000

end CliqueToHypergraph
