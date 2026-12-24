import CliqueToHypergraph.Signs.Basic

/-!
# Tables that are scored from independent rows

This is the shape of the forgery, with the graph left out. Each row `u` draws a vector `M u` that has one mean for each
entry `J` of the table. The entry `J` gets one sign from each row, of mean `M u J`, and applies a score `φ` to them.
-/

noncomputable section

namespace CliqueToHypergraph

open Finset

variable {U E Ω : Type} [Fintype U] [Fintype E]

open Classical in
/-- The table in which the entries to `keep` are scored and the others are independent fair signs. -/
def scoredTable (rows : U → Law (E → ℝ)) (φ : (U → Bool) → ℝ) (keep : E → Prop) : Law (E → Bool) :=
  (Law.pi rows).bind fun M => signs fun J => if keep J then (signs fun u => M u J).ex φ else 0

open Classical in
/-- The second of two random vectors should be the first with its entry `J` negated. This is the mean square of the
error at the entry `J'`. -/
def reflectionError (π : Law ((E → ℝ) × (E → ℝ))) (J J' : E) : ℝ :=
  π.ex fun M => (M.2 J' - if J' = J then -M.1 J' else M.1 J') ^ 2

/-- Every row can be coupled with a copy of itself in which the mean for `J` is nearly negated and the other means
hardly move. This takes the place of the small intersections of Nisan and Wigderson. The rows may depend on common coins
`μ`. -/
def Reflectable (μ : Law Ω) (rows : Ω → U → Law (E → ℝ)) (bound : ℝ) (J : E) : Prop :=
  ∃ π : Ω → U → Law ((E → ℝ) × (E → ℝ)), (∀ ω u, (π ω u).IsCoupling (rows ω u) (rows ω u)) ∧
    ∀ J', (μ.ex fun ω => Real.exp (2 * ∑ u, reflectionError (π ω u) J J')) ≤ bound

/-- Random means for the entries of a table. They are 0 outside, so those entries are independent fair signs. The
entries that are `inside` have the common bias `μ` and are uncorrelated, but need not be independent. -/
structure PairwiseBiased (inside : E → Prop) (μ : ℝ) (means : Law (E → ℝ)) : Prop where
  bounded : ∀ m ∈ means.support, ∀ J, |m J| ≤ 1
  outside : ∀ m ∈ means.support, ∀ J, ¬ inside J → m J = 0
  bias : ∀ J, inside J → (means.ex fun m => m J) = μ
  uncorrelated : ∀ J J', inside J → inside J' → J ≠ J' → (means.ex fun m => m J * m J') = μ ^ 2

end CliqueToHypergraph
