import Shared.Algebra.Codes.Defs
import Shared.Probability.Entropy.Definitions

/-!
# Definitions

The notions of Section 1.1 that the libraries lack. From Mathlib come `hammingDist`, `logb` and the linear algebra. From the
shared library come

* `Code.rate C`, which is `log_q |C| / n`;
* `Code.ListDecodable C δ L`: at most `L` codewords are within relative distance `δ` of any one word;
* `LinearCode F (Fin n)`, a subspace of `Fⁿ`, and its dimension `C.dim`;
* finite probability distributions (`Law`, `unif`, `μ.cond E`, `μ.pr E`);
* `binaryEntropy`, the binary entropy function in bits.
-/

noncomputable section

open Finset

namespace RandomLinearCodes

variable {n : ℕ} {A : Type} [DecidableEq A]

/-- The relative Hamming distance: the fraction of the positions in which two words differ. -/
def relDist (x y : Fin n → A) : ℝ := hammingDist x y / n

/-- The code `C` is *`(δ, L)`-average-radius list-decodable*: any `L + 1` distinct codewords are at an average
relative distance of more than `δ` from any word. -/
def AvgRadiusDecodable (C : Set (Fin n → A)) (δ : ℝ) (L : ℕ) : Prop :=
  ∀ (y : Fin n → A) (S : Finset (Fin n → A)), (∀ c ∈ S, c ∈ C) → #S = L + 1 → δ < (∑ c ∈ S, relDist c y) / (L + 1)

/-- A *random linear code*: a uniformly random subspace of dimension `k ≤ n` in `Fⁿ`. -/
def randomLinearCode (F : Type) [Field F] [Fintype F] (n k : ℕ) : Law (LinearCode F (Fin n)) :=
  (unif (LinearCode F (Fin n))).cond fun C => C.dim = k

/-- There is a `(δ, L)`-list-decodable code, linear or not, of block length `n` and rate at least `R` over an alphabet of
size `q`. The lower bounds say for which parameters this can hold. -/
def CodeExists (n q : ℕ) (R δ : ℝ) (L : ℕ) : Prop :=
  ∃ (A : Type) (_ : Fintype A) (_ : DecidableEq A) (C : Set (Fin n → A)),
    Fintype.card A = q ∧ R ≤ Code.rate C ∧ Code.ListDecodable C δ L

end RandomLinearCodes
