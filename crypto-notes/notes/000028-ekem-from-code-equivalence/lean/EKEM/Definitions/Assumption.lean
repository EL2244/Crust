import EKEM.Definitions.Codes
import EKEM.Definitions.Security

/-! # Code equivalence with fixed coordinates (Assumption 4.1) -/

noncomputable section
namespace EKEM

/-- A code is given by its reduced echelon basis, row by row, with six bits for each entry. -/
def describeCode {N : ℕ} (C : Code N) : List Bool :=
  ((echelonBasis C).flatMap List.ofFn).flatMap fun x => binary 6 x.val

/-- A mask is given by the image and the sign of each position. -/
def describeMask {n : ℕ} (g : Mask n) : List Bool :=
  (List.finRange n).flatMap fun i => binary (Nat.clog 2 n) (g.perm i) ++ [g.negates i]

/-- The success probability of a solver. The code `Y` is a uniform self-orthogonal code of dimension `k`, with `n`
positions and `ℓ` fixed coordinates, and `μ` is a uniform mask on the positions. Given `Y` and `Yμ`, the solver has to
write down a mask `μ'` with `Yμ' = Yμ`. It may query an independent random oracle, on inputs that are long enough
to hold a query of an attacker and a prefix. -/
def solves (A : Program Empty) (n ℓ k : ℕ) : ℝ :=
  (randomCode (n + ℓ) k).ex fun Y => (unif (Mask n)).ex fun μ => (randomOracle (2 * maxQuery)).ex fun H =>
    A.prob H (describeCode Y ++ describeCode (image μ.applyFirst Y))
      (describeMask '' {μ' : Mask n | image μ'.applyFirst Y = image μ.applyFirst Y})

/-- A solver's steps. A hash query counts as 2²⁰ for every full 136 bytes of input and output, and as at least one. -/
def solverSteps : Operation → ℕ
  | .elementary => 1
  | .query _ question answer => max 1 (2 ^ 20 * ((question + answer) / (8 * 136)))

/-- **Assumption 4.1**, with the exponent `P`. No solver of `2 ^ P` steps succeeds half of the time on codes of length
15 922 and dimension 6361, in which 3293 of the coordinates are fixed. The description of a solver is counted in lines,
and it need not reset its work space. -/
def Assumption (c : Computer) (P : ℕ) : Prop :=
  ∀ A : Program Empty, c.Runs A → A.QueriesFit (2 * maxQuery) → A.CostsAtMost solverSteps (2 ^ P) →
    solves A 12629 3293 6361 < 1 / 2

end EKEM
