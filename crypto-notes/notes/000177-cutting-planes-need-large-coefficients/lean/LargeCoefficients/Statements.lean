import LargeCoefficients.Definitions
import LargeCoefficients.Game
/-!
# What is proved

The paper's `o(1)` is spelled out: for every `ε > 0` the claims hold for all but finitely many members of a family. The
family and the constant `C` do not depend on `ε`.
-/
namespace LargeCoefficients
open ProofSystems CuttingPlanes Complexity Filter

/-! ## Cutting planes -/

/-- **Theorem 1.1.** There are explicit unsatisfiable 4-CNFs with `m` clauses, and `k = m ^ (1/10 + o(1))`, such that
(a) with coefficients and right sides of `O(k)` bits there is a refutation of `O(m)` lines, and
(b) with coefficients of `k/3` bits every refutation, even a semantic one, has `2 ^ m ^ (1/10 - o(1))` lines. -/
def CuttingPlanesSeparation : Prop :=
  ∃ (n k : ℕ → ℕ) (Φ : ∀ i, CNF (Fin (n i))) (C : ℕ), ExplicitCNFs Φ ∧ ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop,
    let m : ℝ := (Φ i).length
    (Φ i).WidthAtMost 4 ∧ ¬(Φ i).Satisfiable ∧ n i ≤ C * m ∧
    m ^ (1 / 10 - ε) ≤ k i ∧ k i ≤ m ^ (1 / 10 + ε) ∧
    (∃ lines, Refutation (Φ i) lines ∧ NumbersBelow lines (2 ^ (C * k i)) ∧ lines.length ≤ C * m) ∧
    ∀ lines, Refutation (Φ i) lines ∨ SemanticRefutation (Φ i) lines → CoefficientsBelow lines (2 ^ (k i / 3 : ℝ)) →
      2 ^ m ^ (1 / 10 - ε) ≤ (lines.length : ℝ)

/-- **The abstract, and Section 2.6.** There are explicit 4-CNFs with `m` clauses and refutations of `O(m)` lines whose
shortest refutations with polynomially bounded coefficients have `2 ^ m ^ (1/10 + o(1))` lines, no fewer (even if they are
semantic) and no more. For that many lines, coefficients of absolute value at most 2 and right sides `O(m)` are enough. -/
def PolynomialCoefficients : Prop :=
  ∃ (n : ℕ → ℕ) (Φ : ∀ i, CNF (Fin (n i))) (C : ℕ), ExplicitCNFs Φ ∧ ∀ (d : ℕ) (ε : ℝ), 0 < ε → ∀ᶠ i in atTop,
    let m : ℝ := (Φ i).length
    (Φ i).WidthAtMost 4 ∧ n i ≤ C * m ∧ (∃ lines, Refutation (Φ i) lines ∧ lines.length ≤ C * m) ∧
    (∀ lines, Refutation (Φ i) lines ∨ SemanticRefutation (Φ i) lines → CoefficientsBelow lines (m ^ d) →
      2 ^ m ^ (1 / 10 - ε) ≤ (lines.length : ℝ)) ∧
    ∃ lines, Refutation (Φ i) lines ∧ CoefficientsBelow lines 3 ∧ NumbersBelow lines (C * m) ∧
      (lines.length : ℝ) ≤ 2 ^ m ^ (1 / 10 + ε)

/-- **CP\* does not polynomially simulate cutting planes,** even if its coefficients may be polynomial in the length of its
refutation and its steps may be semantic. The size of the refutation to be simulated counts its lines and the bits of its
numbers. (The summand 2 lets a power dominate every polynomial, on small formulas too.) -/
def NoSimulation : Prop :=
  ¬∃ d : ℕ, ∀ (n : ℕ) (Φ : CNF (Fin n)) (lines) (bits : ℕ), Φ.WidthAtMost 4 → Refutation Φ lines →
    NumbersBelow lines (2 ^ bits) →
    let size := n + Φ.length + lines.length + bits + 2
    ∃ small, (Refutation Φ small ∨ SemanticRefutation Φ small) ∧ small.length ≤ size ^ d ∧
      CoefficientsBelow small ((size + small.length) ^ d)

/-! ## Monotone circuits -/

/-- **Theorem 1.2.** There are explicit monotone functions of `m` variables that have monotone real circuits of size
`O(m)` and need monotone Boolean circuits of size `2 ^ m ^ (1/10 - o(1))`. -/
def CircuitSeparation : Prop :=
  ∃ (m : ℕ → ℕ) (f : ∀ i, (Fin (m i) → Bool) → Bool) (C : ℕ), ExplicitFunctions f ∧ ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop,
    Monotone (f i) ∧ (∃ wires, MonotoneRealCircuit (f i) wires ∧ wires.length ≤ C * m i) ∧
    ∀ s : ℕ, InSize .monotone (f i) s → 2 ^ (m i : ℝ) ^ (1 / 10 - ε) ≤ (s : ℝ)

/-! ## The game -/

/-- **The winner of the game is an explicit monotone function,** once its input bits are numbered in polynomial time. (The
family starts at `w = 2`, since the smaller standard games have no input bits.) -/
def GameExplicit : Prop :=
  (∀ G : Game, Monotone G.win) ∧ ∃ order : ∀ i, (Game.standard (i + 2)).InputBit ≃ Fin (Game.standard (i + 2)).m,
    PolyTime order ∧ ExplicitFunctions fun i x => (Game.standard (i + 2)).win fun bit => x (order i bit)

/-- **Proposition 5.6.** The winner of the game is computed by `O(m)` sums, minima and maxima and one comparison. A monotone
real circuit whose wires take few values needs exponential size, and so does a circuit of AND and OR gates. -/
def GameCircuits : Prop :=
  ∃ C : ℕ, ∀ ε : ℝ, 0 < ε → ∀ᶠ w in atTop,
    let G := Game.standard w
    (∃ wires, MinMaxPlusCircuit G.win wires ∧ wires.length ≤ C * G.m) ∧
    (∀ wires, MonotoneRealCircuit G.win wires → (∀ g ∈ wires, (Set.range g).ncard ≤ 2 ^ (G.k / 2)) →
      2 ^ (w - 3) < wires.length ∧ 2 ^ (G.m : ℝ) ^ (1 / 10 - ε) ≤ (wires.length : ℝ)) ∧
    ∀ s : ℕ, InSize .monotone G.win s → 2 ^ (G.m : ℝ) ^ (1 / 10 - ε) ≤ (s : ℝ)

/-- **Theorem 3.4,** the lower bound behind all the others. In a triangle-dag with at most `2 ^ (w - 3)` nodes, the row
function of some node takes more than `R` values. -/
def ManyValues : Prop :=
  ∀ G : Game, G.Admissible → ∀ nodes, G.TriangleDag nodes → nodes.length ≤ 2 ^ (G.w - 3) →
    ∃ g ∈ nodes, G.R < (Set.range g.a).ncard

end LargeCoefficients
