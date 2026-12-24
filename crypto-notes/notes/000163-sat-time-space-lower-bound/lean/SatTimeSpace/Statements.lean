import SatTimeSpace.Definitions
/-!
# Statements

Every statement in this file is proved, with no hypothesis. `Main.lean` says where.
-/
namespace SatTimeSpace

/-! ## The lower bound -/

/-- The three problems in the format `F`, and the two of fixed width. -/
def problems (F : Format) : List Problem := [SAT F, ThreeSAT F, xSAT F, SAT₀, xSAT₀]

/-- There is ε > 0 such that none of the problems, in any format, is solved in time n^c and space
n^ε. -/
def LowerBound (M : Model) (c : ℝ) : Prop := ∃ ε > 0, ∀ F, ∀ A ∈ problems F, ¬ M.SolvesIn A c ε

/-- **Theorem 1.1.** For every c < c* there is ε > 0 such that no deterministic RAM solves SAT, 3-SAT
or xSAT in time n^c and space n^ε. -/
def MainTheorem : Prop := ∀ c < cStar, LowerBound RAM c

/-- **The abstract.** No deterministic RAM decides satisfiability in time n^1.9087 and space
n^o(1). -/
def Headline : Prop :=
  ∀ (F : Format) (s : ℕ → ℕ), Shared.ExponentAtMost s 0 →
    ¬ RAM.Solves (SAT F) (fun n => (n : ℝ) ^ (1.9087 : ℝ)) (fun n => s n)

/-- The constants have the values that the paper prints. -/
def Values : Prop :=
  (1.80193 < c₀ ∧ c₀ < 1.80194) ∧ (1.86676 < cHidden ∧ cHidden < 1.86677) ∧
    (1.90321 < c₁ ∧ c₁ < 1.90322) ∧ (1.90879 < cStar ∧ cStar < 1.90880)

/-- **Appendix B.2.** The theorem also holds for random-access Turing machines, for word RAMs, for
RAMs with logarithmic cost, and in every model that a RAM simulates. -/
def OtherModels : Prop :=
  ∀ c < cStar, LowerBound randomAccessTM c ∧ LowerBound wordRAM c ∧ LowerBound logCostRAM c ∧
    ∀ M : Model, M.SimulatedByRAM → LowerBound M c

/-- **Section 6.2.** It holds, with one ε, for everything to which one of the problems reduces
locally. The case of xSAT₀ is the paper's "Algorithm(c, ε) is false". -/
def OtherProblems : Prop :=
  ∀ c < cStar, ∃ ε > 0, ∀ F, ∀ A ∈ problems F, ∀ B, ReducesLocally A B → ¬ RAM.SolvesIn B c ε

/-- **Section 6.2.** NTIME(n) ⊈ DTISP(n^c, n^ε). -/
def ClassSeparation : Prop :=
  ∀ c < cStar, ∃ ε > (0 : ℝ),
    ¬ NTIME (fun n => n) ⊆ DTISP (fun n => (n : ℝ) ^ c) (fun n => (n : ℝ) ^ ε)

/-! ## The idea -/

open HiddenBits in
/-- **Lemma 8.1: hidden bits are found slowly.** Take 2^S decision trees of depth `r`, such as the
runs of `r` steps from all configurations of `S` bits. A seed is good if, whatever is hidden, each tree
finds fewer than `S` hidden bits. In an `S`-wise independent family, all but a fraction 4^S / S! of the
seeds are good. So for S ≥ 9 some seed is. -/
def RestrictionLemma : Prop :=
  ∀ (m r S : ℕ) (β Seed : Type) [Finite Seed] [Nonempty Seed]
    (trees : List (Complexity.DecisionTree (Fin m × Fin r) β)) (H : Seed → Fin m → Fin r),
    trees.length ≤ 2 ^ S → (∀ T ∈ trees, T.depth ≤ r) → Independent S H →
    let Good seed := ∀ X, ∀ T ∈ trees, found T (H seed) X < S
    Nat.card {seed // ¬ Good seed} * S.factorial ≤ 4 ^ S * Nat.card Seed ∧ (9 ≤ S → ∃ seed, Good seed)

/-- **Section 8.1.** For blocks of 2^k bits there is such a family whose seeds have `S e` bits, where
`e` bits suffice for the number of a block and for a position in it. The time to evaluate its
functions is not stated here. -/
def ShortSeeds : Prop :=
  ∀ m k S e : ℕ, m ≤ 2 ^ e → k ≤ e →
    ∃ H : (Fin (S * e) → Bool) → Fin m → Fin (2 ^ k), HiddenBits.Independent S H

/-- **Section 3.5.** How far the loop goes if a segment is verified step by step, by the speedup, or
in batches. -/
def LimitsOfTheLoop : Prop :=
  ∀ c > 1, (Loop.Succeeds c (fun _ _ => 1) ↔ c < c₀) ∧
    (Loop.Succeeds c (fun ν _ => ν) ↔ c < cHidden) ∧
    (Loop.Succeeds c (fun ν γ => (c - 1) * ν / γ) ↔ c < c₁)

/-- **Theorem 9.1.** A case of Theorem 1.1, which has a shorter proof. -/
def FirstBound : Prop := ∀ c < c₁, LowerBound RAM c

/-! ## The limit of the method -/

/-- **Theorem 11.2.** The four rules reach a contradiction exactly for c < 2 cos(π/7) without hiding,
and exactly for c < c* with it. -/
def LimitOfTheRules : Prop :=
  ∀ c > 1, (RuleSystem.Succeeds .withoutHiding c ↔ c < c₀) ∧
    (RuleSystem.Succeeds .withHiding c ↔ c < cStar)

/-- **Corollary 11.4** (Buss and Williams) and its converse (Williams). The reduced rules have a
refutation exactly for c < 2 cos(π/7). -/
def LimitOfAlternationTrading : Prop := ∀ c > 1, AlternationTrading.HasRefutation c ↔ c < c₀

/-! ## Checks on the definitions

A lower bound is cheap if the problem is ill-posed or the machine is too weak. -/

/-- The example of a format is what it claims to be. -/
def DimacsExample : Prop :=
  dimacs.write [[(0, true), (11, false), (3, true)], [(0, false), (11, true)]] =
    ascii "p cnf 12 2\n1 -12 4 0\n-1 12 0\n"

/-- Given enough time and space, a RAM does solve the three problems. -/
def SolvableAtAll : Prop :=
  ∃ T s, RAM.Solves (SAT dimacs) T s ∧ RAM.Solves (ThreeSAT dimacs) T s ∧ RAM.Solves (xSAT dimacs) T s

/-- In the problems of fixed width, no string has both answers. -/
def FixedWidthWellPosed : Prop := ∀ A ∈ [SAT₀, xSAT₀], ∀ x, ¬ (A x true ∧ A x false)

/-- Within the bounds of the theorem a RAM recognizes palindromes. (A machine that walks along its
input is known to need c + ε ≥ 2 for this.) -/
def RAMHasRandomAccess : Prop :=
  ∀ c > 1, ∀ ε > 0, RAM.SolvesIn (fun x b => b = true ↔ x.reverse = x) c ε

/-- If the input starts with `k` ones and a zero, a random-access Turing machine finds its bit number
2^k in k + 3 steps. -/
def TMHasRandomAccess : Prop :=
  ∃ M, ∀ (x : List Bool) (k : ℕ) (h : 2 ^ k < x.length), List.replicate k true ++ [false] <+: x →
    randomAccessTM.Answers M x x[2 ^ k] (k + 3) (k + 1)

/-- A word RAM finds the middle bit of its input in constant time. -/
def WordRAMHasRandomAccess : Prop :=
  ∃ T : ℝ, wordRAM.Solves (fun x b => x[x.length / 2]? = some b) (fun _ => T) (fun _ => 0)

/-- The RAM with logarithmic cost is a model that a RAM simulates. Conversely, it does whatever the RAM
does, at the price of a factor O(s) in time and space. -/
def LogCostIsComparable : Prop :=
  logCostRAM.SimulatedByRAM ∧ ∀ P : List RAM.Instruction, ∃ κ, ∀ x b T s,
    RAM.Answers P x b T s → logCostRAM.Answers P x b (T * (9 * s + κ)) (s * s)

/-- Dropping the second formula is a local reduction. -/
def ReductionExample : Prop := ReducesLocally xSAT₀ SAT₀

end SatTimeSpace
