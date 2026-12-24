import QuantumOracleQueries.Definitions.Circuits
import QuantumOracleQueries.Definitions.Classes
import QuantumOracleQueries.Definitions.QuantumQueries

/-!
# Claims that the paper makes in passing
-/

noncomputable section
namespace QuantumOracleQueries
open Complexity (P PSPACE PWith)
open Shared.Quantum (BQPWith)

/-! ## Section 1: some loss is unavoidable -/

/-- The oracle is a pseudorandom generator. The input is its value at a random seed if the secret bit is `true`, and a
random string otherwise. -/
def generatorGame (n m : ℕ) : Game n m m := fun H => do
  let c ← unif Bool
  let a ← if c then (unif (BitString n)).map H else unif (BitString m)
  return (a, c)

/-- Against a generator that adds four bits, `O(√(2 ^ n))` quantum queries have a constant advantage, and `Q` classical
queries have advantage at most `Q / 2 ^ n`.

The two models do not tilt the comparison. A quantum query in the sense of Section 5 costs two of the usual kind
(`QuantumQueryAlgorithm.exists_standard`). A classical algorithm gains nothing by remembering its coins, since it can use the best
ones, and every decision tree is a `ClassicalQueryAlgorithm` (`exists_algorithm_of_tree`). -/
def LossIsUnavoidable : Prop :=
  ∃ C : ℝ, ∀ n : ℕ,
    (∃ A : BitString (n + 4) → QuantumQueryAlgorithm (BitString n) (BitString (n + 4)) Bool,
      (∀ a, (A a).queries ≤ C * √(2 ^ n)) ∧ 1 / 2 + 1 / 16 ≤ (generatorGame n (n + 4)).success fun a => (A a).run) ∧
    ∀ (Q : ℕ) (B : BitString (n + 4) → ClassicalQueryAlgorithm (BitString n) (BitString (n + 4)) Bool),
      (∀ a, (B a).queries ≤ Q) → ((generatorGame n (n + 4)).success fun a => (B a).run) ≤ 1 / 2 + Q / 2 ^ n

/-! ## Section 8: the conjecture on query weights -/

/-- **The conjecture of Blanc, Docter, Strassle and Tan,** in its strong form. If a quantum algorithm accepts a fraction `δ` of
the oracles and rejects a fraction `δ`, then some position has expected query weight `1 / poly(T, log (1 / δ))`. -/
def HeavyPosition : Prop :=
  ∀ (X Y : Type) [Fintype X] [DecidableEq X] [Fintype Y] [Nonempty Y] (T : ℕ) (A : QuantumQueryAlgorithm X Y Bool) (δ : ℝ),
    1 ≤ T → A.queries = T → 0 < δ →
    δ ≤ (unif (X → Y)).pr (fun H => 2 / 3 ≤ (A.run H).mass true) →
    δ ≤ (unif (X → Y)).pr (fun H => (A.run H).mass true ≤ 1 / 3) →
    ∃ i, 1 / (2 ^ 37 * T ^ 5 * ⌈Real.logb 2 (4 / δ)⌉₊ ^ 2) <
      (unif (X → Y)).ex fun H => A.algorithm.queryWeight (A.oracle H) (·.1 = i)

/-! ## The end of Section 8 -/

/-- A random oracle separates `BQP` from `P` only if `PromiseBQP ⊈ PromiseBPP`. -/
def RandomOracleCollapseToP : Prop := PromiseBQP ⊆ PromiseBPP → ∀ᵐ O ∂randomLanguage, BQPWith O = PWith {O}

/-- In particular, it does so only if `P ≠ PSPACE`. -/
def RandomOracleCollapseFromPSPACE : Prop := P = PSPACE → ∀ᵐ O ∂randomLanguage, BQPWith O = PWith {O}

end QuantumOracleQueries
