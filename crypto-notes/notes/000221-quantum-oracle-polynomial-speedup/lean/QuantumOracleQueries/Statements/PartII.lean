import QuantumOracleQueries.Definitions.Circuits
import QuantumOracleQueries.Definitions.Classes
import QuantumOracleQueries.Definitions.QuantumQueries

/-!
# The results of Part II

Sections 5 to 9 of the paper.
-/

noncomputable section
namespace QuantumOracleQueries
open Cryptography (QueryAlg)

/-! ## Section 5: two quoted results

Their proofs come from the project `aaronson-ambainis-proof`. A uniform extension of the partial assignment `ρ` is `fake ρ`. -/

/-- **Theorem 5.1.** A shallow decision tree on the unread positions approximates the acceptance probability on all but
exponentially few fakes. -/
def TreeOnUnread : Prop :=
  ∀ (X Y : Type) [Fintype X] [DecidableEq X] [Fintype Y] [Nonempty Y] (A : QuantumQueryAlgorithm X Y Bool) (ρ : List (X × Y))
    (T k : ℕ) (ε : ℝ), 1 ≤ T → A.queries ≤ T → 0 < ε → ε ≤ 1 → 1 ≤ k →
    ∃ g : QueryAlg X Y ℝ, g.AtMost ⌊2 ^ 26 * T ^ 5 * k ^ 3 / ε ^ 3⌋₊ ∧
      (∀ H, (g.asked H).Nodup ∧ (∀ i ∈ g.asked H, i ∉ ρ.map Prod.fst) ∧ g.run H ∈ Set.Icc 0 1) ∧
      (fake ρ).pr (fun H => ε < |(A.run H).mass true - g.run H|) ≤ 3 / 2 ^ k

/-- **Proposition 5.2.** If weights `W` bound the squared changes of `f`, and every unread position has a small expected weight,
then `f` is near its median `μ` on all but exponentially few fakes. -/
def ThinTailsOnFakes : Prop :=
  ∀ (X Y : Type) [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Nonempty Y] (f : (X → Y) → ℝ) (W : (X → Y) → X → ℝ)
    (ρ : List (X × Y)) (L ε μ : ℝ) (k : ℕ), 0 < L → 0 < ε → 1 ≤ k → (∀ H i, 0 ≤ W H i) → (∀ H, ∑ i, W H i ≤ L) →
    (∀ H H', |f H - f H'| ^ 2 ≤ ∑ i with H i ≠ H' i, W H i) →
    (∀ i ∉ ρ.map Prod.fst, (fake ρ).ex (W · i) ≤ ε ^ 6 / (2 ^ 13 * k ^ 2 * L ^ 2)) →
    1 / 2 ≤ (fake ρ).pr (f · ≤ μ) → 1 / 2 ≤ (fake ρ).pr (μ ≤ f ·) →
    (fake ρ).pr (fun H => ε < |f H - μ|) ≤ 2 / 2 ^ k

/-! ## Section 6: simulation on all inputs at once -/

/-- **Theorem 6.1(a).** In unlimited time, `O(T⁵ (S + log (1 / γ))³ / ε³)` classical queries simulate `T` quantum ones. -/
def SimulationInUnlimitedTime : Prop :=
  ∀ (n m S T : ℕ) (A : BitString S → QuantumQueryAlgorithm (BitString n) (BitString m) Bool) (ε γ : ℝ),
    1 ≤ T → (∀ a, (A a).queries ≤ T) → 0 < ε → ε ≤ 1 → 0 < γ → γ ≤ 1 →
    ∃ B : BitString S → ClassicalQueryAlgorithm (BitString n) (BitString m) Bool,
      (∀ a, (B a).queries ≤ 2 ^ 26 * T ^ 5 * (S + ⌈Real.logb 2 (3 / γ)⌉₊) ^ 3 / ε ^ 3) ∧
      Simulates ε γ (fun a => (B a).run) fun a => (A a).run

/-- What Theorem 6.1(b) asks of a uniform algorithm, apart from its running time. Given a circuit, `E = 1 / ε`
and `k`, it `(ε, γ)`-simulates the circuit with `O(T⁶ k³ / ε⁶)` queries. -/
def SimulatesAllCircuits (G : AlgebraicGates) (B : UniformAlgorithm (ℕ × ℕ) Bool) : Prop :=
  ∀ (n m S T E : ℕ) (A : QuantumCircuit G n m S 1) (γ : ℝ), 1 ≤ T → A.queries ≤ T → 1 ≤ E → 0 < γ → γ ≤ 1 →
    let k := S + ⌈Real.logb 2 (16 * E / γ)⌉₊
    let eve := B.given A (E, k)
    (∀ a, (eve a).queries ≤ 2 ^ 33 * T ^ 6 * k ^ 3 * E ^ 6) ∧ Simulates (1 / E) γ (fun a => (eve a).run) A.run

/-- **Theorem 6.1(b):** simulation in quantum polynomial time. -/
def SimulationInQuantumTime : Prop :=
  ∀ G : AlgebraicGates, ∃ B : UniformAlgorithm (ℕ × ℕ) Bool, InQuantumPolyTime B ∧ SimulatesAllCircuits G B

/-- **Theorem 6.1(b):** simulation in probabilistic polynomial time, if `PromiseBQP ⊆ PromiseBPP`. -/
def SimulationInProbabilisticTime : Prop :=
  PromiseBQP ⊆ PromiseBPP →
    ∀ G : AlgebraicGates, ∃ B : UniformAlgorithm (ℕ × ℕ) Bool, InProbabilisticPolyTime B ∧ SimulatesAllCircuits G B

/-- **Corollary 6.2:** a simulation does as well in every game. -/
def SimulationMatchesSuccess : Prop :=
  ∀ (n m S : ℕ) (game : Game n m S) (A B : Eavesdropper n m S) (ε γ : ℝ), 0 ≤ ε → Simulates ε γ B A →
    |game.success A - game.success B| ≤ ε + γ

/-! ## Section 7: a better bound for classical games -/

/-- The joint distribution of the input, the secret and the attacker's output, when a classical algorithm computes the
first two from a random oracle. -/
def experiment {X Y In Secret Out : Type} [Fintype X] [Fintype Y] [Nonempty Y] (honest : Law (QueryAlg X Y (In × Secret)))
    (attacker : In → (X → Y) → Law Out) : Law (In × Secret × Out) := do
  let H ← unif (X → Y)
  let P ← honest
  let (a, c) := P.run H
  let answer ← attacker a H
  return (a, c, answer)

/-- **Proposition 7.1.** If the honest parties make `q` classical queries, then putting `thriftyEve`, who makes fewer than `R`
queries, in the place of the attack changes the experiment by at most `2 T √(q / R)` in statistical distance (`Close`). -/
def ClassicalGameBound : Prop :=
  ∀ (X Y In Secret Out : Type) [Fintype X] [DecidableEq X] [Fintype Y] [Nonempty Y] (q T R : ℕ) [NeZero T] [NeZero R]
    (honest : Law (QueryAlg X Y (In × Secret))) (A : In → QuantumQueryAlgorithm X Y Out),
    (∀ P ∈ honest.support, P.AtMost q) → (∀ a, (A a).queries = T) →
    Close (2 * T * √(q / R)) (experiment honest fun a => (A a).run)
      (experiment honest fun a => (thriftyEve ((A a).look T) (A a).run R).run)

/-! ## Section 8: BQP versus BPP relative to a random oracle -/

/-- **Corollary 8.1,** first claim: if quantum computers have no superpolynomial advantage on decision problems, then a random
oracle gives them none on decision problems. -/
def RandomOracleCollapse : Prop :=
  PromiseBQP ⊆ PromiseBPP → ∀ᵐ O ∂randomLanguage, PromiseBQPWith O ⊆ PromiseBPPWith O

/-- **Corollary 8.1,** second claim: if they have such an advantage, then a random oracle does not take it away. -/
def RandomOracleSeparation : Prop :=
  ¬PromiseBQP ⊆ PromiseBPP → ∀ᵐ O ∂randomLanguage, ¬PromiseBQPWith O ⊆ PromiseBPPWith O

/-- **As in the abstract:** a random oracle separates the two classes only if they differ without it. -/
def RandomOracleEquality : Prop :=
  PromiseBQP = PromiseBPP → ∀ᵐ O ∂randomLanguage, PromiseBQPWith O = PromiseBPPWith O

/-! ## Section 9: presampling -/

/-- For each value `z` of the advice `ζ H` there is a mixture `source z` of `P`-bit-fixing sources, such that an algorithm
with the advice and `T` quantum queries tells that mixture from the real oracle with advantage at most `advantage T`. -/
def CanBePresampled {N M S : ℕ} [NeZero M] (ζ : (Fin N → Fin M) → BitString S) (P : ℕ) (advantage : ℕ → ℝ) : Prop :=
  ∃ source : BitString S → Law (Fin N → Fin M), (∀ z, IsBitFixingMixture P (source z)) ∧
    ∀ (T : ℕ) (A : BitString S → QuantumQueryAlgorithm (Fin N) (Fin M) Bool), (∀ z, (A z).queries ≤ T) →
      let real := (unif (Fin N → Fin M)).bind fun H => (A (ζ H)).run H
      let presampled := (unif (Fin N → Fin M)).bind fun H => (source (ζ H)).bind (A (ζ H)).run
      |real.mass true - presampled.mass true| ≤ advantage T

/-- **Theorem 9.1.** To an algorithm with `S` bits of advice and `T` quantum queries, the oracle looks like a mixture of
`P`-bit-fixing sources, up to an advantage of `O((S + log P) (T⁵ / P) ^ (1/4))`. -/
def Presampling : Prop :=
  ∃ K : ℝ, ∀ (N M S P : ℕ) [NeZero M] (ζ : (Fin N → Fin M) → BitString S), 2 ≤ P →
    CanBePresampled ζ P fun T => K * (S + Real.logb 2 P) * (T ^ 5 / P : ℝ) ^ (1 / 4 : ℝ)

/-- **The conjecture of Guo, Li, Liu and Zhang** holds with any exponent `C < 1/5` and with `h(S) = K (S + 1)`. -/
def PresamplingConjecture : Prop :=
  ∀ C : ℝ, 0 < C → C < 1 / 5 → ∃ K : ℝ, ∀ (N M S P : ℕ) [NeZero M] (ζ : (Fin N → Fin M) → BitString S), 1 ≤ P →
    CanBePresampled ζ P fun T => K * (S + 1) * T * (Real.logb 2 M / P) ^ C

end QuantumOracleQueries
