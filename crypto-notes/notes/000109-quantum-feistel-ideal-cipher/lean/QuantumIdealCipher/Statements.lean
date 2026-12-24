import QuantumIdealCipher.Definitions.TestCircuits
import QuantumIdealCipher.Definitions.Models

/-! # The theorems

Words have `n` bits, and the paper's `N^(1/4)` is `2 ^ (n / 4)` with a real exponent. -/

noncomputable section
namespace QuantumIdealCipher
open Matrix Shared.Quantum
set_option synthInstance.maxSize 512

/-! ## Thirteen Feistel rounds -/

/-- **Theorem 7.6.** The Feistel network with at least thirteen rounds is indifferentiable from an ideal cipher under
superposition queries. -/
def FeistelIndifferentiable : Prop :=
  ∀ r ≥ 13, ∃ C : ℕ, ∀ n κ q : ℕ,
    (feistelNetwork r n κ).Indifferentiable q (C * q ^ 2) (C * q ^ (7 / 2 : ℝ) / 2 ^ (n / 4 : ℝ))

/-- **Theorem 1.1**, which is Theorem 7.6 with Proposition 7.10. The same holds with a simulator whose circuits have no
T gates and are generated in time polynomial in `n`, `κ` and `q`. -/
def FeistelEfficient : Prop :=
  ∀ r ≥ 13, ∃ (C : ℕ) (S : ℕ × ℕ × ℕ → CircuitSimulator), CircuitSimulator.Generated S ∧ ∀ n κ q : ℕ,
    let simulator := (S (n, κ, q)).withOracle
    ((S (n, κ, q)).prepare.Uses 4 ∧ (S (n, κ, q)).call.Uses 4) ∧
    (S (n, κ, q)).prepare.queries = 0 ∧ (S (n, κ, q)).call.queries ≤ C * q ^ 2 ∧ (∀ E, (simulator E).IsValid) ∧
    ∀ D, D.queries ≤ q → (feistelNetwork r n κ).advantage simulator D ≤ C * q ^ (7 / 2 : ℝ) / 2 ^ (n / 4 : ℝ)

/-- **Theorem 7.9**, with Proposition 7.10. One efficient simulator works for any number of queries, if the
distinguisher chooses her interfaces classically. -/
def FeistelUniversal : Prop :=
  ∀ r ≥ 13, ∃ (C : ℕ) (S : ℕ × ℕ → UniversalSimulator), UniversalSimulator.Generated S ∧ ∀ n κ q : ℕ,
    let simulator := (S (n, κ)).withOracle q
    (∀ j, ((S (n, κ)).call j).Uses 4 ∧ ((S (n, κ)).call j).queries ≤ C * (j + 1) ^ 2) ∧
    (∀ E, (simulator E).IsValid) ∧
    ∀ D, D.queries ≤ q → (feistelNetwork r n κ).measuredAdvantage simulator D ≤ C * q ^ 4 / 2 ^ (n / 4 : ℝ)

/-- In asymptotic form (Definition 7.11), with all rounds made from one random oracle. -/
def FeistelStronglyIndifferentiable : Prop :=
  ∀ r ≥ 13, ∀ (k : ℕ) (name : Fin r ↪ Word k) (κ : Polynomial ℕ),
    (roundsModel k κ).Computed (cipherModel κ) (namedFeistel κ name) ∧
    (roundsModel k κ).StronglyIndifferentiable (cipherModel κ) (namedFeistel κ name)

/-! ## What indifferentiability is for (Sections 1 and 15) -/

/-- A scheme that is secure with an ideal cipher stays secure with the Feistel network, in every single-stage game. -/
def FeistelPreservesSecurity : Prop :=
  ∀ r ≥ 13, ∀ (k : ℕ) (name : Fin r ↪ Word k) (κ : Polynomial ℕ),
    (roundsModel k κ).PreservesSecurity (cipherModel κ) (namedFeistel κ name)

/-- The composition theorem for efficient attackers. -/
def EfficientComposition : Prop :=
  ∀ (A B : IdealModel) [A.OnStrings] [B.OnStrings] (build : A.Map B),
    A.StronglyIndifferentiable B build → A.PreservesSecurity B build

/-- The composition theorem with concrete bounds, for attackers with unlimited time, of whom only the queries are
counted. Such an attacker has the same form as a simulator. Every attacker `A` on the construction, with queries to
its primitive, gives an attacker `B` on the ideal object who wins almost as often. -/
def Composition : Prop :=
  ∀ (Q X Y X' Y' : Type) [Fintype Q] [DecidableEq Q]
    [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [AddCommGroup Y]
    [Fintype X'] [DecidableEq X'] [Nonempty X'] [Fintype Y'] [DecidableEq Y'] [AddCommGroup Y']
    (con : Construction X Y X' Y') (q perCall : ℕ) (ε : ℝ), con.Indifferentiable q perCall ε →
    ∀ A : Simulator Q (X × Y), ∃ B : Simulator Q (X' × Y'), B.queries ≤ A.queries * perCall ∧
    ∀ game : QueryAlgorithm (Q ⊕ (X' × Y')) Bool, game.queries * (A.queries + 1) ≤ q →
      |con.primitive.ex (fun F =>
          game.probAgainst ((A.withOracle (standardOracle F)).beside (standardOracle (con.build F))) (· = true)) -
        con.target.ex fun E =>
          game.probAgainst ((B.withOracle (standardOracle E)).beside (standardOracle E)) (· = true)| ≤ ε

/-! ## The three ideal models are equivalent

The random oracle must be able to read a round number, a key and a word. -/

/-- **Corollary 15.1.** Each of a random oracle, an ideal cipher and a random permutation can be built from each of the
others. -/
def ModelsEquivalent : Prop :=
  ∀ κ ℓ : Polynomial ℕ, (∀ᶠ n in Filter.atTop, κ.eval n + n + 4 ≤ ℓ.eval n) →
    let models := [oracleModel ℓ, cipherModel κ, permutationModel]
    ∀ A ∈ models, ∀ B ∈ models, A.Yields B

/-- A scheme that is secure in one of the three models, in a single-stage game, can be converted into a scheme that is
secure in any other. -/
def EquivalentInGames : Prop :=
  ∀ κ ℓ : Polynomial ℕ, (∀ᶠ n in Filter.atTop, κ.eval n + n + 4 ≤ ℓ.eval n) →
    let models := [oracleModel ℓ, cipherModel κ, permutationModel]
    ∀ A ∈ models, ∀ B ∈ models, ∃ build, A.Computed B build ∧ A.PreservesSecurity B build

/-! ## Running a quantum circuit on formal variables -/

/-- **Theorems 3.1 and 8.6.** A test circuit that does nothing to formal variables does almost nothing to quantum
states. If it does nothing only up to symmetries, this holds for the states that have these symmetries. Registers that
are entangled with the circuit's can be counted as part of the control register. -/
def SymbolicExecution : Prop :=
  ∀ (C W : Type) [Fintype C] [DecidableEq C] [Fintype W] [DecidableEq W] (T : TestCircuit C W) (C₀ : Set C)
    (G : Set (Symmetry C W)) (cE cU : ℝ), T.SymbolicallyTrivial C₀ G →
    1 ≤ cE → T.CostAtMost C₀ .equality cE → 1 ≤ cU → T.CostAtMost C₀ .uniformity cU →
    ∀ (n : ℕ) (ψ : Ket (C × (W → Word n))), (∀ z, z.1 ∉ C₀ → ψ z = 0) → (∀ σ ∈ G, ∀ z, ψ (σ.apply z) = ψ z) →
      ‖T.op n *ᵥ ψ - ψ‖₂ ≤ 23 * √(cE * cU) / 2 ^ (n / 4 : ℝ) * ‖ψ‖₂

/-! ## Nine Even–Mansour rounds -/

/-- **Theorem 7.7.** The single-key Even–Mansour cipher with at least nine rounds is indifferentiable from an ideal
cipher. -/
def EvenMansourIndifferentiable : Prop :=
  ∀ r ≥ 9, ∃ C : ℕ, ∀ n q : ℕ,
    (evenMansourCipher r n).Indifferentiable q (C * q ^ 6) (C * q ^ (17 / 2 : ℝ) / 2 ^ (n / 4 : ℝ))

/-- Theorem 7.7 with Proposition 7.10. The same holds with a simulator whose circuits have no T gates and are generated
in time polynomial in `n` and `q`. -/
def EvenMansourEfficient : Prop :=
  ∀ r ≥ 9, ∃ (C : ℕ) (S : ℕ × ℕ → CircuitSimulator), CircuitSimulator.Generated S ∧ ∀ n q : ℕ,
    let simulator := (S (n, q)).withOracle
    ((S (n, q)).prepare.Uses 4 ∧ (S (n, q)).call.Uses 4) ∧
    (S (n, q)).prepare.queries = 0 ∧ (S (n, q)).call.queries ≤ C * q ^ 6 ∧ (∀ E, (simulator E).IsValid) ∧
    ∀ D, D.queries ≤ q → (evenMansourCipher r n).advantage simulator D ≤ C * q ^ (17 / 2 : ℝ) / 2 ^ (n / 4 : ℝ)

end QuantumIdealCipher
