import RandomFrege.Definitions
import Shared.ProofSystems.FregeComplete
/-!
# Random CNFs of logarithmic width are hard for bounded-depth Frege

A Frege system is any finite list of sound rules, and refutations are dag-like. `RandomCNF.prob n k m P` is the
probability that `m` independent clauses, each uniform among the clauses on `k` distinct variables out of `n`, have the
property `P`.
-/
namespace RandomFrege
open ProofSystems ProofSystems.Frege Filter Topology Real

/-- **Theorem 1.1.** Let `k = Θ(log n)` and `2ᵏ n ≤ m ≤ 2ᵏ n logᶜ n`. With probability `1 - o(1)`, a random `k`-CNF with
`n` variables and `m` clauses is unsatisfiable, and has no refutation of depth `d` and size at most `nᵃ`. -/
def RandomCNFsAreHard : Prop :=
  ∀ (F : System) (a c d : ℕ) (k m : ℕ → ℕ),
    (fun n => (k n : ℝ)) =Θ[atTop] (fun n => logb 2 n) →
    (∀ᶠ n in atTop, 2 ^ k n * n ≤ m n ∧ (m n : ℝ) ≤ 2 ^ k n * n * logb 2 n ^ c) →
    Tendsto (fun n => RandomCNF.prob n (k n) (m n) fun Φ =>
      ¬ Φ.Satisfiable ∧ ∀ lines, RefutesInDepth F d (overNat Φ) lines → n ^ a < proofSize lines) atTop (𝓝 1)

/-- **The example on the front page:** `n²` random clauses of width `⌊log n⌋`. -/
def QuadraticallyManyClausesAreHard : Prop :=
  ∀ (F : System) (a d : ℕ),
    Tendsto (fun n => RandomCNF.prob n (Nat.log 2 n) (n ^ 2) fun Φ =>
      ¬ Φ.Satisfiable ∧ ∀ lines, RefutesInDepth F d (overNat Φ) lines → n ^ a < proofSize lines) atTop (𝓝 1)

/-- **Theorem 1.2.** For large `n`, let `Φ` be a CNF of width `k ≥ ε log n` in `n` variables that satisfies (Overlap)
and (Degree). Then every refutation of depth `d` has more than `nᵃ` distinct subformulas, and in particular size more
than `nᵃ`. -/
def SparseCNFsAreHard : Prop :=
  ∀ (F : System) (ε : ℝ) (a c d q : ℕ), 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ k : ℕ, ε * logb 2 n ≤ k →
    ∀ Φ : CNF ℕ, Φ.vars.card ≤ n → Width Φ k → Overlap Φ q → Degree Φ (2 ^ k * logb 2 n ^ c) →
      ∀ lines, RefutesInDepth F d Φ lines → n ^ a < distinctSubformulas lines ∧ n ^ a < proofSize lines

/-! ## Two tests of the definitions -/

/-- The lower bound is about refutations that exist. In a complete Frege system, some CNFs of width `⌊log n⌋` satisfy
all the hypotheses of Theorem 1.2 and do have a refutation of constant depth. -/
def HypothesesCanBeMet : Prop :=
  ∀ (F : System) (basis : List Connective), F.Complete basis → .const false ∈ basis → ∃ c d q : ℕ, ∀ᶠ n : ℕ in atTop,
    ∃ Φ : CNF ℕ, Φ.vars.card ≤ n ∧ Width Φ (Nat.log 2 n) ∧ Overlap Φ q ∧ Degree Φ (2 ^ Nat.log 2 n * logb 2 n ^ c) ∧
      ∃ lines, RefutesInDepth F d Φ lines

/-- Short refutations exist too. Without (Overlap), Theorem 1.2 fails in every complete Frege system. -/
def OverlapIsNeeded : Prop :=
  ∀ (F : System) (basis : List Connective), F.Complete basis → .const false ∈ basis → ∃ a d : ℕ, ∀ᶠ n : ℕ in atTop,
    ∃ Φ : CNF ℕ, Φ.vars.card ≤ n ∧ Width Φ (Nat.log 2 n) ∧ Degree Φ (2 ^ Nat.log 2 n) ∧
      ∃ lines, RefutesInDepth F d Φ lines ∧ proofSize lines ≤ n ^ a

end RandomFrege
