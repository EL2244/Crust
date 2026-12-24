import OneInstance.Definitions.Challenges
import OneInstance.Definitions.Quantum

/-!
# What is proved

Each result is one named proposition, and `OneInstance.Main` proves them all. The numbers are those of the paper.
-/

namespace OneInstance
open Complexity Cryptography Matrix

/-! ## The claims of the introduction -/

/-- **One instance looks like many.** An eavesdropper who recovers the message with probability `p ≥ 2⁻²⁴⁰` can be used to
solve one LWE instance, with 2896 unknowns and 3112 samples, half of the time. The solver runs her at most `2³⁵ / p` times,
and its own gates number at most `2⁴⁸` times that. All that it knows about her is `p` and a number `i`, which says at which
of the 32 steps of the hybrid argument her chance drops. -/
def EavesdropperSolvesLWE : Prop :=
  ∀ p : ℝ, 1 / 2 ^ 240 ≤ p → p ≤ 1 →
    ∃ (solver : Fin 32 → set₁.Eavesdropper 1 → set₁.Solver) (runs : ℕ),
      runs ≤ 2 ^ 35 / p ∧ (∀ i, BlackBox (solver i) runs (runs * 2 ^ 48)) ∧
      ∀ E, p ≤ set₁.finds E → ∃ i, 1 / 2 ≤ set₁.solves (solver i E)

/-- If that instance is hard at a cost of `2¹⁷⁸` gates, then no eavesdropper outperforms key search on AES-128, which costs
`2¹⁴³`. The reduction's own work counts as part of her cost. -/
def NoBetterThanKeySearch : Prop :=
  set₁.Hard programs (2 ^ 178) →
    ∀ (E : set₁.Eavesdropper 1) (T : ℕ), programs.Computes E T → set₁.finds E ≤ (T + 2 ^ 48) / 2 ^ 143

/-! ## The theorem, the corollary and the hybrid argument

Each is first written for a class `𝒜` of algorithms, in which both the attacker and the assumption are measured. -/

/-- If LWE is hard at cost `W`, then every test of cost `T` has `√p₁ ≤ √p₀ + √(Λ (T + G) / W)`. -/
def SearchToDecisionFor (𝒜 : Algorithms) : Prop :=
  ∀ P ∈ sets, ∀ W, 0 < W → W ≤ P.Wmax → P.Hard 𝒜 W →
    ∀ (D : P.Test) (T : ℕ), 𝒜.Computes D T → √(P.p₁ D) ≤ √(P.p₀ D) + √(P.Λ * (T + P.G) / W)

/-- If LWE is hard at cost `W`, this bounds the chance that an eavesdropper of cost `T` finds the message in `N` guesses. -/
def FindingTheMessageFor (𝒜 : Algorithms) : Prop :=
  ∀ P ∈ sets, ∀ W, 0 < W → W ≤ P.Wmax → P.Hard 𝒜 W →
    ∀ (N : ℕ) (E : P.Eavesdropper N) (T : ℕ), 𝒜.Computes E T →
      √(P.finds E) ≤ √P.ρ ^ P.ℓ * (√(N / 2 ^ P.m) + P.ℓ * √(P.Λ * (T + 2 * P.m * N + 2 * P.G) / W))

/-- Let LWE be hard at cost `W`. For each of `J` challenges `c`, let the event `F c` have probability at most `p` when the
key and that challenge are uniform. If the tests for these events and for their union cost at most `T`, this bounds the
probability of the union in the real experiment. -/
def HybridArgumentFor (𝒜 : Algorithms) : Prop :=
  ∀ P ∈ sets, ∀ W, 0 < W → W ≤ P.Wmax → P.Hard 𝒜 W →
    ∀ (J : ℕ) (O : Type) (X : P.Experiment J O) (F : Fin J → O → Prop) (p : ℝ) (T : ℕ),
      (∀ c, (P.uniformAt X c).pr (F c) ≤ p) →
      (∀ i, 𝒜.Computes (P.keyTest X (fun o => ∃ c, F c o) i) T) →
      (∀ c j, 𝒜.Computes (P.challengeTest X (F c) c j) T) →
      √((P.real X).pr fun o => ∃ c, F c o) ≤ √P.ρ ^ P.ℓ * (√(J * p) + (P.ℓA + ℓB * √J) * √(P.Λ * (T + P.G) / W))

/-- **Theorem 3.3 (search to decision).** -/
def SearchToDecision : Prop := SearchToDecisionFor programs

/-- **Corollary 4.2 (finding the message).** -/
def FindingTheMessage : Prop := FindingTheMessageFor programs

/-- **Lemma 7.2 (hybrid argument).** -/
def HybridArgument : Prop := HybridArgumentFor programs

/-- The loss `ρ^ℓ ℓ² Λ` in the corollary is at most 34.86, 32.27 and 34.26 bits. -/
def Loss : Prop :=
  let loss (P : Parameters) := P.ρ ^ P.ℓ * P.ℓ ^ 2 * P.Λ
  loss set₁ ≤ 2 ^ (34.86 : ℝ) ∧ loss set₂ ≤ 2 ^ (32.27 : ℝ) ∧ loss set₃ ≤ 2 ^ (34.26 : ℝ)

/-- For every key and every message, decryption fails with probability below `2⁻²⁰²`. -/
def DecryptionSucceeds : Prop :=
  ∀ P ∈ sets, ∀ keys ∈ P.scheme.gen.support, ∀ μ, P.scheme.error keys μ < 1 / 2 ^ 202

/-! ## The test is only a black box (Remark 6.3) -/

/-- For each gap `δ` that is not too small there is one solver, which succeeds half of the time with any test that has
`√p₁ - √p₀ ≥ δ`. It makes at most `Λ / δ² - 2` runs, and uses `G` gates for each and `2G` at the start. -/
def TestSolvesLWE : Prop :=
  ∀ P ∈ sets, ∀ δ : ℝ, 0 < δ → δ ≤ 1 → P.Λ / δ ^ 2 ≤ P.Wmax / P.G →
    ∃ (solver : P.Test → P.Solver) (runs : ℕ),
      runs + 2 ≤ P.Λ / δ ^ 2 ∧ BlackBox solver runs ((runs + 2) * P.G) ∧
      ∀ D, √(P.p₀ D) + δ ≤ √(P.p₁ D) → 1 / 2 ≤ P.solves (solver D)

/-- So the three results hold for every class of algorithms whose costs add. Circuits, programs and quantum programs are
such classes (see the folder `Cost`). -/
def AnyAlgorithms : Prop :=
  ∀ 𝒜 : Algorithms, 𝒜.CostsAdd → SearchToDecisionFor 𝒜 ∧ FindingTheMessageFor 𝒜 ∧ HybridArgumentFor 𝒜

/-- In particular they hold for quantum attackers, if the assumption does. The gates may be `standardGates`, or all unitaries
on two qubits, or any other set, at any price. -/
def QuantumAttackers : Prop :=
  ∀ gates price, let 𝒜 := quantumPrograms gates price
    SearchToDecisionFor 𝒜 ∧ FindingTheMessageFor 𝒜 ∧ HybridArgumentFor 𝒜

/-- The limit `Wmax` bounds the number of trials and not the cost of each (the remark after Theorem 3.3). For every `W`, the
three results hold for those attackers whose relative cost is at least `G / Wmax`. -/
def LargerCosts : Prop :=
  ∀ 𝒜 : Algorithms, 𝒜.CostsAdd → ∀ P ∈ sets, ∀ W, 0 < W → P.Hard 𝒜 W →
    (∀ (D : P.Test) (T : ℕ), 𝒜.Computes D T → W * P.G ≤ P.Wmax * (T + P.G) →
      √(P.p₁ D) ≤ √(P.p₀ D) + √(P.Λ * (T + P.G) / W)) ∧
    (∀ (N : ℕ) (E : P.Eavesdropper N) (T : ℕ), 𝒜.Computes E T → W * P.G ≤ P.Wmax * (T + 2 * P.m * N + 2 * P.G) →
      √(P.finds E) ≤ √P.ρ ^ P.ℓ * (√(N / 2 ^ P.m) + P.ℓ * √(P.Λ * (T + 2 * P.m * N + 2 * P.G) / W))) ∧
    (∀ (J : ℕ) (O : Type) (X : P.Experiment J O) (F : Fin J → O → Prop) (p : ℝ) (T : ℕ),
      (∀ c, (P.uniformAt X c).pr (F c) ≤ p) →
      (∀ i, 𝒜.Computes (P.keyTest X (fun o => ∃ c, F c o) i) T) →
      (∀ c j, 𝒜.Computes (P.challengeTest X (F c) c j) T) → W * P.G ≤ P.Wmax * (T + P.G) →
      √((P.real X).pr fun o => ∃ c, F c o) ≤ √P.ρ ^ P.ℓ * (√(J * p) + (P.ℓA + ℓB * √J) * √(P.Λ * (T + P.G) / W)))

/-! ## Three lemmas -/

/-- **Lemma 6.1 (spare rows),** over any finite field. The matrix `H₂` holds the spare rows. -/
def SpareRows : Prop :=
  ∀ (F rows spare columns : Type) [Field F] [Fintype F] [Fintype rows] [Fintype spare] [Fintype columns]
    (ψ : Matrix rows columns F → ℝ),
    ((unif (Matrix rows columns F)).ex fun H₁ => (unif (Matrix spare columns F)).ex fun H₂ =>
      (((unif (Matrix rows spare F)).ex fun B => ψ (H₁ + B * H₂)) - (unif _).ex ψ) ^ 2)
    ≤ (unif _).variance ψ / Fintype.card F ^ Fintype.card spare

/-- **Lemma 6.2 (comparing two counts).** -/
def ComparingCounts : Prop :=
  ∀ (R : ℕ) (a₁ a₀ : ℝ), 0 ≤ a₀ → a₀ < a₁ → a₁ ≤ 1 →
    (((binomial R a₁).prod (binomial R a₀)).pr fun (N₁, N₀) => N₁ ≤ N₀) ≤ Real.exp (-R * (√a₁ - √a₀) ^ 2)

/-- **Lemma 7.1 (the sampler).** Sample outputs a secret vector, each with probability at most `ρ / |Ω|`. -/
def Sampler : Prop :=
  (∀ P ∈ sets, ∀ e ∈ P.sample.support, e ∈ P.Ω ∧ P.sample.mass e ≤ P.ρ / Nat.card P.Ω) ∧
  set₁.ρ ^ set₁.ℓ ≤ 2 ^ (0.82 : ℝ) ∧ set₂.ρ ^ set₂.ℓ ≤ 2 ^ (1.63 : ℝ) ∧ set₃.ρ ^ set₃.ℓ ≤ 2 ^ (2.89 : ℝ)

end OneInstance
