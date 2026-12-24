import RingLPN.Definitions

/-!
# Search to decision for low-noise ring-LPN: the statements

Each reduction is one polynomial-time algorithm that tosses only fair coins. It is chosen before the prime, the error rates
and the distinguisher, and it uses the distinguisher only as an oracle.

The paper's "for all sufficiently large primes `n`" is written `∀ᶠ n : Nat.Primes in cofinite`: for all but finitely many.
-/

noncomputable section
namespace RingLPN
open Asymptotics Complexity Cryptography Filter OracleProgram

/-! ## Errors of a given expected weight -/

/-- The common form of Theorems 1.1 and 7.1. There is a polynomial-time oracle algorithm `W` such that the following holds
for all large primes `n`. Let `least n ≤ w ≤ most n`, and let `D` have advantage at least `ℓ / n ^ c` on `ℓ` samples with
errors of expected weight `w`. Then `W` with the oracle `D` recovers the secret from `count n ℓ` samples with `loss n` times
fewer errors, or fewer still.

The algorithm is told `n` and `ℓ`. It does not need to be told the error rates. -/
def SearchToDecision (c : ℕ) (least most loss : ℕ → ℝ) (count : ℕ → ℕ → ℕ) : Prop :=
  ∃ W : ∀ p : Nat.Primes × ℕ, OracleProgram (Samples p.1 (count p.1 p.2)) (Samples p.1 p.2) (R p.1),
    IsEfficient W ∧ ∀ᶠ n : Nat.Primes in cofinite, ∀ (ℓ : ℕ) (w v : ℝ) (D : Distinguisher n ℓ),
      1 ≤ ℓ → least n ≤ w → w ≤ most n → 0 ≤ v → v ≤ w / loss n →
      ℓ / (n : ℝ) ^ c ≤ decisionAdvantage D (expectedWeight n w) →
      Recovers ((W (n, ℓ)).run D) (expectedWeight n v) (3 / 4)

/-- **Theorem 1.1(a).** Up to `O(√n)` errors, a distinguisher yields a solver for polynomially many samples with `log n`
times fewer errors. -/
def LogarithmicLoss : Prop := ∀ c : ℕ, ∃ k : ℕ,
  SearchToDecision c (least := fun n => lg n ^ 2) (most := fun n => c * √n) (loss := lg) (count := fun n _ => n ^ k)

/-- **Theorem 1.1(b).** At smaller powers of `n`, the loss is a constant factor. -/
def ConstantLoss : Prop := ∀ (c : ℕ) (η : ℝ), 0 < η → ∃ k : ℕ,
  SearchToDecision c (least := fun n => lg n ^ 2) (most := fun n => (n : ℝ) ^ (1 / 2 - η : ℝ))
    (loss := fun _ => 2 + ⌈(c + 2) / η⌉₊) (count := fun n _ => n ^ k)

/-- **Remark 6.2.** The range of Theorem 1.1(a) extends a little above `√n`. -/
def WiderRange : Prop := ∀ c : ℕ, ∃ k : ℕ,
  SearchToDecision c (least := fun n => lg n ^ 2) (most := fun n => c * √n * lg n ^ (3 / 2 : ℝ)) (loss := lg)
    (count := fun n _ => n ^ k)

/-- **Theorem 7.1.** The solver needs only a constant times as many samples as the distinguisher. -/
def FewSamples : Prop := ∀ c : ℕ, ∃ C : ℕ, 0 < C ∧
  SearchToDecision c (least := fun n => lg n ^ 3) (most := fun n => c * √n) (loss := fun n => C * lg n)
    (count := fun _ ℓ => (4 * c + 11) * ℓ + 8)

/-! ## What follows for hardness -/

/-- **Section 9.** For `log² n ≤ w = O(√n)`, decision is hard if search with `log n` times fewer errors is. -/
def DecisionFromSearch : Prop := ∀ (N : Set Nat.Primes) (w : ℕ → ℝ),
  (∀ᶠ n in atTop, lg n ^ 2 ≤ w n) → (w =O[atTop] fun n => √n) →
    SearchHard N (fun n => w n / lg n) → DecisionHard N w

/-- **Section 9**, from Theorem 1.1(b). At smaller powers of `n`, the factor `log n` can be replaced by any function that tends
to infinity, however slowly. -/
def SlowLoss : Prop := ∀ (N : Set Nat.Primes) (w g : ℕ → ℝ) (η : ℝ), 0 < η →
  (∀ᶠ n in atTop, lg n ^ 2 ≤ w n ∧ w n ≤ (n : ℝ) ^ (1 / 2 - η : ℝ)) → Tendsto g atTop atTop →
    SearchHard N (fun n => w n / g n) → DecisionHard N w

/-- `w` is `Θ(n ^ κ)`, and is nonnegative for large `n`. -/
def HasOrder (w : ℕ → ℝ) (κ : ℝ) : Prop := (w =Θ[atTop] fun n => (n : ℝ) ^ κ) ∧ ∀ᶠ n in atTop, 0 ≤ w n

/-- **The corollary of Theorem 1.1(b).** For `0 < κ < 1 / 2`, search is hard for all `w = Θ(n ^ κ)` if and only if decision
is. Here `w` may range over all such functions, over those that can be computed in polynomial time, or over any other class
`𝒲` of them in which the constant factor can be made as small as one likes. -/
def SearchIffDecision : Prop := ∀ (N : Set Nat.Primes) (κ : ℝ) (𝒲 : Set (ℕ → ℝ)), 0 < κ → κ < 1 / 2 →
  (∀ w ∈ 𝒲, HasOrder w κ) → (∀ w ∈ 𝒲, ∀ K : ℕ, 0 < K → ∃ v ∈ 𝒲, ∀ᶠ n in atTop, v n ≤ w n / K) →
    ((∀ w ∈ 𝒲, SearchHard N w) ↔ ∀ w ∈ 𝒲, DecisionHard N w)

/-! ## Errors of exact weight, and HQC -/

/-- **Theorem 8.1.** A distinguisher for a constant number `ℓ` of samples modulo `Φ` with exactly `w` errors yields a solver
for a constant number `M` of samples with exactly `v ≤ w / (C log n)` errors. The algorithm is told `n`, `w` and `v`. -/
def ExactWeight : Prop := ∀ c ℓ : ℕ, ∃ C M : ℕ, 0 < C ∧
  ∃ W : ∀ p : Nat.Primes × ℕ × ℕ, OracleProgram (Samples p.1 M) (Samples p.1 ℓ) (R p.1),
    IsEfficient W ∧ ∀ᶠ n : Nat.Primes in cofinite, ∀ (w v : ℕ) (D : Distinguisher n ℓ),
      lg n ^ 4 ≤ w → w ≤ c * √n → v ≤ w / (C * lg n) →
      1 / (n : ℝ) ^ c ≤ advantageModΦ D (exactWeight n w) →
      RecoversModΦ ((W (n, w, v)).run D) (exactWeight n v) (2 / 3)

/-- **Remark 9.1.** A distinguisher for secrets that are distributed like the errors yields one for uniform secrets, with
one more sample and a quarter of the advantage. -/
def SparseSecrets : Prop :=
  ∃ W : ∀ p : Nat.Primes × ℕ, OracleProgram (Samples p.1 (p.2 + 1)) (Samples p.1 p.2) F2,
    IsEfficient W ∧ ∀ (n : Nat.Primes) (ℓ : ℕ) (ψ : Law (R n)) (D : Distinguisher n ℓ), 2 < (n : ℕ) →
      normalAdvantage D ψ / 4 ≤ decisionAdvantage ((W (n, ℓ)).run D) ψ

/-- `SearchToDecision` for a distinguisher whose secret is distributed like the errors. -/
def SearchToNormalForm (c : ℕ) (least most loss : ℕ → ℝ) (count : ℕ → ℕ → ℕ) : Prop :=
  ∃ W : ∀ p : Nat.Primes × ℕ, OracleProgram (Samples p.1 (count p.1 p.2)) (Samples p.1 p.2) (R p.1),
    IsEfficient W ∧ ∀ᶠ n : Nat.Primes in cofinite, ∀ (ℓ : ℕ) (w v : ℝ) (D : Distinguisher n ℓ),
      1 ≤ ℓ → least n ≤ w → w ≤ most n → 0 ≤ v → v ≤ w / loss n →
      ℓ / (n : ℝ) ^ c ≤ normalAdvantage D (expectedWeight n w) →
      Recovers ((W (n, ℓ)).run D) (expectedWeight n v) (3 / 4)

/-- **Remark 9.1.** Theorems 1.1(a), 1.1(b) and 7.1 hold for the normal form, with `c + 1` and `ℓ + 1` in their constants. -/
def NormalFormReductions : Prop := ∀ c : ℕ,
  (∃ k : ℕ, SearchToNormalForm c (fun n => lg n ^ 2) (fun n => c * √n) lg fun n _ => n ^ k) ∧
  (∀ η : ℝ, 0 < η → ∃ k : ℕ, SearchToNormalForm c (fun n => lg n ^ 2) (fun n => (n : ℝ) ^ (1 / 2 - η : ℝ))
    (fun _ => 2 + ⌈(c + 3) / η⌉₊) fun n _ => n ^ k) ∧
  ∃ C : ℕ, 0 < C ∧ SearchToNormalForm c (fun n => lg n ^ 3) (fun n => c * √n) (fun n => C * lg n)
    fun _ ℓ => (4 * (c + 1) + 11) * (ℓ + 1) + 8

/-- **Section 9.** Theorem 8.1 holds for decision problems of HQC's form: a sparse secret, exact weights and prescribed
parities `β`. The two problems of HQC have `ℓ = 1` and `ℓ = 2`. -/
def HQCForm : Prop := ∀ c ℓ : ℕ, ∃ C M : ℕ, 0 < C ∧
  ∃ W : ∀ p : Nat.Primes × ℕ × ℕ × (Fin ℓ → F2), OracleProgram (Samples p.1 M) (Samples p.1 ℓ) (R p.1),
    IsEfficient W ∧ ∀ᶠ n : Nat.Primes in cofinite, ∀ (w v : ℕ) (β : Fin ℓ → F2) (D : Distinguisher n ℓ),
      lg n ^ 4 ≤ w → w ≤ c * √n → v ≤ w / (C * lg n) →
      1 / (n : ℝ) ^ c ≤ advantage D (hqcSamples n w β) (hqcPairs n w β) →
      RecoversModΦ ((W (n, w, v, β)).run D) (exactWeight n v) (2 / 3)

/-- **Section 9.** In HQC's second problem one sample is truncated, and is compared with uniform bits. A distinguisher for
that problem is a special case of those in `HQCForm`, with the same advantage. -/
def Truncation : Prop :=
  ∀ (n : Nat.Primes) (t w : ℕ) (β : Fin 2 → F2) (D : (R n × R n) × R n × Str t → Law F2), t < n →
    advantage D ((hqcSamples n w β).map (truncate t)) (hqcTruncatedPairs n w t β) =
      advantage (fun S => D (truncate t S)) (hqcSamples n w β) (hqcPairs n w β)

/-- **Section 9.** The decision problems of HQC's form are hard if search with exact weights is hard for all values of the
constants: for each `C` and each constant number `M` of samples, at some weight `v ≤ w / (C log n)`. -/
def HQCFromSearch : Prop := ∀ (N : Set Nat.Primes) (w : ℕ → ℕ), PolyTime w →
  (∀ᶠ n in atTop, lg n ^ 4 ≤ w n) → ((fun n => (w n : ℝ)) =O[atTop] fun n => √n) →
  (∀ C M : ℕ, 0 < C → ∃ v : ℕ → ℕ, PolyTime v ∧ (∀ᶠ n in atTop, v n ≤ w n / (C * lg n)) ∧ ExactSearchHard N M v) →
    ∀ (ℓ : ℕ) (β : ℕ → Fin ℓ → F2), HQCHard N w β

end RingLPN
