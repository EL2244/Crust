import NikeParties.Definitions

/-! # The results of the paper -/

namespace NikeParties

open Complexity MeasureTheory
open scoped ProbabilityTheory
open Cryptography (Negligible Agrees)

/-- Relative to `O`, and in each of the three models, there is a plain key exchange for `k` parties, and there is none
for `k + 1`, even with a reference string and a negligible error. -/
def Separates (O : Oracle) (k : ℕ) [NeZero k] : Prop :=
  ∀ M, (∃ P : ℕ → Protocol k Word, Plain P ∧ IsNIKE O M P) ∧ ¬NIKEExists O M (k + 1)

/-- **Theorem 1.1.** For every `k ≥ 1`, some oracle separates `k` parties from `k + 1`. -/
def Separation : Prop := ∀ (k : ℕ) [NeZero k], ∃ O, Separates O k

/-- **The title.** No black-box construction adds a party. -/
def NoBlackBoxConstruction : Prop := ∀ (M : Model) (k : ℕ) [NeZero k], ¬BlackBoxConstruction M k (k + 1)

/-- **Theorem 5.3.** The oracle can be chosen so that, against any protocol with `d` parties too many, an efficient
eavesdropper succeeds with probability about `(ρ / s) ^ (k / d)`. -/
def GeneralBound : Prop :=
  ∀ (k : ℕ) [NeZero k], ∃ O, Separates O k ∧
    ∀ M (d : ℕ), 1 ≤ d → d ≤ k → EavesdroppingBound O M (k + d) d (k / d : ℝ)

/-- **Theorem 6.1.** Let a protocol for `k + d` parties, with list size `s` and agreement probability `ρ`, make `N`
queries to the ideal key exchange for `k`. Then an eavesdropper with `O((kN / γ) ^ 3)` queries names one of the first
`d` parties and succeeds with probability at least `(ρ / s) ^ (k / d) - γ`. Both probabilities include the choice of the
oracle, which is conditioned on having the values listed in `fixed`. Everyone knows those values. -/
def QueryAttack : Prop :=
  ∃ C : ℝ, ∀ (k d s N : ℕ) (γ : ℝ) (fixed : List (Point × Word)) (P : OracleProtocol (k + d)),
    1 ≤ d → d ≤ k → 1 ≤ N → 0 < γ → γ ≤ 1 → idealTable k {T | Agrees T fixed} ≠ 0 →
    P.AsksAtMost N → (∀ T, (P.withTable T).HasListSize s) →
    ∃ (j : Fin (k + d)) (Eve : Transcript (k + d) → Alg Word) (q : ℕ),
      j < d ∧ (∀ τ, (Eve τ).AtMost q) ∧ q ≤ C * (k * N / γ) ^ 3 ∧
      let Ω := (idealTable k)[|{T | Agrees T fixed}]
      let ρ := ∫ T, (P.withTable T).agreement ∂Ω
      (ρ / s) ^ (k / d : ℝ) - γ ≤ ∫ T, (P.withTable T).success (fun τ => .pure (j, (Eve τ).run T.answer)) ∂Ω

/-- **Section 7.** The oracle of Theorems 1.1 and 5.3 is the obvious one: almost every ideal key exchange for `k`
parties will do, together with any language that is complete for PSPACE. -/
def AlmostEveryOracle : Prop :=
  ∀ (k : ℕ) [NeZero k] (H : Oracle), CompleteFor PSPACE {w | H w} → ∀ᵐ T ∂idealTable k,
    Separates (world T H) k ∧ ∀ M (d : ℕ), 1 ≤ d → d ≤ k → EavesdroppingBound (world T H) M (k + d) d (k / d : ℝ)

/-- **Remark 7.4.** An additional random oracle does not help to add a party. An oracle and a protocol for `k` parties
can be fixed first, and then Theorems 1.1 and 5.3 hold for almost every choice of the random oracle. -/
def SeparationWithRandomOracle : Prop :=
  ∀ (k : ℕ) [NeZero k], ∃ (O : Oracle) (P : ℕ → Protocol k Word), Plain P ∧ Protocol.IsEfficient O .uniform P ∧
    ∀ᵐ R ∂randomOracle, ∀ M, IsNIKE (O.join R) M P ∧ ¬NIKEExists (O.join R) M (k + 1) ∧
      ∀ d : ℕ, 1 ≤ d → d ≤ k → EavesdroppingBound (O.join R) M (k + d) d (k / d : ℝ)

/-- **Remark 7.4.** No black-box construction adds a party, even with a random oracle. -/
def NoBlackBoxConstructionWithRandomOracle : Prop :=
  ∀ (M : Model) (k : ℕ) [NeZero k], ¬BlackBoxConstructionWithRandomOracle M k (k + 1)

/-- **Remark 7.5.** The key exchange for `k` parties stays secure when keys are used again. -/
def SeparationWithReuse : Prop :=
  ∀ (k : ℕ) [NeZero k], ∃ O, ∀ M,
    (∃ P : ℕ → Protocol k Word, Plain P ∧ IsNIKE O M P ∧ IsReusable O M P) ∧ ¬NIKEExists O M (k + 1)

/-- **Remark 7.5.** No black-box construction adds a party, even if it relies on that security. -/
def NoBlackBoxConstructionFromReusable : Prop :=
  ∀ (M : Model) (k : ℕ) [NeZero k], ¬BlackBoxConstructionFromReusable M k (k + 1)

/-- **Proposition 8.1.** Relative to any oracle, key exchange for `k` parties gives protocols for `k + d` that meet the
bound. The list size is `q ^ (d - r)`. Up to negligible terms, the agreement probability is `q ^ (-r)` and no efficient
eavesdropper does better than `q ^ (-k)`. The power of two `q` is computed in unary, so it is at most polynomial. With
`r = d`, each party outputs a single key. -/
def Tightness : Prop :=
  ∀ (O : Oracle) (M : Model) (k d r : ℕ) [NeZero k] (q : ℕ → ℕ), 1 ≤ d → d ≤ k → r ≤ d →
    PolyTime q → (∀ n, ∃ l, q n = 2 ^ (l + 1)) → (d = 1 ∨ ∀ n, k + d ≤ q n) → NIKEExists O M k →
    ∃ P : ℕ → Protocol (k + d) (List Word),
      Protocol.IsEfficient O M.parties P ∧ (∀ n, (P n).HasListSize (q n ^ (d - r))) ∧
      (Negligible fun n => (P n).agreement - 1 / (q n : ℝ) ^ r) ∧
      ∀ E, PPT O M.attackers E → ∃ ε, Negligible ε ∧ ∀ n, (P n).success (E n) ≤ 1 / (q n : ℝ) ^ k + ε n

/-- **The exponent `k / d` is the best possible.** Wherever key exchange for `k` parties exists, Theorem 5.3 fails with
any smaller exponent, even if the eavesdropper may name any party. It fails by a constant, for a protocol in which each
party outputs a single key. -/
def ExponentOptimal : Prop :=
  ∀ (O : Oracle) (M : Model) (k d : ℕ) [NeZero k] (e : ℝ), 1 ≤ d → d ≤ k → e < (k / d : ℝ) → NIKEExists O M k →
    ¬EavesdroppingBound O M (k + d) (k + d) e ∧
    ∃ (P : ℕ → Protocol (k + d) (List Word)) (δ : ℝ), 0 < δ ∧ Protocol.IsEfficient O M.parties P ∧
      (∀ n, (P n).HasListSize 1) ∧
      ∀ E, PPT O M.attackers E → ∀ᶠ n in Filter.atTop, (P n).success (E n) ≤ (P n).agreement ^ e - δ

/-- **Sections 2 and 4.** Each pair among Alice, Bob and Carol shares an independent secret, and each party computes a
key from its two secrets, the messages being held fixed. If the three agree with probability `ρ`, then a Bob whose
secrets are made up outputs the real Alice's key with probability at least `ρ ^ 2`. -/
def Triangle : Prop :=
  ∀ (W K : Type) (AB AC BC : Law W) (alice bob carol : W → W → K),
    let secrets := AB.prod (AC.prod BC)
    (secrets.pr fun (ab, ac, bc) => alice ab ac = bob ab bc ∧ alice ab ac = carol ac bc) ^ 2 ≤
      (secrets.prod secrets).pr fun ((ab, ac, _), (ab', _, bc')) => bob ab' bc' = alice ab ac

end NikeParties
