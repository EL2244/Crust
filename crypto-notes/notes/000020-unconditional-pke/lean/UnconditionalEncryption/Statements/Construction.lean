import UnconditionalEncryption.Statements
import UnconditionalEncryption.Parameters
import Shared.Probability.Fourier.Definitions

/-!
# What is proved about the paper's own scheme

These statements speak of the construction that is defined in `Puzzles`, `Construction` and `Parameters`. It rests on three
facts. Two are the first two statements below. The third is that many look-ups are expensive (Theorem 13.3), which is
`Superlinear.GuessingIsHard` and is proved in the project of the companion note 000139. The last two statements add up to Theorem 10.4.
-/

noncomputable section
namespace UnconditionalEncryption
open Complexity

/-- **No bounded polynomial of low degree predicts the key** (Theorem 12.1, which is in the dual form). Run the
puzzle protocol on a uniform table. After seeing the messages `t`, Eve picks a polynomial `A t` in the cells, with values between
-1 and 1. If its degree is below 1/256 of the number of cells, its correlation with the key is at most 1/16. The parties read only
a fraction `2⁻ʰ` of the cells, and there is such a protocol for every `h` (`Protocol.exists_isStandard`). -/
def KeyDefeatsLowDegree : Prop :=
  ∀ (P : Protocol) (h d : ℕ), P.IsStandard h → 256 * d < P.N → ∀ A : P.Transcript → P.Table → ℝ,
    (∀ t b, |A t b| ≤ 1) → (∀ t, Cube.DegreeLE (A t) d) →
    |(unif (P.Table × P.Coins)).ex fun (b, ω) => A (P.transcript b ω) b * bitSign (P.key b ω)| ≤ 1 / 16

/-- **A few look-ups are cheap** (Lemma 13.1). Fetching a fraction `1 / v⁵` of the `2 ^ v` words of a database takes a constant
number of gates for each bit of the database. -/
def FewLookupsAreCheap : Prop :=
  ∃ C : ℕ, ∀ v w q : ℕ, 1 ≤ v → q * v ^ 5 ≤ 2 ^ v →
    HasCirc (fun ((database, address) : (Str v → Str w) × (Fin q → Str v)) i => database (address i)) (C * (2 ^ v * w))

/-- The schemes `S n ℓ` compute Construction 14.3 with the parameters of Table 1. -/
def IsTheConstruction (S : ∀ _n ℓ : ℕ, Scheme ℓ) : Prop := ∃ c₀, ForLargeRatios fun n ℓ => (S n ℓ).IsStandard c₀ n

/-- **The construction is small** (Lemma 14.4). One machine writes down circuits for it in polynomial time. Their size is at most
`n`, and they never err. As Section 6 remarks, the size is also linear in the length of the public key. -/
def ConstructionIsSmall : Prop :=
  ∃ S, IsTheConstruction S ∧ (PolyTime fun a : ℕ × ℕ => S a.1 a.2) ∧
    ∃ C, ForLargeRatios fun n ℓ => (S n ℓ).size ≤ n ∧ (S n ℓ).size ≤ C * (S n ℓ).pkLength ∧ (S n ℓ).PerfectlyCorrect

/-- **The construction is secure** (Section 14), however the choices that it leaves open are made. -/
def ConstructionIsSecure : Prop :=
  ∃ c > (0 : ℝ), ∀ S, IsTheConstruction S → ∀ arity, ForLargeRatios fun n ℓ =>
    (S n ℓ).Secure ((n / ℓ) ^ c * n) (1 / 2 ^ ℓ) ∧ (S n ℓ).QuantumSecure arity ((n / ℓ) ^ c * n) (1 / 2 ^ ℓ)

end UnconditionalEncryption
