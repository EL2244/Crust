import QuantumLubyRackoff.Definitions

/-! # One more round makes Luby–Rackoff and Even–Mansour quantum-secure

The components act on words of `n` bits. The attacker `A` is adaptive, its time is unbounded, and it makes `A.queries`
queries in superposition. The corollary on pseudorandom round functions is in `Pseudorandom/Statements.lean`. -/

noncomputable section
namespace QuantumLubyRackoff
open Equiv Shared.Quantum
set_option synthInstance.maxSize 256 -- The attacker's registers are long products.

/-! ## The three theorems -/

/-- **Theorem 1.1.** Two Even–Mansour rounds withstand about 2^(n/3) queries in both directions. Each of the three round
keys is uniform, but they may depend on each other in any way. -/
def TwoRounds : Prop :=
  ∃ C : ℝ, ∀ (n : ℕ) (keys : Law (Fin 3 → Word n)), (∀ i, keys.map (· i) = unif (Word n)) →
    ∀ A : Attacker (Point 2 (Word n)) (Word n),
      advantage A (keys.bind evenMansourReal) evenMansourIdeal ≤ C * √(A.queries ^ 3 / 2 ^ n)

/-- **Theorem 1.1**, for an attacker who is told the key after its last query. -/
def TwoRoundsGivenKey : Prop :=
  ∃ C : ℝ, ∀ (n : ℕ) (keys : Law (Fin 3 → Word n)), (∀ i, keys.map (· i) = unif (Word n)) →
    ∀ (A : Attacker (Point 2 (Word n)) (Word n)) M, (∀ k, IsEffect (M k)) →
      advantageGivenKey A M keys evenMansourReal evenMansourIdeal ≤ C * √(A.queries ^ 3 / 2 ^ n)

def fiveRoundBound (n q : ℕ) : ℝ := 6 * (√(q ^ 3) + q) / √(2 ^ n)

/-- **Theorem 1.2.** Five Feistel rounds withstand about 2^(n/3) queries in both directions. The first and the last round
function need only be XOR-universal. -/
def FiveRounds : Prop :=
  ∀ (n : ℕ) (f₁ f₅ : Law (Word n → Word n)), XorUniversal f₁ → XorUniversal f₅ →
    ∀ A : Attacker (Bool × Block n) (Block n),
      twoWayAdvantage A (network ![f₁, random, random, random, f₅]) ≤ fiveRoundBound n A.queries

/-- **Remark 11.9.** The bound stays true for an attacker who is told the first and the last round function after its last
query. -/
def FiveRoundsGivenOuterRounds : Prop :=
  ∀ (n : ℕ) (f₁ f₅ : Law (Word n → Word n)), XorUniversal f₁ → XorUniversal f₅ →
    ∀ (A : Attacker (Bool × Block n) (Block n)) M, (∀ k, IsEffect (M k)) →
      advantageGivenKey A M (f₁.prod f₅) (fun (g₁, g₅) => (network ![.pure g₁, random, random, random, .pure g₅]).map bothWays)
        ((unif (Perm (Block n))).map bothWays) ≤ fiveRoundBound n A.queries

def fourRoundBound (n q : ℕ) : ℝ := (5.3 * √(q ^ 5) + 20 * √(q ^ 3)) / √(2 ^ n)

/-- **Theorem 1.3.** Four Feistel rounds withstand about 2^(n/5) forward queries. -/
def FourRounds : Prop :=
  ∀ (n : ℕ) (A : Attacker (Block n) (Block n)),
    forwardAdvantage A (network fun _ : Fin 4 => random) ≤ fourRoundBound n A.queries

def fourRoundFunctionBound (n q : ℕ) : ℝ := (5.3 * √(q ^ 5) + 19.4 * √(q ^ 3)) / √(2 ^ n)

/-- **Theorem 1.3**, with a uniform function in the ideal world. -/
def FourRoundsAgainstFunction : Prop :=
  ∀ (n : ℕ) (A : Attacker (Block n) (Block n)),
    advantage A ((network fun _ : Fin 4 => random).map fun π => ⇑π) (unif (Block n → Block n)) ≤
      fourRoundFunctionBound n A.queries

/-! ## Other round functions and more rounds -/

/-- **Corollary 13.2**, for five rounds. Against `q` queries, 2q-wise independent functions serve as well as uniform ones. -/
def FiveRoundsLimitedIndependence : Prop :=
  ∀ (n : ℕ) (A : Attacker (Bool × Block n) (Block n)) (f : Fin 5 → Law (Word n → Word n)),
    XorUniversal (f 0) → XorUniversal (f 4) → (∀ i ∈ [1, 2, 3], (f i).KWiseUniform (2 * A.queries)) →
      twoWayAdvantage A (network f) ≤ fiveRoundBound n A.queries

/-- **Corollary 13.2**, for four rounds. -/
def FourRoundsLimitedIndependence : Prop :=
  ∀ (n : ℕ) (A : Attacker (Block n) (Block n)) (f : Fin 4 → Law (Word n → Word n)),
    (∀ i, (f i).KWiseUniform (2 * A.queries)) →
      forwardAdvantage A (network f) ≤ fourRoundBound n A.queries ∧
      advantage A ((network f).map fun π => ⇑π) (unif (Block n → Block n)) ≤ fourRoundFunctionBound n A.queries

/-- **Corollary 13.3.** Five rounds stay secure between any two permutations that are independent of them. -/
def FiveRoundsSurrounded : Prop :=
  ∀ (n : ℕ) (f₁ f₅ : Law (Word n → Word n)), XorUniversal f₁ → XorUniversal f₅ →
    ∀ (outer : Law (Perm (Block n) × Perm (Block n))) (A : Attacker (Bool × Block n) (Block n)),
      twoWayAdvantage A (outer.bind fun (π₁, π₂) => (network ![f₁, random, random, random, f₅]).map fun π => π₂ * π * π₁) ≤
        fiveRoundBound n A.queries

/-- **Corollary 13.3.** In particular, further rounds do no harm. -/
def FiveOrMoreRounds : Prop :=
  ∀ (n r : ℕ), 5 ≤ r → ∀ A : Attacker (Bool × Block n) (Block n),
    twoWayAdvantage A (network fun _ : Fin r => random) ≤ fiveRoundBound n A.queries

/-! ## One round fewer is not enough

These are the known attacks by Simon's algorithm (Sections 2 and 4.1). Each is a distinguisher in the model of the
corresponding theorem, with at most 20 n queries and an advantage of 1 - O(2^(-n)). -/

/-- One Even–Mansour round is broken, however the keys are chosen (Kuwakado and Morii). -/
def OneRoundBroken : Prop :=
  ∀ n : ℕ, ∃ A : Attacker (Point 1 (Word n)) (Word n), A.queries ≤ 20 * n ∧
    ∀ keys : Law (Fin 2 → Word n), 1 - 1090 / 2 ^ n ≤ advantage A (keys.bind evenMansourReal) evenMansourIdeal

/-- Three Feistel rounds are broken by forward queries, whatever the round functions (Kuwakado and Morii). -/
def ThreeRoundsBroken : Prop :=
  ∀ n : ℕ, ∃ A : Attacker (Block n) (Block n), A.queries ≤ 20 * n ∧
    ∀ f : Fin 3 → Law (Word n → Word n), 1 - 1090 / 2 ^ n ≤ forwardAdvantage A (network f)

/-- Four Feistel rounds are broken by queries in both directions (Ito, Hosoyamada, Matsumoto, Sasaki and Iwata). -/
def FourRoundsBroken : Prop :=
  ∀ n : ℕ, ∃ A : Attacker (Bool × Block n) (Block n), A.queries ≤ 20 * n ∧
    ∀ f : Fin 4 → Law (Word n → Word n), 1 - 1090 / 2 ^ n ≤ twoWayAdvantage A (network f)

end QuantumLubyRackoff
