import QuantumEvenMansour.Definitions

/-! # The theorems of the paper

A block has `n` bits, so N = 2ⁿ, and there are M = `card Key` keys. Each constant `C` is absolute: it does not depend on
the block size, the number of rounds or the key schedule. -/

namespace QuantumEvenMansour
open Fintype (card)

/-! ## One key -/

/-- **The headline.** With eleven rounds and the same `n`-bit key in every round, telling the cipher from a random
permutation with an advantage above 1/3 takes Ω(2^(n/2) / n^(3/2)) superposition queries, even for an attacker who is told
the key afterwards. -/
def ElevenRounds : Prop :=
  ∃ c > (0 : ℝ), ∀ n q : ℕ, 1 ≤ n → 1 ≤ q → q ≤ c * √(2 ^ n) / √(n ^ 3) →
    AdvantageAtMost .Q2 (r := 11) (fun (K : Block n) _ => K) q (1 / 3)

/-- Five rounds are enough if the queries to the cipher itself are classical. -/
def FiveRounds : Prop :=
  ∃ c > (0 : ℝ), ∀ n q : ℕ, 1 ≤ n → 1 ≤ q → q ≤ c * √(2 ^ n) / √(n ^ 3) →
    AdvantageAtMost .Q1 (r := 5) (fun (K : Block n) _ => K) q (1 / 3)

/-- **Theorem 1.1 (A single key).** If every round key determines the key, then the advantage is O(n^(3/2) q / √M), and the
key is found with probability O(n³ q² / M). This holds from 5 rounds on in the Q1 model, from 11 in the Q2 model, and from 13
with the full codebook. -/
def SingleKey : Prop :=
  ∃ C : ℝ, ∀ (model : Model) (n r q : ℕ) (Key : Type) [Fintype Key] [Nonempty Key] (k : Key → Fin (r + 1) → Block n),
    1 ≤ n → 1 ≤ q → model.rounds 5 11 13 ≤ r → (∀ i, Function.Injective (k · i)) →
      AdvantageAtMost model k q (C * (√(n ^ 3) * q / √(card Key))) ∧
      KeyRecoveryAtMost model k q (C * (n ^ 3 * q ^ 2 / card Key))

/-- **Grover's search** with q ≤ √M queries finds the key with probability Ω(q² / M) in each model. Here the constant depends
on the number of rounds. So the bound of `SingleKey` on key recovery is tight up to the factor n³. -/
def GroverSearch : Prop :=
  ∀ r ≥ 1, ∃ c > (0 : ℝ), ∀ (model : Model) (n q : ℕ) (Key : Type) [Fintype Key] [Nonempty Key]
    (k : Key → Fin (r + 1) → Block n), (∀ i, Function.Injective (k · i)) → 1 ≤ q → q ^ 2 ≤ card Key →
      ∃ A : Attacker n r q Unit Key model, c * (q ^ 2 / card Key) ≤ keyRecovery k A

/-- With 2r√M queries it finds the key with probability above 1/3, and an attacker who compares the result with the key has
an advantage above 1/3. So the numbers of queries in `ElevenRounds` and `FiveRounds` cannot be raised beyond O(√N). -/
def GroverBreaks : Prop :=
  ∀ (model : Model) (n r q : ℕ) (Key : Type) [Fintype Key] [Nonempty Key] (k : Key → Fin (r + 1) → Block n),
    1 ≤ r → (∀ i, Function.Injective (k · i)) → 64 ≤ card Key → 2 * r * √(card Key) ≤ q →
      ¬KeyRecoveryAtMost model k q (1 / 3) ∧ ¬AdvantageAtMost model k q (1 / 3)

/-! ## Independent round keys -/

/-- **Theorem 1.2 (Independent round keys).** The advantage is at most 30 q (12 q / N)^(s/2), from 4s − 1 rounds on in the Q2
model (and so in the Q1 model), and from 4s + 1 with the full codebook. -/
def IndependentKeys : Prop :=
  ∀ (model : Model) (n r q s : ℕ) (Key : Type) [Fintype Key] [Nonempty Key] (k : Key → Fin (r + 1) → Block n),
    1 ≤ s → model.rounds (4 * s - 1) (4 * s - 1) (4 * s + 1) ≤ r → IsUniform k →
      AdvantageAtMost model k q (30 * q * √(12 * q / 2 ^ n) ^ s)

/-- So 4s − 1 rounds withstand Ω(N^(s/(s+2))) superposition queries. Here the key is the list of all the round keys. -/
def IndependentKeysExponent : Prop :=
  ∀ n r q s : ℕ, 1 ≤ s → 4 * s - 1 ≤ r → q ≤ (2 ^ n : ℝ) ^ (s / (s + 2) : ℝ) / 90 →
    AdvantageAtMost .Q2 (fun k : Fin (r + 1) → Block n => k) q (1 / 3)

/-- Eleven rounds on 128 bits withstand 2⁷² superposition queries. -/
def IndependentKeys128 : Prop :=
  AdvantageAtMost .Q2 (r := 11) (fun k : Fin 12 → Block 128 => k) (2 ^ 72) 0.31

/-! ## Two variations on the one-key theorem -/

/-- **Theorem 10.1 (Adjacent keys).** If every two adjacent round keys are independent and uniform, then the advantage is
O(q / √N), from 3, 7 and 9 rounds on. In the Q1 model the last round key also counts as adjacent to the first. -/
def AdjacentKeys : Prop :=
  ∃ C : ℝ, ∀ (model : Model) (n r q : ℕ) (Key : Type) [Fintype Key] [Nonempty Key] (k : Key → Fin (r + 1) → Block n),
    1 ≤ q → model.rounds 3 7 9 ≤ r →
    (∀ i : Fin r, IsUniform fun K => (k K i.castSucc, k K i.succ)) →
    (model = .Q1 → IsUniform fun K => (k K (Fin.last r), k K 0)) →
      AdvantageAtMost model k q (C * (q / √(2 ^ n)))

/-- **Theorem 10.2 (A single key, more rounds).** From 9, 19 and 21 rounds on, the factor n^(3/2) of `SingleKey` becomes
1 + n^(3/2) q / √N. -/
def SingleKeyMoreRounds : Prop :=
  ∃ C : ℝ, ∀ (model : Model) (n r q : ℕ) (Key : Type) [Fintype Key] [Nonempty Key] (k : Key → Fin (r + 1) → Block n),
    1 ≤ q → model.rounds 9 19 21 ≤ r → (∀ i, Function.Injective (k · i)) →
      let δ : ℝ := q / √(card Key) * (1 + √(n ^ 3) * q / √(2 ^ n))
      AdvantageAtMost model k q (C * δ) ∧ KeyRecoveryAtMost model k q (C * δ ^ 2)

/-- So with that many rounds and an `n`-bit key, any constant advantage or probability of finding the key takes
Ω(√N / n^(3/4)) queries. Grover's number of queries is optimal up to the factor n^(3/4). -/
def FullLengthKeys : Prop :=
  ∀ ε > (0 : ℝ), ∃ c > (0 : ℝ), ∀ (model : Model) (n r q : ℕ) (k : Block n → Fin (r + 1) → Block n),
    1 ≤ n → 1 ≤ q → model.rounds 9 19 21 ≤ r → (∀ i, Function.Injective (k · i)) → q ≤ c * √(2 ^ n) / √(√(n ^ 3)) →
      AdvantageAtMost model k q ε ∧ KeyRecoveryAtMost model k q ε

/-- And it is optimal up to a constant if the key is at least 3 log₂ n bits shorter than the block. -/
def ShortKeys : Prop :=
  ∃ C : ℝ, ∀ (model : Model) (n r q : ℕ) (Key : Type) [Fintype Key] [Nonempty Key] (k : Key → Fin (r + 1) → Block n),
    1 ≤ q → model.rounds 9 19 21 ≤ r → (∀ i, Function.Injective (k · i)) → n ^ 3 * card Key ≤ 2 ^ n →
      AdvantageAtMost model k q (C * (q / √(card Key))) ∧ KeyRecoveryAtMost model k q (C * (q ^ 2 / card Key))

end QuantumEvenMansour
