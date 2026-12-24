import RedrawFloors.MainStatements
import RedrawFloors.ChainFixedStatement
/-! # Statements: chain trees at every large security level n, against parts (c) to (e) -/
open Real
noncomputable section
namespace PlainSigFloors

/-- Level lam for every number of signatures up to qs, against all three classes of forgers. -/
def Scheme.Levels {X Y M R0 R SK PK S : Type} [Fintype X] [Fintype Y] [Fintype M] [Nonempty M]
    [Fintype R0] [Fintype R] (sc : Scheme X Y M R0 R SK PK S) (lam : ℝ) (qs : ℕ) : Prop :=
  ∀ N ≤ qs, sc.LevelT lam N ∧ sc.LevelR lam N ∧ sc.Level lam N

/-- Level lam for qs signatures in the game with early redraws. -/
def Scheme.LevelAny {X Y M R0 R SK PK S : Type} [Fintype X] [Fintype Y] [Fintype M] [Nonempty M]
    [Fintype R0] [Fintype R] (sc : Scheme X Y M R0 R SK PK S) (lam : ℝ) (qs : ℕ) : Prop :=
  ∀ (A : PK → Any X Y M S) (T : ℕ), 1 ≤ T → (∀ k, (A k).Calls qs T) → sc.advAny A ≤ T * (2 : ℝ) ^ (-lam)

namespace Chain
/-- The arity is 2 ^ t, about the square root of n, and there are m + 1 levels, with m about n / t. -/
abbrev tOf (n : ℕ) := Nat.log 4 n
abbrev mOf (n : ℕ) := n / tOf n + 1
/-- Values of 2 t m bits.  An answer is a value, an index and a digest of 2 m symbols of 3 t bits. -/
abbrev Val (n : ℕ) := Word (2 * tOf n * mOf n)
abbrev Ans (n : ℕ) := Val n × Idx (mOf n + 1) (tOf n) × (Fin (2 * mOf n) → Word (3 * tOf n))

/-- 2 m + 3 chains of 2 ^ t - 1 steps. -/
abbrev EncA (n : ℕ) := Val n → Fin (2 * mOf n + 3) → Fin (2 ^ tOf n - 1 + 1)
abbrev chainAt (n : ℕ) (enc : EncA n) (M : Type) :=
  CHAIN (fun y : Ans n => y.1) (fun y => y.2.1) (fun y => y.2.2) enc M
/-- k = t (2 m + 3) chains of one step, and 2 k + 1 places for their values. -/
abbrev kOf (n : ℕ) := tOf n * (2 * mOf n + 3)
abbrev EncF (n : ℕ) := Val n → Fin (kOf n) → Fin (1 + 1)
abbrev LstF (n : ℕ) := Val n → Fin (2 * kOf n + 1) → Fin (kOf n) × Fin (1 + 1)
abbrev fixedAt (n : ℕ) (enc : EncF n) (lst : LstF n) (M : Type) :=
  CHAINF (fun y : Ans n => y.1) (fun y => y.2.1) (fun y => y.2.2) enc lst M
/-- One slot: values of n + 2 t + 4 bits, and k = n / 2 + 2 t + 5 chains of ⌈2 log k⌉ steps. -/
abbrev Val1 (n : ℕ) := Word (n + 2 * tOf n + 4)
abbrev k1 (n : ℕ) := n / 2 + 2 * tOf n + 4 + 1
abbrev w1 (n : ℕ) := Nat.clog 2 (k1 n ^ 2)
abbrev Enc1 (n : ℕ) := Val1 n → Fin (k1 n) → Fin (w1 n + 1)
abbrev Lst1 (n : ℕ) := Val1 n → Fin (2 * k1 n) → Fin (k1 n) × Fin (w1 n + 1)

/-- At level n for 2 ^ n signatures, and for every polynomial q from n ^ 3 on, the chain tree meets the
hypotheses of (c), with l = O(n ^ 3 / log ^ 2 n), and the left side of (c) is O(n ^ 3). -/
def ChainInstance : Prop := ∀ n ≥ 4 ^ 13, (∃ enc : EncA n, Anti enc) ∧
  ∀ enc : EncA n, Anti enc → ∀ (q c : ℕ) (M : Type) [Fintype M] [Nonempty M],
    n ^ 3 ≤ q → q ≤ n ^ c → 2 ^ (2 * n) ≤ Fintype.card M → ∃ Q0 qS v l : ℕ,
      (chainAt n enc M).Main c n Q0 qS v q ∧ (chainAt n enc M).Levels n (2 ^ n) ∧ v ^ 2 ≤ n ^ 5 ∧ 1 ≤ l ∧
      Fintype.card (Sig (mOf n + 1) (tOf n) (3 * tOf n) (Fin (2 * mOf n + 3)) (Fin (2 * mOf n)) (Val n)) ≤ 2 ^ l ∧
      l * logb 2 n ^ 2 ≤ 30 * (n : ℝ) ^ 3 ∧
      l * logb 2 (exp 1 + exp 1 * v * n / l) * logb 2 (q * v) ≤ 150 * (c + 3) * (n : ℝ) ^ 3

set_option synthInstance.maxSize 2000 in
/-- With every value listed, it meets the hypotheses of (d), with l = O(n ^ 3 / log n). -/
def FixedInstance : Prop := ∀ n ≥ 4 ^ 13, (∃ (enc : EncF n) (lst : LstF n), Anti enc ∧ Lists enc lst) ∧
  ∀ (enc : EncF n) (lst : LstF n), Anti enc → Lists enc lst → ∀ (q c : ℕ) (M : Type) [Fintype M] [Nonempty M],
    n ^ 3 ≤ q → q ≤ n ^ c → 2 ^ (2 * n) ≤ Fintype.card M → ∃ Q0 qS v l : ℕ,
      (fixedAt n enc lst M).Main c n Q0 qS v q ∧ (fixedAt n enc lst M).Levels n (2 ^ n) ∧
      (fixedAt n enc lst M).DetQuery ∧ 1 ≤ l ∧
      Fintype.card (SigF (mOf n + 1) (tOf n) (3 * tOf n) (Fin (2 * kOf n + 1)) (Fin (2 * mOf n)) (Val n)) ≤ 2 ^ l ∧
      l * logb 2 n ≤ 30 * (n : ℝ) ^ 3 ∧ l * logb 2 (q * l / n) ≤ 30 * (c + 3) * (n : ℝ) ^ 3

/-- A single slot meets the hypotheses of (e), with a key and a signature of (n + 5 t) ^ 2 bits together,
which is (1 + o(1)) n ^ 2. -/
def SlotInstance : Prop :=
  (∀ n ≥ 4 ^ 13, (∃ (enc : Enc1 n) (lst : Lst1 n), Anti enc ∧ (∀ x, ∑ g, (enc x g : ℕ) = k1 n) ∧ Lists enc lst) ∧
    ∀ (enc : Enc1 n) (lst : Lst1 n), Anti enc → (∀ x, ∑ g, (enc x g : ℕ) = k1 n) → Lists enc lst →
      ∀ (q c : ℕ) (M : Type) [Fintype M] [Nonempty M], n ^ 2 ≤ q → q ≤ n ^ c → 2 ^ (2 * n) ≤ Fintype.card M →
        (∃ Q0 qS v : ℕ, (SLOTF id enc lst M).Main c n Q0 qS v q) ∧ (SLOTF id enc lst M).Levels n 1 ∧
        (SLOTF id enc lst M).LevelAny n 1 ∧
        (SLOTF id enc lst M).DetQuery ∧
        Fintype.card (Val1 n) * Fintype.card (Val1 n × Val1 n × (Fin (2 * k1 n) → Val1 n))
          ≤ 2 ^ (n + 5 * tOf n) ^ 2) ∧
  ∀ ε : ℝ, 0 < ε → ∃ n0 : ℕ, ∀ n ≥ n0, ((n + 5 * tOf n : ℕ) : ℝ) ^ 2 ≤ (1 + ε) * n ^ 2

/-- With the chains of the adaptive tree, a key and a signature take O(n ^ 2 / log n) bits together. -/
def SlotAdaptiveInstance : Prop := ∀ n ≥ 4 ^ 13, ∀ enc : EncA n, Anti enc →
  ∀ (q c : ℕ) (M : Type) [Fintype M] [Nonempty M], n ^ 2 ≤ q → q ≤ n ^ c → 2 ^ (2 * n) ≤ Fintype.card M →
    (∃ Q0 qS v : ℕ, (SLOT id enc M).Main c n Q0 qS v q) ∧ (SLOT id enc M).Levels n 1 ∧ (SLOT id enc M).LevelAny n 1 ∧
    ∃ l : ℕ, Fintype.card (Val n) * Fintype.card (Val n × (Fin (2 * mOf n + 3) → Val n)) ≤ 2 ^ l ∧
      l * logb 2 n ≤ 10 * (n : ℝ) ^ 2

/-- Q = 2 ^ n is in the range of (a) to (d) for all large n. -/
def RangeTop : Prop := ∀ K : ℝ, ∃ n0 : ℕ, ∀ n ≥ n0, Range K n (2 ^ n)
end Chain
end PlainSigFloors
