import QuantumMerkle.Definitions.Programs
import QuantumMerkle.Definitions.Construction

/-!
# Merkle's quadratic gap survives quantum computers: the statements

The first three statements say that a protocol exists, and the fourth that none has a larger exponent. These four do not depend
on `Definitions.Construction`. Wherever time is bounded, the same programs serve all sizes.
-/

noncomputable section
namespace QuantumMerkle
open Filter Cryptography Shared.Quantum
open Real (logb)

/-! ## In terms of the parties' budget -/

/-- **Theorem 1.1.** Classical parties who make `n` queries, run in time `n polylog n` and send one message each force a
quantum eavesdropper to make `n² / polylog n` queries. Keys and oracle outputs have `b` bits. -/
def QuadraticGap : Prop :=
  ∃ (π : Programs) (C : ℕ), ∀ᶠ n : ℕ in atTop, ∃ (b : ℕ) (L : Lengths) (P : BitProtocol b L),
    (logb 2 n ^ 2 ≤ b ∧ b ≤ logb 2 n ^ 3) ∧
    π.Run [n] P n (n * n.log2 ^ C) ∧
    P.error ≤ C * logb 2 n ^ 7 / n ∧
    ∀ T ≥ n, P.Secure T (C * logb 2 n ^ 7 * T / n ^ 2)

/-- **Corollary 6.4.** With `t` repetitions within the same budget, the bound on the advantage is raised to the power `t`. -/
def RepeatedGap : Prop :=
  ∃ (π : Programs) (C : ℕ), ∀ᶠ n : ℕ in atTop, ∀ t : ℕ, 1 ≤ t → t ^ 2 ≤ n →
    ∃ (b : ℕ) (L : Lengths) (P : BitProtocol b L),
      (logb 2 n ^ 2 ≤ b ∧ b ≤ logb 2 n ^ 3) ∧
      π.Run [n, t] P n (n * n.log2 ^ C) ∧
      P.error ≤ C * t ^ 2 * logb 2 n ^ 7 / n ∧
      ∀ T ≥ n, P.Secure T ((C * t * logb 2 n ^ 7 * T / n ^ 2) ^ t)

/-- **Remark 6.5.** At the price of two more logarithms, the advantage is negligible: at most `n ^ (-log n)`. -/
def NegligibleAdvantage : Prop :=
  ∃ (π : Programs) (C : ℕ), 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∃ (b : ℕ) (L : Lengths) (P : BitProtocol b L),
    (logb 2 n ^ 2 ≤ b ∧ b ≤ logb 2 n ^ 3) ∧
    π.Run [n] P n (n * n.log2 ^ C) ∧
    P.error ≤ C * logb 2 n ^ 11 / n ∧
    ∀ T : ℕ, (T : ℝ) ≤ n ^ 2 / (C * logb 2 n ^ 9) → P.Secure T ((n : ℝ) ^ (-logb 2 n))

/-- **The exponent in Theorem 1.1 is the largest possible.** Against classical parties who make `n` queries and send one
message each, however long they run, a quantum eavesdropper with `O(n²)` queries has advantage nearly `1`, unless the parties
often disagree or their key is short. Here the programs may depend on `n`, so they can ask every query in a batch of its own. -/
def ExponentIsOptimal : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ C : ℕ,
    ∀ (π : Programs) (parameters : List ℕ) (b : ℕ) (L : Lengths) (P : BitProtocol b L) (n time : ℕ) (ε : ℝ),
      π.Run parameters P n time → P.Secure (C * n ^ 2) ε → 1 - P.error - 1 / 2 ^ b - δ ≤ ε

/-! ## Construction 3.2, with explicit constants

The paper's `m` is `2 ^ ℓ`, and its `k` is `leaves ℓ`, which is at most `ℓ ^ 1.71` (`leaves_le_rpow`). -/

/-- **Theorem 3.3(a).** With a suitable representation of the field, each party makes at most `3 k² m` queries and runs in
time `m polylog m`. -/
def ConstructionCost : Prop :=
  ∃ (π : Programs) (C : ℕ), ∀ ℓ ≥ 12, ∃ S : Setup ℓ,
    π.RunInBits [2 ^ ℓ] S.protocol (3 * leaves ℓ ^ 2 * 2 ^ ℓ) (2 ^ ℓ * ℓ ^ C)

/-- **Theorem 3.3(b) and (c).** -/
def ConstructionBounds : Prop :=
  ∀ ℓ ≥ 12, ∀ S : Setup ℓ,
    let m : ℝ := 2 ^ ℓ
    let k : ℝ := leaves ℓ
    S.protocol.error ≤ 2 * k ^ 2 / m ∧
    ∀ T : ℕ, S.protocol.Secure T (3200 * T / m ^ 2 + 110 * k ^ 2 / m)

/-- **Theorem 6.1(a).** With `t` copies, each party makes at most `3 t k² m` queries and runs in time `t m polylog (t m)`. -/
def CopiesCost : Prop :=
  ∃ (π : Programs) (C : ℕ), ∀ ℓ ≥ 12, ∀ t ≥ 1, ∃ S : Setup ℓ,
    π.RunInBits [2 ^ ℓ, t] (S.protocol.copies t) (3 * t * leaves ℓ ^ 2 * 2 ^ ℓ) (t * 2 ^ ℓ * (t * 2 ^ ℓ).log2 ^ C)

/-- **Theorem 6.1(b) and (c).** -/
def CopiesBounds : Prop :=
  ∀ ℓ ≥ 12, ∀ S : Setup ℓ, ∀ t : ℕ, 1 ≤ t →
    let m : ℝ := 2 ^ ℓ
    let k : ℝ := leaves ℓ
    (S.protocol.copies t).error ≤ 2 * t * k ^ 2 / m ∧
    ∀ T : ℕ, (S.protocol.copies t).Secure T ((3200 * T / (t * m ^ 2) + 110 * k ^ 2 / m) ^ t)

/-- **The figure in the introduction** (the third row of Table 1). For `ℓ = 71`, each party makes at most `2 ^ 91` queries, the
keys differ with probability at most `2 ^ (-52)`, and with `2 ^ 129` queries Eve has advantage at most `1 / 2`. -/
def ConcreteSize : Prop :=
  (∃ (π : Programs) (time : ℕ) (S : Setup 71), π.RunInBits [2 ^ 71] S.protocol (2 ^ 91) time) ∧
  ∀ S : Setup 71, S.protocol.error ≤ 1 / 2 ^ 52 ∧ S.protocol.Secure (2 ^ 129) (1 / 2)

/-! ## One puzzle: candidates that are cheap only in bulk -/

/-- **Lemma 5.1.** In a uniform table every list has about `m` elements: its length divided by `m` has mean `1` and variance
at most `k / m`. In particular there are about `m` solutions. -/
def ManySolutions : Prop :=
  ∀ ℓ ≥ 12, ∀ S : Setup ℓ, ∀ h ≤ depth ℓ, ∀ s : Targets S.Label h,
    let ζ (F : S.Table h) : ℝ := (S.list F s).card / 2 ^ ℓ
    (unif (S.Table h)).ex ζ = 1 ∧ (unif (S.Table h)).variance ζ ≤ leaves ℓ / 2 ^ ℓ

/-- The targets of a tree, from left to right. -/
def Targets.toList {Label : Type} : {h : ℕ} → Targets Label h → List Label
  | _, .leaf => []
  | _, .node target child => (child false).toList ++ target :: (child true).toList

/-- **Sorting lists all solutions.** A classical solver is given `m` and the targets, and has the table as its oracle. With a
suitable representation of the field, it prints every solution once, with `k m` queries and in time `m polylog m`. This is
provided that no list has more than `k m` elements, which by the next statement is nearly always so. -/
def SortingListsAll : Prop :=
  ∃ (solver : List Complexity.WordRAM.Machine) (C : ℕ), ∀ ℓ ≥ 12,
    ∃ (S : Setup ℓ) (digits : S.Label ≃ Str ℓ) (a : ℕ) (query : Format (S.Position (depth ℓ)) (Str a)),
      ∀ (H : Str a → Entry ℓ) (s : Targets S.Label (depth ℓ)),
        let F : S.Table (depth ℓ) := H ∘ query.write
        let write (labels : List S.Label) := labels.flatMap fun x => bits (digits x)
        ¬S.Overflows F s → ∃ solutions : List (S.Tuple (depth ℓ)), solutions.Nodup ∧ solutions.toFinset = S.list F s ∧
          Computes H solver (2 ^ ℓ :: write s.toList) (solutions.flatMap fun z => write (.ofFn z))
            (leaves ℓ * 2 ^ ℓ) (2 ^ ℓ * ℓ ^ C)

/-- **Lemma 5.2(b)**, summed over the nodes. When the targets are fitted to a uniform tuple of a uniform table, as the maker of
a puzzle fits them, some list has more than `k m` elements with probability at most `2 (k - 1) / m`. -/
def OverflowIsRare : Prop :=
  ∀ ℓ ≥ 12, ∀ S : Setup ℓ,
    ((unif (S.Table (depth ℓ) × S.Tuple (depth ℓ))).pr fun (F, z) => S.Overflows F (S.targetsOf (S.restrict F z))) ≤
      2 * (leaves ℓ - 1) / 2 ^ ℓ

/-- **One solution is almost as much work as all of them.** A quantum algorithm is given one of Alice's puzzles, and may query
the whole oracle. With `T` queries it finds a solution, whether the maker's or any other, with probability at most
`36 (T + k) / m`. The abstract says this in words; the inequality is what Lemma 5.5 gives. -/
def OneSolutionIsHard : Prop :=
  ∀ ℓ ≥ 12, ∀ (S : Setup ℓ) (i : S.Position (depth ℓ)) (T : ℕ)
    (A : S.Puzzle → QueryAlgorithm (S.Point × Entry ℓ) (S.Tuple (depth ℓ))), (∀ puzzle, (A puzzle).queries ≤ T) →
    ((randomOracle S.Point (Entry ℓ)).ex fun H => (law (S.make H (some i) (S.innerTable H i))).ex fun ((targets, tag), _) =>
      (A (targets, tag)).prob (standardOracle H) (· ∈ S.list (S.innerTable H i) targets)) ≤ 36 * (T + leaves ℓ) / 2 ^ ℓ

/-- **One puzzle costs about `m` queries.** In the same setting, the algorithm finds the puzzle's key with probability at most
`100 (T + k) / m`. The paper says this in words too; the inequality is what Lemmas 5.5 and 5.7 give. -/
def OnePuzzleIsHard : Prop :=
  ∀ ℓ ≥ 12, ∀ (S : Setup ℓ) (i : S.Position (depth ℓ)) (T : ℕ)
    (A : S.Puzzle → QueryAlgorithm (S.Point × Entry ℓ) (Entry ℓ)), (∀ puzzle, (A puzzle).queries ≤ T) →
    ((randomOracle S.Point (Entry ℓ)).ex fun H => (law (S.make H (some i) (S.innerTable H i))).ex fun (puzzle, key) =>
      (A puzzle).prob (standardOracle H) (· = key)) ≤ 100 * (T + leaves ℓ) / 2 ^ ℓ

end QuantumMerkle
