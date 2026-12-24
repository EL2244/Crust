import EarlyWarning.Definitions.MergeTrees

/-!
# What the tests detect (Sections 5 to 7)

The statements about decoders hold for every distribution `coins` of the decoder's coins.
-/

namespace EarlyWarning
open Matrix

/-! ## Attacks that cannot hide -/

/-- **Example 5.9.** Prange's iteration is monotone, whatever the distribution of the positions that its coins choose. -/
def PrangeIsMonotone : Prop := ∀ coins, (decoding coins).IsMonotone prange 384 (1 / 2 ^ 15)

/-- **Example 5.9**, for Stern and for Lee and Brickell. When its coins permute the positions, the iteration is monotone, and it is
credited with the chance of the pattern that it hopes for. With one error in each half this chance is about `2 ^ 15` times Prange's. -/
def SternIsMonotone : Prop :=
  (∀ (s : Split) (p : ℕ) (coins : Law (Equiv.Perm Position)) (σ : ℝ), 2 ^ (-σ) ≤ density (s.pattern p) t →
    (decoding coins).IsMonotone (fun (H, y, π) => stern p (H, y, s.permute π)) (σ + 1 / 2 ^ 15) (1 / 2 ^ 15)) ∧
  ∃ s : Split, s.window.card = 2 ∧ 2 ^ (-369 : ℝ) ≤ density (s.pattern 1) t

/-- **Section 2.2**, for a fixed matrix and fixed coins: `p_v ≥ p_n ^ (v / n)`. For six batches, `p₃₈₄ ≤ p₆₄ ^ 6`. -/
def FewerErrorsAreEasier : Prop :=
  ∀ (Ω : Type) [Finite Ω] [Nonempty Ω] (S : Set (List Ω)), DownwardClosed S →
    ∀ v n : ℕ, 1 ≤ v → v ≤ n → density S n ^ (v / n : ℝ) ≤ density S v

/-- **Theorem 6.2.** A monotone attack gets stronger, at a known rate, as errors are removed. -/
def Scaling : Prop :=
  ∀ (Ω Setup Input Output : Type) [Finite Ω] [Nonempty Ω] (P : Problem Ω Setup Input Output) A s a, P.IsMonotone A s a →
    ∀ v : ℕ, 1 ≤ v → v ≤ t → 2 ^ (-a - (s - a) / t * v) ≤ P.success A v

/-- `Γ_ℓ(h)` of equation (6.1). If each added error independently left a node solved with probability `2 ^ (-h)`, this would be the
probability that a solved node with `v` errors has a solved descendant in the last of the given generations. -/
noncomputable def survival (h : ℝ) : (v : ℕ) → List Generation → ℝ
  | _, [] => 1
  | v, gen :: later => 1 - (1 - 2 ^ (-h * (gen.errors - v)) * survival h gen.errors later) ^ gen.branching

/-- **Theorem 6.5.** For the splitting test, the worst monotone attack is the one that survives each error independently. -/
def SplittingWarns : Prop :=
  ∀ (Ω Setup Input Output : Type) [Finite Ω] [Nonempty Ω] (P : Problem Ω Setup Input Output) A s a, P.IsMonotone A s a →
    ∀ plan : Plan, plan.IsValid →
      (binomial plan.N (2 ^ (-a) * survival ((s - a) / t) 0 plan.generations)).pr (plan.N₀ ≤ ·) ≤ warns (P.splittingTest plan) A

/-! ## Detection levels -/

/-- **The early warning.** For iterations of `2 ^ 40.5` steps, a splitting test of `2 ^ 60` steps detects every decoder with monotone
work factor at most `2 ^ 178`, and is quiet on every decoder within the baseline. -/
def WarnsAt178 : Prop :=
  ∀ (Coins : Type) (coins : Law Coins),
    (decoding coins).Attains ((decoding coins).splittingTest mainPlan) (budget := 60) (g := 40.5) (level := 178)

/-- The same level is attained for all faster iterations, by a plan that depends on `g`. However cheap a call is, the plan makes at
most `2 ^ 30` of them. -/
def WarnsAt178IfFaster : Prop :=
  ∀ g : ℝ, 0 ≤ g → g ≤ 40.5 → ∃ plan : Plan, plan.IsValid ∧ plan.N + plan.B ≤ 2 ^ 30 ∧ ∀ (Coins : Type) (coins : Law Coins),
    (decoding coins).Attains ((decoding coins).splittingTest plan) (budget := 60) g (level := 178)

/-- The six tests of Table 1, each with its `g` and its detection level. -/
noncomputable def tableOfLevels {Coins : Type} (coins : Law Coins) :
    List (Test (ParityCheck × Syndrome × Coins) (Option ErrorVector) × ℝ × ℝ) :=
  let P := decoding coins
  [(P.challengeTest (affordableCalls 60 30) 58 18, 30, 197), (P.splittingTest fastPlan, 30, 285),
    (P.challengeTest (affordableCalls 60 40.5) 62 6, 40.5, 139), (P.splittingTest mainPlan, 40.5, 178),
    (P.challengeTest (affordableCalls 60 44) 64 4, 44, 121), (P.splittingTest slowPlan, 44, 148)]

/-- **Theorem 6.8.** Each of these tests attains its level within `2 ^ 60` steps. -/
def DetectionLevels : Prop :=
  ∀ (Coins : Type) (coins : Law Coins) test g level, (test, g, level) ∈ tableOfLevels coins →
    (decoding coins).Attains test (budget := 60) g level

/-- **After Theorem 6.8.** With `a = 1`, which allows a decoder to fail outright on half of its matrices and coins, the levels 139
and 178 go down to 134 and 171. -/
def LevelsForUnevenLuck : Prop :=
  ∀ (Coins : Type) (coins : Law Coins) (A : Decoder Coins), let P := decoding coins
    (P.IsMonotone A (134 - 40.5) 1 → Detects (P.challengeTest (affordableCalls 60 40.5) 62 6) A) ∧
    (P.IsMonotone A (171 - 40.5) 1 → Detects (P.splittingTest mainPlan) A)

/-- **Sections 3.2 and 3.4.** With `2 ^ 70` steps, challenges reach level 178 at `g = 40.5`, and splitting reaches it at `g = 49`. -/
def LevelsWithLargerBudget : Prop :=
  ∃ (N v N₀ : ℕ) (plan : Plan), plan.IsValid ∧ ∀ (Coins : Type) (coins : Law Coins), let P := decoding coins
    P.Attains (P.challengeTest N v N₀) (budget := 70) (g := 40.5) (level := 178) ∧
    P.Attains (P.splittingTest plan) (budget := 70) (g := 49) (level := 178)

/-! ## A limit for all black-box tests -/

/-- **Proposition 6.9.** Every sound test misses some strong monotone decoder. Here `β = b / n`. -/
def BlackBoxLimit : Prop :=
  ∀ (Coins : Type) (coins : Law Coins) (g : ℝ) (b : ℕ), 1 ≤ g → g ≤ 60 → 1 ≤ b → b ≤ 2 * k → let β : ℝ := b / (2 * k)
    ∀ test, (decoding coins).IsSound test (budget := 60) g →
      ∃ A, (decoding coins).MonotoneWorkFactorLE A g (g + 0.001 - t * Real.logb 2 β) ∧
        warns test A ≤ 1 / 2 ^ 20 + 2 ^ (60 - g) * β ^ (⌊g⌋₊ + 1)

/-- **After Proposition 6.9.** No test attains level 224 at `g = 40.5`, level 181 at `g = 44`, or level 162 for `46 ≤ g ≤ 161`.
(From `g = 162` on there is nothing to detect.) -/
def UnattainableLevels : Prop :=
  ∀ (Coins : Type) (coins : Law Coins) test, let P := decoding coins
    ¬P.Attains test (budget := 60) (g := 40.5) (level := 224) ∧ ¬P.Attains test (budget := 60) (g := 44) (level := 181) ∧
    ∀ g, 46 ≤ g → g ≤ 161 → ¬P.Attains test (budget := 60) g (level := 162)

/-! ## Decoders that merge lists -/

/-- **Theorem 7.2.** On every matrix, a merge-tree decoder of depth at most `d` and size `T` succeeds with probability at most
`T / 2` times the `(1 + 1 / d)`-norm of `μ_v`. -/
def MergeTreeBound : Prop :=
  ∀ (Coins : Type) (coins : Law Coins) A H v d T, MergesLists coins A H v d T →
    (coins.ex fun c => (χ v).pr fun e => A (H, H *ᵥ e, c) = some e) ≤ T / 2 * ‖WithLp.toLp (1 + 1 / d : ENNReal) (firstEntries v).mass‖

/-- **Corollary 7.3**, with the size `2 ^ g` in place of the running time, which is at least as large. -/
def MergeTreesAreWithinBaseline : Prop :=
  ∀ (Coins : Type) (coins : Law Coins) A (g : ℝ), let P := decoding coins
    (IsMergeTreeDecoder coins A 2 (2 ^ g) → P.success A t ≤ 2 ^ g / 2 ^ 384 ∧ P.WithinBaseline A g) ∧
    (IsMergeTreeDecoder coins A 3 (2 ^ g) → P.success A t ≤ 2 ^ g / 2 ^ 382 ∧ ∀ v ≤ 170, P.success A v ≤ 2 ^ (g - v))

/-- **After Corollary 7.3.** Merge-tree decoders of depth at most 3 do not set off the tests. -/
def QuietOnMergeTrees : Prop :=
  ∀ (Coins : Type) (coins : Law Coins) test g level, (test, g, level) ∈ tableOfLevels coins →
    ∀ A, IsMergeTreeDecoder coins A 3 (2 ^ g) → IsQuietOn test A

end EarlyWarning
