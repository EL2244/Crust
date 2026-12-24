import NoQuantumKEM.Background.Tables
import NoQuantumKEM.Background.Weights

/-!
# Reading the heavy points

Eve reads a point whenever Bob's query weight there exceeds `θ`, on average over the oracles that fit what she has read.
Each such query uses up `θ` of the total weight `n`, on average. So after about `2n / θ` queries she has finished with
probability 1/2, wherever she started, and after `k` times as many she has finished except with probability `2⁻ᵏ`.
-/

noncomputable section
namespace NoQuantumKEM
open Finset
open Cryptography (QueryAlg)

variable {X Y : Register}

section
variable (w : (X → Y) → X → ℝ) (θ : ℝ)

/-- No free point has a weight above `θ`, on average over the extensions of the table. -/
def IsLight (D : Table X Y) : Prop := ∀ x, D x = none → (unif (X → Y)).ex (fun U => w (reprogram D U) x) ≤ θ

/-- A free point of larger weight, if there is one. -/
def heavyPoint (D : Table X Y) : X :=
  Classical.epsilon fun x => D x = none ∧ θ < (unif (X → Y)).ex fun U => w (reprogram D U) x

open Classical in
/-- Run `T`, and then read a heavy point if there is one. -/
def readHeavy (T : DecisionTree X Y) : DecisionTree X Y :=
  graft T fun D => if IsLight w θ D then QueryAlg.ret () else .ask (heavyPoint w θ D) fun _ => .ret ()

/-- The probability that `T` leaves a heavy point of a uniform oracle unread. -/
def unfinishedProb (T : DecisionTree X Y) : ℝ := (unif (X → Y)).pr fun H => ¬IsLight w θ (leaf T H)

open Classical in
/-- The weight that further queries can use up: that of the unread points, unless the reading has finished. -/
def weightLeft (T : DecisionTree X Y) (H : X → Y) : ℝ :=
  if IsLight w θ (leaf T H) then 0 else ∑ x ∈ univ.filter (· ∉ T.asked H), w H x

end

variable {w : (X → Y) → X → ℝ} {θ : ℝ} {n d : ℕ} {T : DecisionTree X Y}

/-! ## One query -/

theorem heavyPoint_spec {D : Table X Y} (heavy : ¬IsLight w θ D) :
    D (heavyPoint w θ D) = none ∧ θ < (unif (X → Y)).ex fun U => w (reprogram D U) (heavyPoint w θ D) :=
  Classical.epsilon_spec (p := fun x => D x = none ∧ θ < (unif (X → Y)).ex fun U => w (reprogram D U) x)
    (by simpa [IsLight] using heavy)

theorem leaf_readHeavy {H : X → Y} (light : IsLight w θ (leaf T H)) : leaf (readHeavy w θ T) H = leaf T H := by
  have same : (readHeavy w θ T).asked H = T.asked H := by simp [readHeavy, asked_graft, light]
  funext x
  simp only [leaf, same]

theorem unfinishedProb_readHeavy_le (T : DecisionTree X Y) :
    unfinishedProb w θ (readHeavy w θ T) ≤ unfinishedProb w θ T :=
  Law.pr_mono _ fun _ heavy light => heavy (by rwa [leaf_readHeavy light])

/-- A query to a heavy point uses up at least `θ` of the weight, on average. -/
theorem weightLeft_readHeavy (weights : AreQueryWeights n w) (T : DecisionTree X Y) :
    (unif (X → Y)).ex (weightLeft w θ (readHeavy w θ T)) + unfinishedProb w θ T * θ ≤
      (unif (X → Y)).ex (weightLeft w θ T) := by
  classical
  let used (D : Table X Y) (H : X → Y) := if IsLight w θ D then 0 else w H (heavyPoint w θ D)
  have falls (H : X → Y) : weightLeft w θ (readHeavy w θ T) H + used (leaf T H) H ≤ weightLeft w θ T H := by
    by_cases light : IsLight w θ (leaf T H)
    · simp [weightLeft, used, leaf_readHeavy light, light]
    · have free : heavyPoint w θ (leaf T H) ∈ univ.filter (· ∉ T.asked H) :=
        mem_filter.2 ⟨mem_univ _, leaf_eq_none.1 (heavyPoint_spec light).1⟩
      have rest : univ.filter (· ∉ (readHeavy w θ T).asked H) =
          (univ.filter (· ∉ T.asked H)).erase (heavyPoint w θ (leaf T H)) := by
        ext x
        simp [readHeavy, asked_graft, light, and_comm]
      simp only [weightLeft, used, ite_eq_right light]
      rw [rest, ← sum_erase_add _ _ free, add_le_add_iff_right]
      split_ifs
      exacts [sum_nonneg fun x _ => weights.nonneg H x, le_rfl]
  have large : unfinishedProb w θ T * θ ≤ (unif (X → Y)).ex fun H => used (leaf T H) H := by
    rw [ex_given_leaf T used, unfinishedProb, Law.pr_eq, ← Law.ex_mul_const]
    refine Law.ex_mono _ fun H => ?_
    by_cases light : IsLight w θ (leaf T H)
    · simp [used, light]
    · simpa [used, light] using (heavyPoint_spec light).2.le
  have total := (unif (X → Y)).ex_mono falls
  rw [Law.ex_add] at total
  linarith

/-! ## Many queries -/

/-- About `2n / θ` queries halve the probability that the reading has not finished. -/
theorem exists_halving (weights : AreQueryWeights n w) (hθ : 0 < θ) (depth : T.AtMost d) :
    ∃ T', Refines T' T ∧ T'.AtMost (d + (⌊2 * n / θ⌋₊ + 1)) ∧ unfinishedProb w θ T' ≤ unfinishedProb w θ T / 2 := by
  classical
  have start : (unif (X → Y)).ex (weightLeft w θ T) ≤ unfinishedProb w θ T * n := by
    rw [unfinishedProb, Law.pr_eq, ← Law.ex_mul_const]
    refine Law.ex_mono _ fun H => ?_
    by_cases light : IsLight w θ (leaf T H)
    · simp [weightLeft, light]
    · rw [weightLeft, ite_eq_right light, ite_eq_left light, one_mul]
      exact (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun x _ _ => weights.nonneg H x).trans (weights.sum_le H)
  have after (m : ℕ) : ∃ T', Refines T' T ∧ T'.AtMost (d + m) ∧
      (unif (X → Y)).ex (weightLeft w θ T') + unfinishedProb w θ T' * (m * θ) ≤ unfinishedProb w θ T * n := by
    induction m with
    | zero => exact ⟨T, .refl T, depth, by simpa using start⟩
    | succ m ih =>
      obtain ⟨T', finer, depth', spent⟩ := ih
      refine ⟨readHeavy w θ T', (refines_graft _ _).trans finer,
        atMost_graft (e := 1) depth' fun D => by split_ifs <;> simp, ?_⟩
      have fewer := mul_le_mul_of_nonneg_right (unfinishedProb_readHeavy_le (w := w) (θ := θ) T')
        (by positivity : (0 : ℝ) ≤ (m + 1) * θ)
      push_cast
      linarith [weightLeft_readHeavy (θ := θ) weights T']
  obtain ⟨T', finer, depth', spent⟩ := after (⌊2 * n / θ⌋₊ + 1)
  have left : 0 ≤ (unif (X → Y)).ex (weightLeft w θ T') := Law.ex_nonneg _ _ fun H => by
    unfold weightLeft
    split_ifs
    exacts [le_rfl, sum_nonneg fun x _ => weights.nonneg H x]
  have enough : 2 * n ≤ (⌊2 * n / θ⌋₊ + 1) * θ := (div_le_iff₀ hθ).1 (Nat.lt_floor_add_one _).le
  refine ⟨T', finer, depth', le_of_mul_le_mul_right ?_ (by positivity : (0 : ℝ) < (⌊2 * n / θ⌋₊ + 1) * θ)⟩
  push_cast at spent
  linarith [mul_le_mul_of_nonneg_left enough (show 0 ≤ unfinishedProb w θ T from Law.pr_nonneg _ _)]

/-- **Lemma 9.2.** Any tree can be continued so that, except with probability `2⁻ᵏ`, it leaves no heavy point. -/
theorem exists_light (weights : AreQueryWeights n w) (hθ : 0 < θ) (depth : T.AtMost d) (k : ℕ) :
    ∃ T', Refines T' T ∧ T'.AtMost (d + k * (⌊2 * n / θ⌋₊ + 1)) ∧ unfinishedProb w θ T' ≤ 1 / 2 ^ k := by
  induction k with
  | zero => exact ⟨T, .refl T, by simpa using depth, (Law.pr_le_one _ _).trans (by simp)⟩
  | succ k ih =>
    obtain ⟨T', finer, depth', rare⟩ := ih
    obtain ⟨T'', finer', depth'', halved⟩ := exists_halving weights hθ depth'
    refine ⟨T'', finer'.trans finer, depth''.mono (le_of_eq (by ring)), ?_⟩
    rw [pow_succ, ← div_div]
    linarith

end NoQuantumKEM
