import NoQuantumKEM.Background.AaronsonAmbainis
import Shared.Probability.Basic

/-!
# Blocks of small query weight

Section 8 of the paper. Which blocks stay invented depends on the oracle, so Bob must have little weight on every block,
and for nearly every oracle. A greedy partition makes the blocks light on average. The concentration inequality of the
companion paper, note 000140, turns "on average" into "nearly always".
-/

noncomputable section
namespace NoQuantumKEM
open Finset

variable {X Y : Register} {n J : ℕ} {w : (X → Y) → X → ℝ}

/-- The total weight of the points in block `j`. -/
def blockWeight (block : X → Fin J) (w : X → ℝ) (j : Fin J) : ℝ := ∑ x ∈ univ.filter (block · = j), w x

/-- Put each point in turn into a lightest block. Then no block exceeds the average by more than one point. -/
theorem exists_balanced_blocks (hJ : 0 < J) {a : X → ℝ} {θ : ℝ} (nonneg : ∀ x, 0 ≤ a x) (small : ∀ x, a x ≤ θ) :
    ∃ block : X → Fin J, ∀ j, blockWeight block a j ≤ (∑ x, a x) / J + θ := by
  have : Nonempty (Fin J) := ⟨⟨0, hJ⟩⟩
  have J_pos : (0 : ℝ) < J := Nat.cast_pos.2 hJ
  simp only [blockWeight, sum_filter]
  induction (univ : Finset X) using Finset.induction_on with
  | empty => exact ⟨fun _ => ⟨0, hJ⟩, fun _ => by simpa using (nonneg Classical.ofNonempty).trans (small _)⟩
  | insert x s fresh ih =>
    obtain ⟨block, balanced⟩ := ih
    obtain ⟨lightest, least⟩ := (unif (Fin J)).exists_le_ex fun j => ∑ y ∈ s, if block y = j then a y else 0
    rw [ex_unif, sum_comm] at least
    simp only [sum_ite_eq, mem_univ, ite_true, Fintype.card_fin] at least
    refine ⟨Function.update block x lightest, fun j => ?_⟩
    have others : (∑ y ∈ s, if Function.update block x lightest y = j then a y else 0) =
        ∑ y ∈ s, if block y = j then a y else 0 :=
      sum_congr rfl fun y hy => by rw [Function.update_of_ne (by rintro rfl; exact fresh hy)]
    rw [sum_insert fresh, sum_insert fresh, others, Function.update_self, add_div]
    have := div_nonneg (nonneg x) J_pos.le
    split_ifs with same
    · subst same; linarith [small x]
    · linarith [balanced j]

namespace AreQueryWeights

/-- If all points are very light on average, then the weight of a set is rarely much above its mean. -/
theorem pr_heavy_le (weights : AreQueryWeights n w) (hn : 1 ≤ n) (hJ : 1 ≤ J)
    (light : ∀ x, (unif (X → Y)).ex (w · x) ≤ 1 / (2 ^ 19 * n ^ 5 * J ^ 8)) {B : Finset X}
    (mean : (unif (X → Y)).ex (fun U => ∑ x ∈ B, w U x) ≤ 2 * (n / J)) :
    (unif (X → Y)).pr (fun U => 5 * (n / J) < ∑ x ∈ B, w U x) ≤ 2 / 2 ^ J := by
  have n_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have J_pos : (0 : ℝ) < J := Nat.cast_pos.2 hJ
  have share : (0 : ℝ) < n / J := by positivity
  have factor : (0 : ℝ) < 4 * n ^ 3 := by positivity
  have changes (G G' : X → Y) :
      (∑ x ∈ B, w G' x - ∑ x ∈ B, w G x) ^ 2 ≤ changedWeight (fun x => 4 * n ^ 3 * w G x) G G' :=
    calc _ = |∑ x ∈ B, w G x - ∑ x ∈ B, w G' x| ^ 2 := by rw [abs_sub_comm, sq_abs]
      _ ≤ (n * hybridBound n w G G') ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (weights.abs_sum_sub_le B G G') 2
      _ = 4 * n ^ 3 * changedWeight (w G) G G' := by
          rw [hybridBound, mul_pow, mul_pow,
            Real.sq_sqrt (mul_nonneg n_pos.le (changedWeight_nonneg (weights.nonneg G) G G'))]
          ring
      _ = _ := by simp only [changedWeight, mul_sum, mul_ite, mul_zero]
  obtain ⟨m, below, median⟩ := exists_median fun U : X → Y => ∑ x ∈ B, w U x
  have tails := concentration (f := fun U => ∑ x ∈ B, w U x) (W := fun G x => 4 * n ^ 3 * w G x)
    (mul_pos factor n_pos) share hJ (fun G x => mul_nonneg factor.le (weights.nonneg G x))
    (fun G => by rw [← mul_sum]; exact mul_le_mul_of_nonneg_left (weights.sum_le G) factor.le) changes
    (fun x => by
      rw [Law.ex_const_mul]
      exact (mul_le_mul_of_nonneg_left (light x) factor.le).trans_eq (by field_simp; ring)) below median
  have small_median : m ≤ 4 * (n / J) := le_of_not_gt fun large => by
    have m_pos : 0 < m := by linarith
    have markov := median.trans (Law.pr_ge_le _ (fun U => sum_nonneg fun x _ => weights.nonneg U x) m_pos)
    rw [le_div_iff₀ m_pos] at markov
    linarith
  exact (Law.pr_mono _ fun U heavy => (le_abs_self _).trans_lt' (by linarith)).trans tails

/-- **Lemma 8.1.** -/
theorem exists_blocks (weights : AreQueryWeights n w) (hn : 1 ≤ n) (hJ : 7 ≤ J)
    (light : ∀ x, (unif (X → Y)).ex (w · x) ≤ 1 / (2 ^ 19 * n ^ 5 * J ^ 8)) :
    ∃ block : X → Fin J, (unif (X → Y)).pr (fun U => ∃ j, 5 * (n / J) < blockWeight block (w U) j) ≤ 1 / J := by
  have one_le_n : (1 : ℝ) ≤ n := Nat.one_le_cast.2 hn
  have one_le_J : (1 : ℝ) ≤ J := Nat.one_le_cast.2 (by omega)
  have point : (1 : ℝ) / (2 ^ 19 * n ^ 5 * J ^ 8) ≤ n / J :=
    calc _ ≤ (n : ℝ) / (1 * 1 ^ 5 * J ^ 1) := by gcongr <;> first | assumption | norm_num
      _ = _ := by simp
  have total : (∑ x, (unif (X → Y)).ex (w · x)) / J ≤ n / J := by
    gcongr
    exact (Law.ex_sum _ _ fun x U => w U x).ge.trans (Law.ex_le_const _ weights.sum_le)
  have exponential : 2 * (J : ℝ) ^ 2 ≤ 2 ^ J := by
    clear * - hJ
    induction J, hJ using Nat.le_induction with
    | base => norm_num
    | succ J hJ ih =>
      have : (7 : ℝ) ≤ J := by exact_mod_cast hJ
      rw [pow_succ (2 : ℝ)]
      push_cast
      nlinarith
  obtain ⟨block, balanced⟩ := exists_balanced_blocks (J := J) (by omega)
    (fun x => Law.ex_nonneg (unif (X → Y)) _ (weights.nonneg · x)) light
  refine ⟨block, (Law.pr_exists_le_card_mul_const _ fun j => weights.pr_heavy_le hn (by omega) light ?_).trans ?_⟩
  · exact ((Law.ex_sum _ _ fun x U => w U x).trans_le (balanced j)).trans (by linarith)
  · rw [Fintype.card_fin, ← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
    linarith

open Classical in
/-- A change to the blocks in `I` has little weight, unless some block is heavy. -/
theorem changedWeight_le (weights : AreQueryWeights n w) (block : X → Fin J) {b : ℝ} (hb : 0 ≤ b) {I : Finset (Fin J)}
    {G G' : X → Y} (same : ∀ x, block x ∉ I → G x = G' x) :
    changedWeight (w G) G G' ≤ b * I.card + n * if ∃ j, b < blockWeight block (w G) j then 1 else 0 := by
  split_ifs with heavy
  · have := changedWeight_le_sum (weights.nonneg G) (G := G) (G' := G') (B := univ) (by simp)
    linarith [weights.sum_le G, mul_nonneg hb I.card.cast_nonneg]
  · calc _ ≤ ∑ x ∈ univ.filter (block · ∈ I), w G x :=
          changedWeight_le_sum (weights.nonneg G) fun x hx => same x (by simpa using hx)
      _ = ∑ j ∈ I, blockWeight block (w G) j := (sum_fiberwise_eq_sum_filter ..).symm
      _ ≤ ∑ _ ∈ I, b := sum_le_sum fun j _ => le_of_not_gt fun h => heavy ⟨j, h⟩
      _ = _ := by simp [mul_comm]

end AreQueryWeights

end NoQuantumKEM
