import TwoWeak.Background.Factors
import TwoWeak.Cascade.Bound
import TwoWeak.Statements.Concrete
import Shared.Probability.Birthday

/-!
# Tessaro's example (Proposition 10.5)

Fix a set `T` of blocks that contains `0`, and replace a random permutation by the identity if it maps `0` out of `T`. A cascade
of such permutations maps `0` into `T` for certain if at most one of its factors is left alone, and otherwise does so about as
often as a uniform permutation. The paper counts the factors that are left alone. Here they are added one at a time.
-/

noncomputable section
namespace TwoWeak
open Equiv Finset

namespace Cascade
variable {n : ℕ} {T : Block n → Prop} [DecidablePred T] {ν : Law (Perm (Block n))} {ε η : ℝ}

/-- Replaces `π` by the identity if it maps `0` out of `T`. -/
def keepInside (T : Block n → Prop) [DecidablePred T] (π : Perm (Block n)) : Perm (Block n) := if T (π 0) then π else 1

theorem pr_keepInside (x : Block n) (E : Block n → Prop) [DecidablePred E] :
    (ν.pr fun π => E (keepInside T π x)) =
      (ν.pr fun π => T (π 0) ∧ E (π x)) + (ν.pr fun π => ¬T (π 0)) * if E x then 1 else 0 := by
  rw [Law.pr_eq, Law.pr_eq, Law.pr_eq, ← Law.ex_mul_const, ← Law.ex_add]
  exact ν.ex_congr fun π => by by_cases inside : T (π 0) <;> simp [keepInside, inside]

theorem pr_power_succ (μ : Law (Perm (Block n))) (m : ℕ) (E : Block n → Prop) :
    ((power μ (m + 1)).pr fun π => E (π 0)) = (power μ m).ex fun π => μ.pr fun π' => E (π' (π 0)) := by
  rw [Law.pr, ex_power_succ, Law.ex_comm]
  rfl

/-- The cascade fixes `0` if all its factors are replaced. -/
theorem pow_le_pr_fixed (replaced : (ν.pr fun π => ¬T (π 0)) = ε) (m : ℕ) :
    ε ^ m ≤ (power (ν.map (keepInside T)) m).pr fun π => π 0 = 0 := by
  induction m with
  | zero => simp [Law.pr]
  | succ m ih =>
    rw [pr_power_succ _ m (· = 0), pow_succ']
    refine (mul_le_mul_of_nonneg_left ih (replaced ▸ ν.pr_nonneg _)).trans ?_
    rw [Law.pr_eq, ← Law.ex_const_mul]
    refine Law.ex_mono _ fun π => ?_
    rw [Law.pr_map, pr_keepInside (π 0) (· = 0), replaced]
    exact le_add_of_nonneg_left (ν.pr_nonneg _)

/-- Let `ν` map `0` out of `T` with probability `ε`, and map any two blocks into `T` almost independently. Then the cascade maps
`0` into `T` with a probability that exceeds `1 - ε` by almost Tessaro's bound. -/
theorem le_pr_cascade_inside (zero : T 0) (replaced : (ν.pr fun π => ¬T (π 0)) = ε) (nonneg : 0 ≤ η)
    (pairs : ∀ x, (1 - ε) ^ 2 - η ≤ ν.pr fun π => T (π 0) ∧ T (π x)) (m : ℕ) :
    1 - ε + cascadeBound m ε - η * ∑ j ∈ range m, ε ^ j ≤ (power (ν.map (keepInside T)) m).pr fun π => T (π 0) := by
  have step (x : Block n) : (1 - ε) ^ 2 - η + ε * (1 - ε) * (if x = 0 then 1 else 0) + ε * (if T x then 1 else 0) ≤
      (ν.map (keepInside T)).pr fun π => T (π x) := by
    rw [Law.pr_map, pr_keepInside x T, replaced, add_le_add_iff_right]
    split_ifs with fixed
    · rw [Law.pr_not] at replaced
      simp only [fixed, and_self]
      linarith
    · simpa using pairs x
  have ε_nonneg : 0 ≤ ε := replaced ▸ ν.pr_nonneg _
  have ε_le_one : ε ≤ 1 := replaced ▸ ν.pr_le_one _
  induction m with
  | zero => simp [Law.pr, zero]
  | succ m ih =>
    rw [pr_power_succ]
    refine le_trans ?_ (Law.ex_mono _ fun π => step (π 0))
    rw [Law.ex_add, Law.ex_add, Law.ex_const, Law.ex_const_mul, Law.ex_const_mul, ← Law.pr_eq, ← Law.pr_eq, cascadeBound_succ,
      geom_sum_succ, pow_succ ε m]
    linarith [mul_le_mul_of_nonneg_left ih ε_nonneg,
      mul_le_mul_of_nonneg_left (pow_le_pr_fixed replaced m) (mul_nonneg ε_nonneg (sub_nonneg.2 ε_le_one))]

/-! ## A uniform permutation -/

theorem pr_unif_apply_mem (T : Finset (Block n)) (x : Block n) : ((unif (Perm (Block n))).pr fun π => π x ∈ T) = #T / 2 ^ n := by
  simpa using (pr_unif_comp (law_perm_apply x) (· ∈ T)).trans (pr_unif_mem T)

/-- A uniform permutation maps two blocks into `T` almost independently. -/
theorem le_pr_unif_pair (pos : 1 ≤ n) (T : Finset (Block n)) (x : Block n) :
    (#T / 2 ^ n : ℝ) ^ 2 - #T / 2 ^ n / (2 ^ n - 1) ≤ (unif (Perm (Block n))).pr fun π => π 0 ∈ T ∧ π x ∈ T := by
  let q (y : Block n) := (unif (Perm (Block n))).pr fun π => π 0 ∈ T ∧ π y ∈ T
  have q_zero : q 0 = #T / 2 ^ n := by simp only [q, and_self, pr_unif_apply_mem]
  have q_nonneg (y) : 0 ≤ q y := Law.pr_nonneg _ _
  have many : (0 : ℝ) < 2 ^ n - 1 := sub_pos.2 (one_lt_pow₀ one_lt_two (by omega))
  rw [← q_zero]
  show _ ≤ q x
  rcases eq_or_ne x 0 with rfl | nonzero
  · exact (sub_le_self _ (div_nonneg (q_nonneg 0) many.le)).trans (pow_le_of_le_one (q_nonneg 0) (Law.pr_le_one _ _) two_ne_zero)
  -- All nonzero blocks are alike, and exactly `#T` blocks are mapped into `T`.
  have alike (y : Block n) : q y = q x + if y = 0 then q 0 - q x else 0 := by
    split_ifs with zero
    · rw [zero, add_sub_cancel]
    · simpa [swap_apply_of_ne_of_ne nonzero.symm (Ne.symm zero)] using
        pr_unif_equiv (Equiv.mulRight (swap x y)) fun π : Perm (Block n) => π 0 ∈ T ∧ π x ∈ T
  have total : ∑ y, q y = q 0 * #T := by
    simp only [q, Law.pr_eq, ← Law.ex_sum, ← Law.ex_mul_const]
    refine Law.ex_congr _ fun π => ?_
    rw [Equiv.sum_comp π fun y => if π 0 ∈ T ∧ y ∈ T then (1 : ℝ) else 0]
    by_cases inside : π 0 ∈ T <;> simp [inside]
  rw [sum_congr rfl fun y _ => alike y, sum_add_distrib] at total
  have total : 2 ^ n * q x + (q 0 - q x) = q 0 * (q 0 * 2 ^ n) := by
    rw [(eq_div_iff (by positivity)).1 q_zero]
    simpa using total
  rw [sub_le_comm, le_div_iff₀ many]
  linarith [sq_nonneg (q 0)]

end Cascade

open Cascade in
/-- **Proposition 10.5.** -/
theorem one_classical_query_attains_the_bound : OneClassicalQueryAttainsTheBound := by
  rintro n ε pos lt_one ⟨i, multiple⟩
  have many : (0 : ℝ) < 2 ^ n - 1 := sub_pos.2 (one_lt_pow₀ one_lt_two (by omega))
  have few : i < 2 ^ n := by exact_mod_cast (div_lt_one (by positivity)).1 (multiple ▸ lt_one)
  obtain ⟨T, zero, -, card⟩ :=
    exists_subsuperset_card_eq (n := 2 ^ n - i) (subset_univ {(0 : Block n)}) (by simp; omega) (by simp)
  rw [singleton_subset_iff] at zero
  have density : (#T / 2 ^ n : ℝ) = 1 - ε := by
    rw [card, Nat.cast_sub few.le, multiple]
    push_cast
    field_simp
  have replaced : ((unif (Perm (Block n))).pr fun π => π 0 ∉ T) = ε := by
    rw [Law.pr_not, pr_unif_apply_mem, density, sub_sub_cancel]
  refine ⟨(unif _).map (keepInside (· ∈ T)), T, le_antisymm ?_ ?_, fun m _ => ?_⟩
  · -- The two laws differ only if the permutation is replaced, …
    refine ((close_map_map (unif _) (keepInside (· ∈ T)) id).mono ?_).statDist_le
    exact replaced ▸ Law.pr_mono _ fun π changed inside => changed (ite_eq_left inside)
  · -- … and one of them never maps `0` out of `T`.
    have never : (((unif _).map (keepInside (· ∈ T))).pr fun π => π 0 ∉ T) = 0 := by
      simp [pr_keepInside 0 (· ∉ T), zero]
    linarith [(close_statDist ((unif _).map (keepInside (· ∈ T))) (unif _)).symm.pr_le fun π => π 0 ∉ T]
  · have attack := le_pr_cascade_inside (T := (· ∈ T)) zero replaced (div_nonneg (sub_pos.2 lt_one).le many.le)
      (density ▸ le_pr_unif_pair pos T) m
    have loss : (1 - ε) / (2 ^ n - 1) * ∑ j ∈ range m, ε ^ j ≤ 1 / (2 ^ n - 1) := by
      rw [div_mul_eq_mul_div, mul_neg_geom_sum]
      exact div_le_div_of_nonneg_right (sub_le_self 1 (pow_nonneg (replaced ▸ Law.pr_nonneg _ _) m)) many.le
    simp only [mem_coe]
    rw [pr_unif_apply_mem, density]
    linarith

end TwoWeak
