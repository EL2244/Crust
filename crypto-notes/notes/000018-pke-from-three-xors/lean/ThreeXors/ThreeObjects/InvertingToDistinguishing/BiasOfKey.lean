import ThreeXors.Compression.RunningTime.CircuitForOneEntry
import ThreeXors.IndependentFactors.CopyAndOpen.WindowsOfCopies
import ThreeXors.PublicKeys.PathHiding.PuncturingNodeKey
import ThreeXors.ThreeObjects.InvertingToDistinguishing.RandomLocalFunctions

/-! # The bias of a key (Lemma 15.8)

A random hyperedge reads bits that are not quite uniform, because a key need not have as many zeros as ones. But a
uniform key of n bits has bias above t with probability at most 1/(n t²), and the k bits that a hyperedge reads are
within k times that bias of uniform bits (`bias_bounds`). -/

open scoped Classical

namespace AnyPredicate
open Pke KeySearch Finset Pke.Keys
open Prediction (sg)

section
variable {L : Type} [Finite L] [Nonempty L]

/-! ## The bits at random positions -/

/-- Equation (15.1): the mean of a function of a random key bit is affine in the bias of the key. -/
theorem ex_key_bit_eq (x : L → F2) (g : F2 → ℝ) :
    ((unif L).ex fun v => g (x v)) = (g 0 + g 1) / 2 + (g 0 - g 1) / 2 * bias x := by
  have affine (b : F2) : g b = (g 0 + g 1) / 2 + (g 0 - g 1) / 2 * sg b := by
    rcases F2.eq_zero_or_one b with rfl | rfl <;> norm_num [sg] <;> ring
  rw [funext fun v => affine (x v), Law.ex_add, Law.ex_const, Law.ex_const_mul, bias]

/-- In a key with bias at most 1/2, each value occurs at a quarter of the positions or more. -/
theorem quarter_le_pr_key_bit {x : L → F2} (unbiased : |bias x| ≤ 1 / 2) (b : F2) :
    1 / 4 ≤ (unif L).pr fun v => x v = b := by
  obtain ⟨lower, upper⟩ := abs_le.1 unbiased
  rw [Law.pr_eq, ex_key_bit_eq x fun c => if c = b then 1 else 0]
  rcases F2.eq_zero_or_one b with rfl | rfl <;> norm_num <;> linarith

/-- Replacing a random key bit by a uniform bit changes the mean of a function with values in [-1, 1] by at most the
bias. -/
theorem key_bit_near_uniform (x : L → F2) {g : F2 → ℝ} (bounded : ∀ b, |g b| ≤ 1) :
    |((unif L).ex fun v => g (x v)) - (unif F2).ex g| ≤ |bias x| := by
  rw [ex_key_bit_eq, ex_unif_F2, add_sub_cancel_left, abs_mul, abs_div, abs_two]
  exact mul_le_of_le_one_left (abs_nonneg _) (by linarith [abs_sub (g 0) (g 1), bounded 0, bounded 1])

/-- A uniform tuple consists of a uniform first entry and an independent uniform rest. -/
theorem ex_unif_head_tail {k : ℕ} (φ : (Fin (k + 1) → L) → ℝ) :
    (unif (Fin (k + 1) → L)).ex φ = (unif L).ex fun v => (unif (Fin k → L)).ex fun a => φ (Fin.cons v a) :=
  congrArg (·.ex fun t : ℝ => t) (law_finCons φ)

/-- So replacing the key bits at k random positions, one after the other, changes it by at most k times the bias. -/
theorem key_bits_near_uniform (x : L → F2) {k : ℕ} (f : (Fin k → F2) → ℝ) (bounded : ∀ w, |f w| ≤ 1) :
    |((unif (Fin k → L)).ex fun a => f (x ∘ a)) - (unif (Fin k → F2)).ex f| ≤ k * |bias x| := by
  induction k with
  | zero =>
    rw [show f = fun _ => f 0 from eq_const_of_subsingleton f 0]
    simp
  | succ k ih =>
    -- In between lies the mean in which only the first bit comes from the key.
    let g (b : F2) : ℝ := (unif (Fin k → F2)).ex fun w => f (Fin.cons b w)
    have g_bounded (b : F2) : |g b| ≤ 1 := abs_le.2
      ⟨Law.const_le_ex _ fun _ => (abs_le.1 (bounded _)).1, Law.ex_le_const _ fun _ => (abs_le.1 (bounded _)).2⟩
    have later := (unif L).abs_ex_sub_le_const fun v => ih (fun w => f (Fin.cons (x v) w)) fun _ => bounded _
    have first := key_bit_near_uniform x g_bounded
    simp only [ex_unif_head_tail, Fin.comp_cons, Nat.cast_succ, add_one_mul]
    exact (abs_sub_le _ _ _).trans (add_le_add later first)

end

/-! ## The bias of a uniform key -/

/-- Lemma 15.8(a), by Chebyshev's inequality: the bias is the mean of independent uniform signs. -/
theorem pr_large_bias_le (L : Type) [Fintype L] [Nonempty L] {t : ℝ} (positive : 0 < t) :
    ((unif (L → F2)).pr fun x => t < |bias x|) ≤ 1 / (Fintype.card L * t ^ 2) := by
  let term (b : F2) : ℝ := 1 / Fintype.card L * sg b
  have sum (x : L → F2) : bias x = ∑ v, term (x v) := by simp only [bias, Law.ex_eq_sum, pr_unif_eq, term]
  have centered : (unif F2).ex term = 0 := by simp [ex_unif_F2, term, sg]
  have variance : ((unif (L → F2)).ex fun x => bias x ^ 2) = 1 / Fintype.card L := by
    simp only [sum]
    rw [pairwiseUniform_apply.ex_sum_sq centered]
    simp [ex_unif_F2, term, sg, sq]
  calc _ ≤ (unif (L → F2)).pr fun x => t ^ 2 ≤ bias x ^ 2 :=
        Law.pr_mono _ fun x large => by rw [← sq_abs (bias x)]; gcongr
    _ ≤ ((unif (L → F2)).ex fun x => bias x ^ 2) / t ^ 2 := Law.pr_ge_le _ (fun _ => sq_nonneg _) (by positivity)
    _ = _ := by rw [variance, div_div]

/-- **Lemma 15.8.** -/
theorem bias_bounds : BiasBounds := by
  refine ⟨fun u t positive => ?_, fun u k P x (balanced : _ = _) => ?_, fun u k x w unbiased => ?_⟩
  · simpa using pr_large_bias_le (V u) positive
  · -- On uniform bits the predicate has mean sign zero.
    have near := key_bits_near_uniform x (fun w => sg (P w)) fun w => by unfold sg; split_ifs <;> simp
    rwa [balanced, sub_zero] at near
  · -- The k positions are independent, and each reads the right bit with probability at least 1/4.
    rw [← one_div_pow]
    refine (pow_le_pr_forall_mem (E := fun i v => x v = w i) (W := univ) (by simp) (by norm_num) (by norm_num)
      fun i _ => quarter_le_pr_key_bit unbiased (w i)).trans ?_
    exact Law.pr_mono _ fun a right => funext fun i => right i (mem_univ i)

end AnyPredicate
