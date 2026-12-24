import SecretSBoxes.Basic
import Shared.LinearAlgebra.OperatorNorm

/-!
# Two S-boxes read the same message (Lemma 10.1)

Run one uniform message under `S` and under `T`. The position that `S` reads next is uniform whatever came before, so the
difference of the two states takes a random walk. Its transition matrix is doubly stochastic, and so the distance of the
walk from uniform is governed by the powers of the matrix `Δ` that is left when the uniform part is subtracted.
-/

noncomputable section
namespace SecretSBoxes.LowDegree
open Complexity Mac

variable {w r : ℕ}

/-- The matrix `Δ`: the probability that one more word turns the difference `d` into `d'`, less `1 / N`. -/
def deviation (S T : SBox w) : Matrix (Word w) (Word w) ℝ :=
  Matrix.of fun d d' => (unif (Word w)).pr (fun v => S v + T (v + d) = d') - 1 / N w

variable (S T : SBox w)

/-- The walk is doubly stochastic, because for each `v` the new difference determines the old one. -/
theorem sum_deviation (d' : Word w) : ∑ d, deviation S T d d' = 0 := by
  have backwards (v d : Word w) : S v + T (v + d) = d' ↔ d = v + T.symm (S v + d') := by
    rw [Word.add_eq_iff, ← Equiv.eq_symm_apply, Word.add_eq_iff]
  have total : ∑ d, (unif (Word w)).pr (fun v => S v + T (v + d) = d') = 1 := by
    simp only [backwards, Law.pr_eq, ← Law.ex_sum]
    simp
  simp only [deviation, Matrix.of_apply, Finset.sum_sub_distrib, total]
  simp

/-- One step of the walk, from the states `a` and `b`. -/
theorem pr_step (a b d' : Word w) :
    (unif (Word w)).pr (fun x => S (a + x) + T (b + x) = d') = 1 / N w + deviation S T (a + b) d' := by
  rw [deviation, Matrix.of_apply, add_sub_cancel, ← pr_unif_comp (law_add_left a)]
  refine Law.pr_congr _ fun v => ?_
  rw [add_add_cancel_left, show b + (a + v) = v + (a + b) by abel]

/-- The last word of a message moves the difference of the tags by one step. -/
theorem pr_last_word (d' : Word w) :
    (unif (Message (r + 1) w)).pr (fun x => tag S x + tag T x = d') =
      1 / N w + (unif (Message r w)).ex fun x => deviation S T (tag S x + tag T x) d' := by
  have last (R : Table w) (x : Message r w) (v : Word w) : tag R (Fin.snoc x v) = R (tag R x + v) := by
    simp [tag, Fin.foldl_succ_last]
  rw [unif_pi fun _ : Fin (r + 1) => Word w, Law.pi_finSnoc, ← unif_pi fun _ : Fin r => Word w]
  simp only [Law.pr_bind, Law.pr_map, last, pr_step, Law.ex_add, Law.ex_const]

/-- The distribution of the difference of the two tags. -/
theorem pr_difference (d' : Word w) :
    (unif (Message (r + 1) w)).pr (fun x => tag S x + tag T x = d') = 1 / N w + (deviation S T ^ (r + 1)) 0 d' := by
  induction r generalizing d' with
  | zero =>
    rw [pr_last_word]
    simp [tag]
  | succ r ih =>
    rw [pr_last_word, ← Law.ex_map _ (fun x => tag S x + tag T x) (deviation S T · d'), Law.ex_eq_sum_mass]
    simp only [Law.mass_map, ih, add_mul, Finset.sum_add_distrib, ← Finset.mul_sum, sum_deviation]
    rw [mul_zero, zero_add, pow_succ _ (r + 1), Matrix.mul_apply]

/-- **Lemma 10.1.** Two S-boxes give the same tag to very nearly one message in `N`, if `Δ` is small. -/
theorem abs_agreement_le (hr : 0 < r) :
    |N w * (unif (Message r w)).pr (fun x => tag S x = tag T x) - 1| ≤ N w * (deviation S T).opNorm ^ r := by
  obtain ⟨r, rfl⟩ : ∃ n, r = n + 1 := ⟨r - 1, by omega⟩
  have pos : (0 : ℝ) < N w := by exact_mod_cast N_pos w
  have same := pr_difference (r := r) S T 0
  simp only [LinearBits.add_eq_zero] at same
  rw [same, mul_add, mul_one_div_cancel pos.ne', add_sub_cancel_left, abs_mul, abs_of_pos pos]
  gcongr
  exact (Matrix.norm_apply_le_opNorm (deviation S T ^ (r + 1)) 0 0).trans (Matrix.opNorm_pow_le _ _)

end SecretSBoxes.LowDegree
