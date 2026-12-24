import LovaszSchrijver.Cells.Arrays
import Shared.Probability.Fourier.Hypercontractivity

/-!
# A fixed function knows little about the marked entries

Average a function of arrays of bits over the decoys. A character survives only if all of its positions are marked, and each
position is marked with probability `1 / L`. So the average is close to the overall mean. By the hypercontractive
inequality, it follows as well that a small set stays small (Lemma 4.2).
-/

noncomputable section

namespace LSLowerBound.Arrays
open Finset Cube

open Classical in
theorem keep_chi {Pos : Type} [Finite Pos] (Q : Set Pos) (U : Finset Pos) (a : Pos → Bool) :
    keep Q (chi U) a = (if ∀ p ∈ U, p ∈ Q then 1 else 0) * chi U a := by
  have factors : keep Q (chi U) a = ∏ p ∈ U, (unif Bool).ex fun b => bitSign (if p ∈ Q then a p else b) := by
    rw [keep, unif_fun]
    exact Law.ex_pi_prod_finset (fun _ => unif Bool) U fun p b => bitSign (if p ∈ Q then a p else b)
  rw [factors]
  split_ifs with h
  · exact (prod_congr rfl fun p hp => by simp [h p hp]).trans (one_mul _).symm
  · obtain ⟨p, hp, out⟩ : ∃ p ∈ U, p ∉ Q := by simpa using h
    exact (prod_eq_zero hp (by simp only [ite_eq_right out, ex_unif_bitSign])).trans (zero_mul _).symm

variable {J P : Type} [Fintype J] [Fintype P] [Nonempty P]

/-- The chance that all of the positions in `U` are marked. -/
theorem pr_marked_le (U : Finset (J × P)) :
    ((unif (J → P)).pr fun i => ∀ p ∈ U, p ∈ point i) ≤ (1 / Fintype.card P) ^ #U := by
  classical
  by_cases possible : ∃ i₀ : J → P, ∀ p ∈ U, i₀ p.1 = p.2
  · obtain ⟨i₀, h₀⟩ := possible
    calc _ ≤ (unif (J → P)).pr fun i => ∀ j ∈ U.image Prod.fst, i j = i₀ j :=
          Law.pr_mono _ fun i h => forall_mem_image.2 fun p hp => Eq.trans (h p hp) (h₀ p hp).symm
      _ = ∏ j ∈ U.image Prod.fst, (unif P).pr (· = i₀ j) := by
          rw [unif_fun]
          exact Law.pr_pi_forall_mem (fun _ => unif P) _ fun j p => p = i₀ j
      _ = _ := by
          simp only [pr_unif_eq, prod_const]
          rw [card_image_of_injOn fun p hp q hq e => Prod.ext e (by rw [← h₀ p hp, ← h₀ q hq, e])]
  · exact (Law.pr_eq_zero _ fun i h => possible ⟨i, h⟩).trans_le (by positivity)

/-- Averaging over the decoys damps each character by a factor `1 / L` for each of its positions. -/
theorem ex_planted_sq_le (f : (J × P → Bool) → ℝ) :
    ((unif (J → P × Bool)).ex fun m => (planted m).ex f ^ 2) ≤ ∑ U, (1 / Fintype.card P) ^ #U * coeff f U ^ 2 := by
  classical
  have surviving (i : J → P) : ((unif (J × P → Bool)).ex fun a => keep (point i) f a ^ 2) =
      ∑ U, (if ∀ p ∈ U, p ∈ point i then 1 else 0) * coeff f U ^ 2 := by
    have expand : keep (point i) f = fun a => ∑ U, (coeff f U * if ∀ p ∈ U, p ∈ point i then 1 else 0) * chi U a := by
      funext a
      rw [keep, Law.ex_congr _ fun b => (sum_coeff_mul_chi f _).symm, Law.ex_sum]
      refine sum_congr rfl fun U _ => ?_
      rw [Law.ex_const_mul, mul_assoc]
      exact congrArg _ ((keep_chi (point i) U a).trans (by congr))
    rw [← parseval, expand]
    exact sum_congr rfl fun U _ => by rw [coeff_sum_mul_chi]; split_ifs <;> simp
  rw [← ex_marked]
  simp only [ex_planted_marked, surviving, Law.ex_sum, Law.ex_mul_const, ← Law.pr_eq]
  exact sum_le_sum fun U _ => mul_le_mul_of_nonneg_right (pr_marked_le U) (sq_nonneg _)

/-- The average over the decoys is close to the mean. -/
theorem planted_variance_le (f : (J × P → Bool) → ℝ) :
    ((unif (J → P × Bool)).ex fun m => ((planted m).ex f - (unif (J × P → Bool)).ex f) ^ 2) ≤
      1 / Fintype.card P * (unif (J × P → Bool)).ex fun a => f a ^ 2 := by
  classical
  have centered := ex_planted_sq_le fun a => f a - (unif (J × P → Bool)).ex f
  simp only [Law.ex_sub, Law.ex_const] at centered
  rw [← parseval f, mul_sum]
  refine centered.trans (sum_le_sum fun U _ => ?_)
  rw [coeff_sub, coeff_const]
  split_ifs with empty
  · rw [empty, coeff_empty, sub_self, zero_pow two_ne_zero, mul_zero]
    positivity
  · rw [sub_zero]
    refine mul_le_mul_of_nonneg_right (pow_le_of_le_one (by positivity) ?_ (by simpa using empty)) (sq_nonneg _)
    exact div_le_one_of_le₀ (Nat.one_le_cast.2 Fintype.card_pos) (by positivity)

/-- A small set stays small. -/
theorem planted_small (hP : 3 ≤ Fintype.card P) (A : (J × P → Bool) → Prop) :
    ((unif (J → P × Bool)).ex fun m => (planted m).pr A ^ 2) ≤
      (unif (J × P → Bool)).pr A * √((unif (J × P → Bool)).pr A) := by
  classical
  calc _ ≤ _ := ex_planted_sq_le fun a => if A a then 1 else 0
    _ ≤ ∑ U, (1 / 3) ^ #U * coeff (fun a => if A a then 1 else 0) U ^ 2 := by gcongr; exact_mod_cast hP
    _ ≤ (unif (J × P → Bool)).pr A ^ (3 / 2 : ℝ) :=
      small_set_expansion_third (fun _ => by split_ifs <;> simp) fun _ => by split_ifs <;> simp
    _ = _ := by
      rw [Real.sqrt_eq_rpow, show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add' (Law.pr_nonneg ..) (by norm_num),
        Real.rpow_one]

end LSLowerBound.Arrays
