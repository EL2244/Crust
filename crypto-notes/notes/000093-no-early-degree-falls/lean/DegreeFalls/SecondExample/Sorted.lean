import Mathlib

/-!
# Counting monomials up to the order of the copies

The monomials of degree `eⱼ` in the `j`-th copy of `n` variables number at most `nᵇ / ∏ eⱼ!`, where `b = ∑ eⱼ`. If the
copies are sorted by their degrees, then the sum of `1 / ∏ eⱼ!` over all `e` is less than `3`.
-/

namespace DegreeFalls.SecondExample
open Finset Nat

open Classical in
/-- The ways to divide the degree `b` between `κ` copies, in decreasing order. -/
noncomputable def sortedDegrees (κ b : ℕ) : Finset (Fin κ → ℕ) := {e ∈ Nat.antidiagonalTuple κ b | Antitone e}

@[simp] theorem mem_sortedDegrees {κ b : ℕ} {e : Fin κ → ℕ} : e ∈ sortedDegrees κ b ↔ ∑ c, e c = b ∧ Antitone e := by
  simp [sortedDegrees, Nat.mem_antidiagonalTuple]

theorem sortedDegrees_zero (κ : ℕ) : sortedDegrees κ 0 = {0} := by
  simpa [sortedDegrees, Nat.antidiagonalTuple_zero_right] using! antitone_const

theorem exists_comp_mem_sortedDegrees {κ : ℕ} (e : Fin κ → ℕ) :
    ∃ σ : Equiv.Perm (Fin κ), e ∘ σ ∈ sortedDegrees κ (∑ c, e c) :=
  ⟨_, mem_sortedDegrees.2 ⟨Equiv.sum_comp _ e, Tuple.monotone_sort (OrderDual.toDual ∘ e)⟩⟩

/-- If no degree exceeds `J + 1`, then the sum is at most `1 / 0! + … + 1 / J!`. Indeed, a first degree `i + 1`
contributes `1 / (i + 1)!`, and by induction the others contribute at most `i + 1`. -/
private theorem sum_inv_factorial_le (κ b J : ℕ) :
    ∑ e ∈ sortedDegrees κ b with ∀ c, e c ≤ J + 1, ∏ c, ((e c)! : ℝ)⁻¹ ≤ ∑ i ∈ range (J + 1), (i ! : ℝ)⁻¹ := by
  have no_degree {κ J : ℕ} {A : Finset (Fin κ → ℕ)} (sub : A ⊆ {0}) :
      ∑ e ∈ A, ∏ c, ((e c)! : ℝ)⁻¹ ≤ ∑ i ∈ range (J + 1), (i ! : ℝ)⁻¹ :=
    (sum_le_sum_of_subset_of_nonneg sub fun _ _ _ => by positivity).trans (by simp [sum_range_succ', sum_nonneg])
  induction κ generalizing b J with
  | zero => exact no_degree fun _ _ => mem_singleton.2 (Subsingleton.elim _ _)
  | succ κ ih =>
    obtain rfl | pos := b.eq_zero_or_pos
    · exact no_degree ((filter_subset _ _).trans (sortedDegrees_zero _).le)
    let others (i : ℕ) := {e ∈ sortedDegrees κ (b - (i + 1)) | ∀ c, e c ≤ i + 1}
    have split : {e ∈ sortedDegrees (κ + 1) b | ∀ c, e c ≤ J + 1} ⊆
        ((range (J + 1)).sigma others).image fun p => Fin.cons (p.1 + 1) p.2 := fun e he => by
      obtain ⟨⟨total, sorted⟩, bound⟩ : (∑ c, e c = b ∧ Antitone e) ∧ ∀ c, e c ≤ J + 1 := by simpa using he
      obtain ⟨i, first⟩ := exists_eq_add_one_of_ne_zero (n := e 0) fun zero =>
        pos.ne' (total ▸ sum_eq_zero fun c _ => Nat.le_zero.1 (zero ▸ sorted c.zero_le))
      rw [Fin.sum_univ_succ, first] at total
      refine mem_image.2 ⟨⟨i, Fin.tail e⟩, ?_, first ▸ Fin.cons_self_tail e⟩
      simp only [others, mem_sigma, mem_range, mem_filter, mem_sortedDegrees]
      exact ⟨first.ge.trans (bound 0), ⟨Nat.eq_sub_of_add_eq' total, sorted.comp_monotone Fin.strictMono_succ.monotone⟩,
        fun c => first ▸ sorted c.succ.zero_le⟩
    grw [split, sum_image_le_of_nonneg fun _ _ => by positivity, sum_sigma]
    refine sum_le_sum fun i _ => ?_
    calc _ = ((i + 1)! : ℝ)⁻¹ * ∑ e ∈ others i, ∏ c, ((e c)! : ℝ)⁻¹ := by
          simp only [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, mul_sum]
      _ ≤ ((i + 1)! : ℝ)⁻¹ * ∑ _j ∈ range (i + 1), 1 := by
          gcongr _ * ?_
          exact (ih _ i).trans (sum_le_sum fun j _ => cast_inv_le_one _)
      _ = (i ! : ℝ)⁻¹ := by simp [factorial_succ, field]

private theorem sum_prod_choose_le (κ n b : ℕ) : ∑ e ∈ sortedDegrees κ b, ∏ c, n.choose (e c) ≤ 3 * n ^ b := by
  have small := sum_inv_factorial_le κ b b
  rw [filter_true_of_mem fun e he c =>
    le_succ_of_le ((mem_sortedDegrees.1 he).1 ▸ single_le_sum_of_canonicallyOrdered (mem_univ c))] at small
  have three : ∑ i ∈ range (b + 1), (i ! : ℝ)⁻¹ ≤ 3 := by
    simpa using (Real.sum_le_exp_of_nonneg zero_le_one (b + 1)).trans Real.exp_one_lt_three.le
  rify
  grw [← three, ← small, sum_mul]
  refine sum_le_sum fun e he => ?_
  rw [← (mem_sortedDegrees.1 he).1, ← prod_pow_eq_pow_sum, ← prod_mul_distrib]
  gcongr with c
  exact (choose_le_pow_div _ _).trans_eq (div_eq_inv_mul _ _)

/-- The number of monomials of degree at most `b` whose copies are sorted. -/
theorem sum_sortedDegrees_le (κ n b : ℕ) :
    ∑ b₀ ∈ range (b + 1), ∑ e ∈ sortedDegrees κ b₀, ∏ c, n.choose (e c) + 2 ≤ 3 * (n + 1) ^ b := by
  induction b with
  | zero => simp [sortedDegrees_zero]
  | succ b ih =>
    grw [sum_range_succ, add_right_comm, ih, sum_prod_choose_le, Nat.pow_succ n, Nat.pow_le_pow_left n.le_succ b]
    grind

end DegreeFalls.SecondExample
