import MirrorTheory.Greedy.Influence
/-!
# The Frobenius norm counts repeated differences (first half of Lemma 4.5)

The squared entries of `∑ K i` count the pairs of points that two sets share. So they are bounded by the two gains, the head start
`m` and the repeats `γ`. With the weights `1 / √(w i)`, each set counts according to its own size.
-/
noncomputable section
open Finset Matrix

namespace MirrorTheory.Greedy
variable {Ω : Type} [DecidableEq Ω] (P : Greedy Ω) {i j : ℕ}

/-- `P.weighted P.K` and `P.weighted P.L` are the paper's `K*` and `L*`. -/
def weighted (A : ℕ → Matrix Ω Ω ℝ) : Matrix Ω Ω ℝ := ∑ i ∈ Icc 1 P.k, (√(P.w i))⁻¹ • A i

theorem w_pos (hi : i ∈ Icc 1 P.k) : 0 < P.w i := by linarith [(P.large i hi).2]

/-- The sets after `j` have weights at least `1 / √(w j)`. -/
theorem sum_below_weighted {A : ℕ → Matrix Ω Ω ℝ} (nonneg : ∀ i ≤ P.k, ∀ x y, 0 ≤ A i x y) (j : ℕ) :
    Below (∑ i ∈ Ioc j P.k, A i) (√(P.w j) • P.weighted A) := fun x y => by
  have later : Ioc j P.k ⊆ Icc 1 P.k := fun i hi => by simp only [mem_Ioc, mem_Icc] at hi ⊢; omega
  simp only [weighted, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, mul_sum, ← mul_assoc]
  refine ⟨sum_nonneg fun i hi => nonneg i (mem_Ioc.1 hi).2 x y, le_trans (sum_le_sum fun i hi => ?_)
    (sum_le_sum_of_subset_of_nonneg later fun i hi _ => mul_nonneg (by positivity) (nonneg i (mem_Icc.1 hi).2 x y))⟩
  exact le_mul_of_one_le_left (nonneg i (mem_Ioc.1 hi).2 x y) ((one_le_div (Real.sqrt_pos.2 (P.w_pos (later hi)))).2
    (Real.sqrt_le_sqrt (P.w_sorted i (mem_Ioc.1 hi).2 j (mem_Ioc.1 hi).1)))

theorem sum_sum_of_symm {F : ℕ → ℕ → ℝ} (symm : ∀ i j, F i j = F j i) (k : ℕ) :
    ∑ i ∈ Icc 1 k, ∑ j ∈ Icc 1 k, F i j = ∑ i ∈ Icc 1 k, (2 * ∑ j ∈ Ico 1 i, F i j + F i i) := by
  induction k with
  | zero => simp
  | succ k ih =>
    simp only [sum_Icc_succ_top (Nat.le_add_left 1 k), ← ih]
    rw [sum_add_distrib, Ico_add_one_right_eq_Icc]
    simp only [symm _ (k + 1)]
    ring

variable [Fintype Ω]

/-- The trace of `K i * K j`: the mean number of ordered pairs of points that independent copies of the two sets share. -/
def sharedPairs (i j : ℕ) : ℝ := ∑ x, ∑ y, P.K i x y * P.K j x y

/-- By (Intersection), each collision that two sets save accounts for at most `w i` shared pairs. -/
theorem sharedPairs_le (hi : i ≤ P.k) (hj : j ∈ Ico 1 i) : P.sharedPairs i j ≤ P.w i * P.repeats i j := by
  rw [sharedPairs, ← P.ex_sum_pairs i fun x y => P.K j x y]
  simp only [repeats, K, of_apply, Law.pr_eq, ← Law.ex_sum, ← Law.ex_const_mul]
  refine Law.ex_mono_support _ fun S hS => Law.ex_mono_support _ fun B hB => ?_
  calc _ = ∑ x ∈ S, if x ∈ B then ((#(S ∩ B) - 1 : ℕ) : ℝ) else 0 := sum_congr rfl fun x hx => by
        by_cases h : x ∈ B
        · rw [ite_eq_left h, ← card_erase_of_mem (mem_inter.2 ⟨hx, h⟩), sum_boole]
          congr 2; ext y; simp only [mem_filter, mem_erase, mem_inter]; tauto
        · simp [h]
    _ ≤ _ := by
        rw [sum_ite_mem, sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (P.intersection i hi j hj S hS B hB) (Nat.cast_nonneg _)

/-- By (Codegree), the pairs that a set shares with a copy of itself are bounded by its head start. -/
theorem sharedPairs_self_le (hi : i ∈ Icc 1 P.k) : P.sharedPairs i i ≤ P.w i * (P.n i * (P.n i - 1) / P.N) := by
  have entry (x y : Ω) : P.K i x y ≤ P.w i / P.N := by
    obtain rfl | ne := eq_or_ne x y
    · simpa [K] using (div_pos (P.w_pos hi) P.N_pos).le
    · exact (Law.pr_mono _ fun B h => ⟨h.1, mem_of_mem_erase h.2⟩).trans (P.codegree i hi x y ne)
  calc _ ≤ ∑ x, ∑ y, P.w i / P.N * P.K i x y :=
        sum_le_sum fun x _ => sum_le_sum fun y _ => mul_le_mul_of_nonneg_right (entry x y) (Law.pr_nonneg _ _)
    _ = _ := by simp only [← mul_sum, P.sum_K (mem_Icc.1 hi).2, ← sum_mul, P.sum_u (mem_Icc.1 hi).2]; ring

theorem frobeniusNorm_weighted_K : (P.weighted P.K).frobeniusNorm ≤ √(2 * P.γ + P.m) := by
  have expand : (P.weighted P.K).frobeniusNorm ^ 2 =
      ∑ i ∈ Icc 1 P.k, ∑ j ∈ Icc 1 P.k, P.sharedPairs i j / (√(P.w i) * √(P.w j)) := by
    simp only [frobeniusNorm_sq_real, sharedPairs, ← Fintype.sum_prod_type']
    simp only [weighted, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, sq, sum_mul_sum, sum_div]
    exact sum_comm.trans (sum_congr rfl fun i _ => sum_comm.trans (sum_congr rfl fun j _ => sum_congr rfl fun _ _ => by ring))
  refine (le_abs_self _).trans (Real.abs_le_sqrt ?_)
  rw [expand, sum_sum_of_symm fun i j => by simp only [sharedPairs, mul_comm], γ, m, mul_sum, sum_div, ← sum_add_distrib]
  refine sum_le_sum fun i hi => ?_
  have pos := P.w_pos hi
  refine add_le_add (mul_le_mul_of_nonneg_left ?_ zero_le_two) ?_
  · refine le_trans (sum_le_sum fun j hj => ?_)
      (sum_le_sum_of_subset_of_nonneg (fun j hj => mem_range.2 (mem_Ico.1 hj).2) fun j _ _ => P.repeats_nonneg i j)
    have : P.w i ≤ √(P.w i) * √(P.w j) := (Real.mul_self_sqrt pos.le).ge.trans
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (P.w_sorted i (mem_Icc.1 hi).2 j (mem_Ico.1 hj).2)) (Real.sqrt_nonneg _))
    rw [div_le_iff₀' (pos.trans_le this)]
    exact (P.sharedPairs_le (mem_Icc.1 hi).2 hj).trans (mul_le_mul_of_nonneg_right this (P.repeats_nonneg i j))
  · rw [Real.mul_self_sqrt pos.le, div_le_iff₀' pos]
    exact P.sharedPairs_self_le hi

theorem frobeniusNorm_weighted_L : (P.weighted P.L).frobeniusNorm ≤ 1.352 * √(2 * P.γ + P.m) := by
  have split : P.weighted P.L = θ • P.weighted P.K + θ ^ 2 • P.weighted fun i => vecMulVec (P.u i) (P.u i) := by
    simp only [weighted, L, smul_add, sum_add_distrib, smul_sum, smul_smul, mul_comm]
  have redrawn := calc (P.weighted fun i => vecMulVec (P.u i) (P.u i)).frobeniusNorm
    _ ≤ ∑ i ∈ Icc 1 P.k, (√2)⁻¹ * P.load i := (frobeniusNorm_sum_le _ _).trans (sum_le_sum fun i hi => by
        rw [frobeniusNorm_real_smul, frobeniusNorm_vecMulVec, ← sq, abs_of_nonneg (by positivity)]
        exact mul_le_mul (inv_anti₀ (by positivity) (Real.sqrt_le_sqrt (P.large i hi).2)) (P.l2Norm_u_sq (mem_Icc.1 hi).2)
          (sq_nonneg _) (by positivity))
    _ = (√2)⁻¹ * P.κ' := (mul_sum _ _ _).symm
  have small : 4 * ((√2)⁻¹ * P.κ') ≤ √(2 * P.γ + P.m) := by
    refine (le_abs_self _).trans (Real.abs_le_sqrt ?_)
    rw [mul_pow, mul_pow, inv_pow, Real.sq_sqrt zero_le_two]
    linarith [mul_le_mul P.κ'_le P.κ'_le_m P.κ'_nonneg (by norm_num), P.γ_nonneg]
  rw [split]
  refine (frobeniusNorm_add_le _ _).trans ?_
  rw [frobeniusNorm_real_smul, frobeniusNorm_real_smul, abs_of_pos (by norm_num), abs_of_pos (by norm_num)]
  linarith [P.frobeniusNorm_weighted_K, Real.sqrt_nonneg (2 * P.γ + P.m)]

end MirrorTheory.Greedy
