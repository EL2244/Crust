import MirrorTheory.Greedy.Forecasts
import MirrorTheory.Greedy.RepeatedDifferences
/-!
# The loss is a trace, and the gains bound it (Lemma 4.5)

The main part of the loss is the trace of a product of five matrices, which counts triangles and longer cycles. We take the
Frobenius norm for two of the factors and the operator norm for the others.
-/
noncomputable section
open Finset Matrix

namespace MirrorTheory.Greedy
variable {Ω : Type} [DecidableEq Ω] (P : Greedy Ω) {i j : ℕ}

/-- The expected number of sets after `j` through two different points. -/
def laterK (j : ℕ) : Matrix Ω Ω ℝ := ∑ i ∈ Ioc j P.k, P.K i

variable [Fintype Ω]

/-- The weight of the cycles that leave set `j`, pass through later sets, and return. -/
def cycles (j : ℕ) : ℝ := (P.Q j * ((1 + (1 / 2 : ℝ) • P.Γ j)ᵀ * P.laterK j * P.Γ j)).trace

theorem lineSums_laterK (j : ℕ) : LineSums (P.laterK j) P.m := by
  have later : Ioc j P.k ⊆ Icc 1 P.k := fun i hi => by simp only [mem_Ioc, mem_Icc] at hi ⊢; omega
  refine (LineSums.sum fun i hi => P.lineSums_K (later hi)).mono ?_
  rw [m, sum_div]
  refine sum_le_sum_of_subset_of_nonneg later fun i hi _ => ?_
  have : (2 : ℝ) ≤ P.n i := by exact_mod_cast (P.large i hi).1
  exact div_nonneg (mul_nonneg (by linarith) (by linarith)) P.N_pos.le

theorem ex_linear (j : ℕ) (y : Ω → ℝ) : ((P.μ j).ex fun B => ind B ⬝ᵥ y) = P.u j ⬝ᵥ y := by
  simp only [dotProduct, Law.ex_sum, Law.ex_mul_const, u, Law.pr_eq, ind_apply]

theorem ex_quadratic (j : ℕ) (A : Matrix Ω Ω ℝ) : ((P.μ j).ex fun B => ind B ⬝ᵥ A *ᵥ ind B) = (P.Q j * A).trace := by
  rw [trace_mul_comm]
  simp only [trace, diag_apply, Matrix.mul_apply, Q, of_apply, Law.pr_eq, ← Law.ex_const_mul, ← Law.ex_sum, dotProduct, mulVec,
    mul_sum]
  exact Law.ex_congr _ fun B => sum_congr rfl fun x _ => sum_congr rfl fun y _ => by
    by_cases hx : x ∈ B <;> simp [ind_apply, hx]

/-- Formula (4.4), for the loss that one step causes for all the later sets. -/
theorem sum_loss_eq (j : ℕ) : ∑ i ∈ Ioc j P.k, P.loss i j = P.cycles j + (θ + θ ^ 2 / 2) * (P.v j ⬝ᵥ P.laterK j *ᵥ P.v j) := by
  have adjoint (A : Matrix Ω Ω ℝ) (x y : Ω → ℝ) : x ⬝ᵥ Aᵀ *ᵥ y = A *ᵥ x ⬝ᵥ y := by rw [dotProduct_mulVec, vecMul_transpose]
  have symm (x y : Ω → ℝ) : x ⬝ᵥ P.laterK j *ᵥ y = y ⬝ᵥ P.laterK j *ᵥ x := by
    rw [dotProduct_comm, ← adjoint]
    congr 2; ext x y; simp only [laterK, transpose_apply, Matrix.sum_apply, P.K_symm _ x y]
  calc ∑ i ∈ Ioc j P.k, P.loss i j
      = (P.μ j).ex fun B => (ind B + (1 / 2 : ℝ) • P.ζ j B) ⬝ᵥ P.laterK j *ᵥ P.ζ j B := by
        simp only [laterK, sum_mulVec, dotProduct_sum, Law.ex_sum]
        refine sum_congr rfl fun i _ => (Law.ex_comm _ _ _).trans (Law.ex_congr _ fun B => (P.ex_sum_pairs i _).trans ?_)
        simp only [dotProduct, mulVec, mul_sum]
        exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => mul_left_comm _ _ _
    _ = (P.μ j).ex fun B => ind B ⬝ᵥ ((1 + (1 / 2 : ℝ) • P.Γ j)ᵀ * P.laterK j * P.Γ j) *ᵥ ind B
          + θ * (ind B ⬝ᵥ (1 + P.Γ j)ᵀ *ᵥ P.laterK j *ᵥ P.v j) + θ ^ 2 / 2 * (P.v j ⬝ᵥ P.laterK j *ᵥ P.v j) :=
        Law.ex_congr _ fun B => by
          simp only [← mulVec_mulVec, adjoint]
          simp only [ζ, add_mulVec, one_mulVec, smul_mulVec, mulVec_add, mulVec_smul, add_dotProduct, dotProduct_add,
            smul_dotProduct, dotProduct_smul, smul_eq_mul, symm (P.v j) (P.Γ j *ᵥ ind B)]
          ring
    _ = _ := by
        rw [Law.ex_add, Law.ex_add, Law.ex_const, Law.ex_const_mul, ex_quadratic, ex_linear, adjoint, ← v, ← cycles]
        ring

/-- The part of the loss that comes from the mean effect of a set. -/
theorem mean_loss_le (hj : j ≤ P.k) : P.v j ⬝ᵥ P.laterK j *ᵥ P.v j ≤ 1.16 ^ 2 * P.m * P.load j := by
  have := P.m_nonneg
  have length : l2Norm (P.v j) ≤ 1.16 * l2Norm (P.u j) := (P.lineSums_one_add_Γ j).l2Norm_mulVec_le (by norm_num) _
  calc _ ≤ P.m * l2Norm (P.v j) ^ 2 := (P.lineSums_laterK j).quadratic_le this _
    _ ≤ P.m * (1.16 * l2Norm (P.u j)) ^ 2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (l2Norm_nonneg _) length 2) this
    _ ≤ _ := by linarith [mul_le_mul_of_nonneg_left (P.l2Norm_u_sq hj) this]

/-- **The trace inequality.** -/
theorem sum_cycles_le (hk : 1 ≤ P.k) : ∑ j ∈ range (P.k + 1), P.cycles j ≤ 1.7 * (P.s * (2 * P.γ + P.m)) := by
  have le {j} (hj : j ∈ range (P.k + 1)) : j ≤ P.k := Nat.le_of_lt_succ (mem_range.1 hj)
  have w_nonneg {j} (hj : j ∈ range (P.k + 1)) : 0 ≤ P.w j := by linarith [P.two_le_w hk (le hj)]
  have half : LineSums (1 + (1 / 2 : ℝ) • P.Γ 0)ᵀ 1.08 :=
    ((LineSums.one.add ((P.lineSums_Γ 0).smul (by norm_num))).mono (by norm_num)).transpose
  have sets : LineSums (∑ j ∈ range (P.k + 1), P.w j • P.Q j) P.s :=
    (LineSums.sum fun j hj => (P.lineSums_Q (le hj)).smul (w_nonneg hj)).mono
      (by simp only [s, load, sum_div, mul_div_assoc, le_rfl])
  have chains (j : ℕ) : Below (P.Γ j) ((1 + P.Γ 0) * (√(P.w j) • P.weighted P.L)) := by
    refine .trans ?_ ((P.lineSums_one_add_Γ 0).below.mul (P.sum_below_weighted (fun i hi => (P.lineSums_L hi).nonneg) j))
    rw [P.Γ_eq_sum j, Finset.mul_sum]
    exact .sum fun i hi => (LineSums.one.below.add (P.Γ_below i)).mul (P.lineSums_L (mem_Ioc.1 hi).2).below
  have gains : 0 ≤ 2 * P.γ + P.m := by linarith [P.γ_nonneg, P.m_nonneg]
  calc ∑ j ∈ range (P.k + 1), P.cycles j
      ≤ ((∑ j ∈ range (P.k + 1), P.w j • P.Q j) * ((1 + (1 / 2 : ℝ) • P.Γ 0)ᵀ * P.weighted P.K) *
          ((1 + P.Γ 0) * P.weighted P.L)).trace := by
        rw [Finset.sum_mul, Finset.sum_mul, trace_sum]
        refine sum_le_sum fun j hj => ?_
        have first : Below (1 + (1 / 2 : ℝ) • P.Γ j)ᵀ (1 + (1 / 2 : ℝ) • P.Γ 0)ᵀ := fun x y =>
          LineSums.one.below.add ((P.Γ_below j).smul (by norm_num)) y x
        refine ((P.lineSums_Q (le hj)).below.mul ((first.mul
          (P.sum_below_weighted (A := P.K) (fun _ _ _ _ => Law.pr_nonneg _ _) j)).mul (chains j))).trace_le.trans_eq ?_
        simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul, Real.mul_self_sqrt (w_nonneg hj), Matrix.mul_assoc]
    _ ≤ P.s * (1.08 * √(2 * P.γ + P.m)) * (1.16 * (1.352 * √(2 * P.γ + P.m))) := trace_mul_le
        (sets.frobeniusNorm_mul_le (P.s_nonneg hk) (half.frobeniusNorm_mul_le (by norm_num) P.frobeniusNorm_weighted_K))
        ((P.lineSums_one_add_Γ 0).frobeniusNorm_mul_le (by norm_num) P.frobeniusNorm_weighted_L)
    _ = 1.08 * 1.16 * 1.352 * (P.s * (√(2 * P.γ + P.m) * √(2 * P.γ + P.m))) := by ring
    _ ≤ _ := by rw [Real.mul_self_sqrt gains]; linarith [mul_nonneg (P.s_nonneg hk) gains]

/-- **Lemma 4.5.** The whole loss is a fraction of order `s` of the gains. -/
theorem total_loss_le (hk : 1 ≤ P.k) :
    ∑ i ∈ Icc 1 P.k, ∑ j ∈ range i, P.loss i j ≤ P.s * (3.4 * P.γ + 2.81 * P.m) := by
  rw [sum_comm' (t' := range (P.k + 1)) (s' := fun j => Ioc j P.k) fun i j => by simp only [mem_Icc, mem_range, mem_Ioc]; omega]
  simp only [sum_loss_eq, sum_add_distrib, ← mul_sum]
  have means := sum_le_sum fun j (hj : j ∈ range (P.k + 1)) => P.mean_loss_le (Nat.le_of_lt_succ (mem_range.1 hj))
  rw [← mul_sum, ← κ] at means
  linarith [P.sum_cycles_le hk, mul_le_mul_of_nonneg_left (P.κ_le hk) P.m_nonneg, mul_nonneg (P.s_nonneg hk) P.m_nonneg]

end MirrorTheory.Greedy
