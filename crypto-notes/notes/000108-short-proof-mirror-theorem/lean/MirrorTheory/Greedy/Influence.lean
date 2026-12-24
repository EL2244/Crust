import MirrorTheory.Greedy.Process
import MirrorTheory.Greedy.NonnegativeMatrices
/-!
# The matrices that measure influence (Section 4.2)

`L j x y` bounds the change in the probability that step `j` covers `x`, when the extra point `y` is covered before it. `Γ j`
adds up the chains of such changes through the steps after `j`.

A chain visits the steps in their order, so we take `1 + Γ j = (1 + L k) ⋯ (1 + L (j + 1))`. The paper bounds this finite product
by a geometric series, and both have line sums at most `1.16`.
-/
noncomputable section
open Finset Matrix

namespace MirrorTheory.Greedy
variable {Ω : Type} [DecidableEq Ω] (P : Greedy Ω) {i j : ℕ}

/-- The probability that set `j` contains a point. -/
def u (j : ℕ) (x : Ω) : ℝ := (P.μ j).pr (x ∈ ·)

/-- The probability that set `j` contains two points. -/
def Q (j : ℕ) : Matrix Ω Ω ℝ := of fun x y => (P.μ j).pr fun B => x ∈ B ∧ y ∈ B

/-- The same for two different points, and zero on the diagonal. -/
def K (j : ℕ) : Matrix Ω Ω ℝ := of fun x y => (P.μ j).pr fun B => x ∈ B ∧ y ∈ B.erase x

/-- The direct influence of one point on another in step `j`. -/
def L (j : ℕ) : Matrix Ω Ω ℝ := θ • P.K j + θ ^ 2 • vecMulVec (P.u j) (P.u j)

theorem u_nonneg (j : ℕ) (x : Ω) : 0 ≤ P.u j x := Law.pr_nonneg _ _

theorem Q_symm (j : ℕ) (x y : Ω) : P.Q j x y = P.Q j y x := Law.pr_congr _ fun _ => and_comm

theorem K_symm (j : ℕ) (x y : Ω) : P.K j x y = P.K j y x :=
  Law.pr_congr _ fun B => by rw [mem_erase, mem_erase, ne_comm]; tauto

theorem sum_load_le (j : ℕ) : ∑ i ∈ Ioc j P.k, P.load i ≤ P.κ' :=
  sum_le_sum_of_subset_of_nonneg (fun i hi => by simp only [mem_Ioc, mem_Icc] at hi ⊢; omega) fun i _ _ => P.load_nonneg i

variable [Fintype Ω]

/-- The influence of one point on another through all the steps after `j`. -/
def Γ (j : ℕ) : Matrix Ω Ω ℝ := if j < P.k then (1 + Γ (j + 1)) * P.L (j + 1) + Γ (j + 1) else 0
termination_by P.k - j

theorem Γ_of_lt (hj : j < P.k) : P.Γ j = (1 + P.Γ (j + 1)) * P.L (j + 1) + P.Γ (j + 1) := by rw [Γ, ite_eq_left hj]

/-- The chains, sorted by their first step. -/
theorem Γ_eq_sum (j : ℕ) : P.Γ j = ∑ i ∈ Ioc j P.k, (1 + P.Γ i) * P.L i := by
  by_cases hj : j < P.k
  · rw [← insert_Ioc_add_one_left_eq_Ioc hj, sum_insert (by simp), ← Γ_eq_sum (j + 1), P.Γ_of_lt hj]
  · rw [Γ, ite_eq_right hj, Ioc_eq_empty hj, sum_empty]
termination_by P.k - j

/-! ## Sums over a random set -/

theorem ex_sum_mem (j : ℕ) (ℓ : Ω → ℝ) : ((P.μ j).ex fun B => ∑ y ∈ B, ℓ y) = ℓ ⬝ᵥ P.u j := by
  simp only [dotProduct, u, Law.pr_eq, ← Law.ex_const_mul, ← Law.ex_sum]
  simp

theorem ex_sum_partners (j : ℕ) (x : Ω) (ℓ : Ω → ℝ) :
    ((P.μ j).ex fun B => if x ∈ B then ∑ y ∈ B.erase x, ℓ y else 0) = ∑ y, P.K j x y * ℓ y := by
  simp only [K, of_apply, Law.pr_eq, ← Law.ex_mul_const, ← Law.ex_sum]
  exact Law.ex_congr _ fun B => by by_cases h : x ∈ B <;> simp [h, -mem_erase, -sum_erase_eq_sub]

theorem ex_sum_pairs (j : ℕ) (F : Ω → Ω → ℝ) :
    ((P.μ j).ex fun B => ∑ x ∈ B, ∑ y ∈ B.erase x, F x y) = ∑ x, ∑ y, P.K j x y * F x y := by
  simp only [← ex_sum_partners, ← Law.ex_sum, sum_ite_mem, univ_inter]

/-! ## Their line sums -/

theorem sum_u (hj : j ≤ P.k) : ∑ x, P.u j x = P.n j := by
  have := P.ex_sum_mem j fun _ => 1
  rw [Law.ex_congr_support _ (ψ := fun _ => P.n j) fun B hB => by simp [P.card_eq j hj B hB]] at this
  simpa [dotProduct] using this.symm

theorem u_mul_n_le (hj : j ≤ P.k) (x : Ω) : P.u j x * P.n j ≤ P.load j :=
  (mul_le_mul_of_nonneg_right (P.point_le j hj x) (Nat.cast_nonneg _)).trans_eq (by rw [load]; ring)

theorem l2Norm_u_sq (hj : j ≤ P.k) : l2Norm (P.u j) ^ 2 ≤ P.load j := calc
  _ = ∑ x, P.u j x * P.u j x := (dotProduct_self_eq_l2Norm_sq _).symm
  _ ≤ ∑ x, P.n j / P.N * P.u j x := sum_le_sum fun x _ => mul_le_mul_of_nonneg_right (P.point_le j hj x) (P.u_nonneg j x)
  _ = _ := by rw [← mul_sum, P.sum_u hj, load]; ring

theorem lineSums_Q (hj : j ≤ P.k) : LineSums (P.Q j) (P.load j) := by
  refine .of_symm (P.Q_symm j) (fun _ _ => Law.pr_nonneg _ _) fun x => (P.u_mul_n_le hj x).trans_eq' ?_
  simp only [Q, u, of_apply, Law.pr_eq, ← Law.ex_mul_const, ← Law.ex_sum]
  exact Law.ex_congr_support _ fun B hB => by by_cases h : x ∈ B <;> simp [h, P.card_eq j hj B hB]

theorem sum_K (hj : j ≤ P.k) (x : Ω) : ∑ y, P.K j x y = P.u j x * (P.n j - 1) := by
  have := P.ex_sum_partners j x fun _ => 1
  simp only [mul_one] at this
  rw [← this, u, Law.pr_eq, ← Law.ex_mul_const]
  refine Law.ex_congr_support _ fun B hB => ?_
  split_ifs with h
  · rw [sum_erase_eq_sub h]; simp [P.card_eq j hj B hB]
  · simp

theorem lineSums_K (hj : j ∈ Icc 1 P.k) : LineSums (P.K j) (P.n j * (P.n j - 1) / P.N) := by
  refine .of_symm (P.K_symm j) (fun _ _ => Law.pr_nonneg _ _) fun x => ?_
  have : (2 : ℝ) ≤ P.n j := by exact_mod_cast (P.large j hj).1
  rw [P.sum_K (mem_Icc.1 hj).2, mul_div_right_comm]
  exact mul_le_mul_of_nonneg_right (P.point_le j (mem_Icc.1 hj).2 x) (by linarith)

theorem lineSums_L (hj : j ≤ P.k) : LineSums (P.L j) ((θ + θ ^ 2) * P.load j) := by
  have pairs : LineSums (P.K j) (P.load j) := .of_symm (P.K_symm j) (fun _ _ => Law.pr_nonneg _ _) fun x => by
    linarith [P.sum_K hj x, P.u_mul_n_le hj x, P.u_nonneg j x]
  have redrawn : LineSums (vecMulVec (P.u j) (P.u j)) (P.load j) :=
    .of_symm (fun _ _ => mul_comm _ _) (fun x y => mul_nonneg (P.u_nonneg j x) (P.u_nonneg j y)) fun x => by
      simpa only [vecMulVec_apply, ← mul_sum, P.sum_u hj] using P.u_mul_n_le hj x
  rw [add_mul]
  exact (pairs.smul (by norm_num)).add (redrawn.smul (by norm_num))

/-- Each round of changes is a small fraction of the last, so all the chains together are small. -/
theorem lineSums_Γ (j : ℕ) : LineSums (P.Γ j) 0.16 := by
  rw [Γ_eq_sum]
  refine (LineSums.sum fun i hi => have := mem_Ioc.1 hi; (LineSums.one.add (lineSums_Γ i)).mul (P.lineSums_L this.2)).mono ?_
  rw [← mul_sum, ← mul_sum]
  linarith [P.sum_load_le j, P.κ'_le]
termination_by P.k - j

theorem lineSums_one_add_Γ (j : ℕ) : LineSums (1 + P.Γ j) 1.16 := (LineSums.one.add (P.lineSums_Γ j)).mono (by norm_num)

theorem Γ_below (j : ℕ) : Below (P.Γ j) (P.Γ 0) := fun x y => by
  refine ⟨(P.lineSums_Γ j).nonneg x y, ?_⟩
  rw [P.Γ_eq_sum j, P.Γ_eq_sum 0, Matrix.sum_apply, Matrix.sum_apply]
  exact sum_le_sum_of_subset_of_nonneg (Ioc_subset_Ioc_left j.zero_le) fun i hi _ =>
    ((P.lineSums_one_add_Γ i).mul (P.lineSums_L (mem_Ioc.1 hi).2)).nonneg x y

end MirrorTheory.Greedy
