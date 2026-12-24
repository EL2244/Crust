import CipherToDecoding.Cipher.Chains
import Shared.LinearAlgebra.Estimates
import Shared.Probability.Bernoulli
import Shared.Probability.Fourier.Bias

/-!
# Unbiased bits fit no linear model

The last part of the proof of Theorem 17.2. A small random subset of the texts avoids all the errors with fair
probability. On that subset the bits must satisfy many parity checks, and each holds only about half of the time.
-/

namespace CipherToDecoding.LowerBound
open Complexity Finset Matrix

variable {I : Type} [Fintype I] [DecidableEq I] {ν : Law (I → F2)} {ε : ℝ}

/-- Every sum of a non-zero even number of the bits has bias at most `ε`. -/
def Unbiased (ν : Law (I → F2)) (ε : ℝ) : Prop := ∀ w, w ≠ 0 → ∑ i, w i = 0 → |ν.bias w| ≤ ε

/-! ## Models without errors -/

/-- Unbiased bits rarely agree exactly with a linear function of `N` features on many more than `N` texts. -/
theorem Unbiased.pr_exact_le (h : Unbiased ν ε) (hε : 0 ≤ ε) {N : ℕ} (X : Matrix I (Fin N) F2) (R : Finset I) :
    (ν.pr fun f => ∃ c, ∀ i ∈ R, f i = (X *ᵥ c) i) ≤ 2 ^ (N + 1) / 2 ^ #R + ε := by
  let cut (y : I → F2) : I → F2 := fun i => if i ∈ R then y i else 0
  have cut_zero (y) : cut y = 0 ↔ ∀ i ∈ R, y i = 0 := by simp [cut, funext_iff]
  -- add the constant feature, so that every parity check has even weight
  let A : Matrix I (Option (Fin N)) F2 := .of fun i o => o.elim 1 (X i)
  let check (y : I → F2) : ℝ := if cut y ᵥ* A = 0 then 1 else 0
  -- `hit f` is the probability that a random linear function agrees with `f` on `R`
  let hit (f : I → F2) : ℝ := (unif _).pr fun c => cut (f + A *ᵥ c) = 0
  have fourier (f) : hit f = (unif _).ex fun y => bitSign (cut y ⬝ᵥ f) * check y := by
    have adjoint (v y) : cut v ⬝ᵥ y = cut y ⬝ᵥ v := sum_congr rfl fun i _ => by simp only [cut]; split_ifs <;> ring
    simp only [hit, check, Law.pr_eq, ← Cube.ex_bitSign_dotProduct, ← Law.ex_const_mul]
    rw [Law.ex_comm]
    exact Law.ex_congr _ fun y => Law.ex_congr _ fun c => by
      rw [adjoint, dotProduct_add, bitSign_add, dotProduct_mulVec]
  have large : 1 / 2 ^ (N + 1) ≤ hit 0 :=
    le_trans (by simp [mass_unif]) (Law.mass_le_pr _ (a := 0) (by simp [cut_zero]))
  have pos : 0 < hit 0 := lt_of_lt_of_le (by positivity) large
  -- if one linear function agrees, then a whole coset of them does
  have coset (f) (agree : ∃ c, ∀ i ∈ R, f i = (X *ᵥ c) i) : hit 0 ≤ hit f := by
    obtain ⟨c₀, agree⟩ := agree
    refine le_trans (Law.pr_mono _ fun c zero => ?_)
      (pr_unif_comp (law_add_left fun o : Option (Fin N) => o.elim 0 c₀) fun c => cut (f + A *ᵥ c) = 0).le
    have same : A *ᵥ (fun o => o.elim 0 c₀) = X *ᵥ c₀ := by funext i; simp [A, mulVec, dotProduct]
    rw [zero_add] at zero
    exact (cut_zero _).2 fun i hi => by
      simp only [mulVec_add, same, Pi.add_apply, agree i hi, (cut_zero _).1 zero i hi, add_zero,
        CharTwo.add_self_eq_zero]
  -- on average, only the trivial check contributes much
  have mean : ν.ex hit ≤ 1 / 2 ^ #R + ε * hit 0 := by
    have trivial : ((unif (I → F2)).ex fun y => if cut y = 0 then 1 else 0) = 1 / 2 ^ #R := by
      rw [← Law.pr_eq, Law.pr_congr _ cut_zero, pr_zero_on]
    rw [ν.ex_congr fourier, Law.ex_comm, fourier, ← trivial, ← Law.ex_const_mul, ← Law.ex_add]
    refine Law.ex_mono _ fun y => ?_
    rw [Law.ex_mul_const, dotProduct_zero, bitSign_zero, one_mul]
    change ν.bias (cut y) * check y ≤ _
    simp only [check]
    split_ifs with dual zero
    · rw [zero, Law.bias_zero]; linarith
    · have even : ∑ i, cut y i = 0 := (sum_congr rfl fun i _ => (mul_one _).symm).trans (congrFun dual none)
      linarith [(abs_le.1 (h _ zero even)).2]
    all_goals norm_num
  refine ((ν.pr_mono coset).trans (ν.pr_ge_le (fun _ => Law.pr_nonneg _ _) pos)).trans
    ((div_le_iff₀ pos).2 (mean.trans ?_))
  rw [add_mul, div_mul_eq_mul_div]
  exact add_le_add (div_le_div_of_nonneg_right ((div_le_iff₀' (by positivity)).1 large) (pow_nonneg zero_le_two _))
    le_rfl

/-! ## Selecting each text with probability `p` -/

section Selection
variable {q : ℕ} {p : ℝ} (nonneg : 0 ≤ p) (half : p ≤ 1 / 2)
include nonneg half

/-- The selection may well miss a small set. -/
theorem le_pr_selection_misses (S : Finset (Fin q)) :
    Real.exp (-(2 * p * #S)) ≤ ((coin p).iid (Fin q)).pr fun b => ∀ i ∈ S, b i = false := by
  rw [Law.pr_pi_forall_mem _ _ fun _ b => b = false, prod_const,
    show (coin p).pr (· = false) = 1 - p by rw [Law.pr_eq, ex_coin nonneg (by linarith)]; simp]
  refine le_trans ?_ (pow_le_pow_left₀ (Real.exp_pos _).le (Real.exp_neg_two_mul_le_one_sub nonneg half) _)
  rw [← Real.exp_nat_mul]
  exact Real.exp_le_exp.2 (by linarith)

/-- It takes many texts from a large set. -/
theorem ex_inv_two_pow_selected_le {S : Finset (Fin q)} {k : ℕ} (mean : p * #S = 2 * k) :
    (((coin p).iid (Fin q)).ex fun b => 1 / 2 ^ #(S.filter (b ·))) ≤ 1 / 2 ^ k := by
  have product (b : Fin q → Bool) : (1 / 2 ^ #(S.filter (b ·)) : ℝ) = ∏ i ∈ S, if b i then 1 / 2 else 1 := by
    rw [← prod_filter, prod_const, _root_.one_div_pow]
  rw [Law.ex_congr _ product, Law.ex_pi_prod_finset _ _ fun _ (b : Bool) => if b then (1 / 2 : ℝ) else 1, prod_const,
    ex_coin nonneg (by linarith), ite_eq_left rfl, ite_eq_right Bool.false_ne_true]
  calc _ ≤ Real.exp (-(p / 2)) ^ #S := pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp (-(p / 2))]) _
    _ = 1 / Real.exp 1 ^ k := by
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, one_div, ← Real.exp_neg]
      exact congrArg _ (by linarith)
    _ ≤ _ := one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_left₀ zero_le_two (by linarith [Real.add_one_le_exp 1]) _)

end Selection

/-! ## Models with errors -/

/-- **The second half of Theorem 17.2.** A model with `N` coefficients and the error rate `η` fits unbiased bits with
probability at most `exp(8 η N) (2 ^ (1 - N) + ε)`. -/
theorem Unbiased.pr_fits_le {q : ℕ} {ν : Law (Fin q → F2)} (h : Unbiased ν ε) (hε : 0 ≤ ε) (M : LinearModel q)
    (pos : 0 < M.N) : ν.pr M.Fits ≤ Real.exp (8 * (M.η * M.N)) * (2 / 2 ^ M.N + ε) := by
  classical
  -- select about `4 N` of the kept texts
  obtain ⟨p, p_nonneg, p_half, mean⟩ : ∃ p : ℝ, 0 ≤ p ∧ p ≤ 1 / 2 ∧ p * #M.kept = 4 * M.N := by
    have enough : (8 * M.N : ℝ) ≤ #M.kept := by exact_mod_cast M.enough
    have pos : (0 : ℝ) < M.N := Nat.cast_pos.2 pos
    exact ⟨4 * M.N / #M.kept, div_nonneg (by linarith) (by linarith), (div_le_iff₀ (by linarith)).2 (by linarith),
      div_mul_cancel₀ _ (by linarith)⟩
  let Exact (b : Fin q → Bool) (f : Fin q → F2) := ∃ c, ∀ i ∈ M.kept.filter (b ·), f i = (M.features *ᵥ c) i
  have avoid (f) (fits : M.Fits f) : 1 ≤ Real.exp (8 * (M.η * M.N)) * ((coin p).iid (Fin q)).pr (Exact · f) := by
    obtain ⟨c, few⟩ := fits
    have miss := (le_pr_selection_misses p_nonneg p_half (M.kept.filter fun i => f i ≠ (M.features *ᵥ c) i)).trans <|
      Law.pr_mono _ (E' := (Exact · f)) fun b hb => ⟨c, fun i hi => not_not.1 fun ne => by
        simpa [(mem_filter.1 hi).2] using hb i (mem_filter.2 ⟨(mem_filter.1 hi).1, ne⟩)⟩
    refine le_trans ?_ (mul_le_mul_of_nonneg_left miss (Real.exp_pos _).le)
    rw [← Real.exp_add]
    exact Real.one_le_exp (by linarith [mul_le_mul_of_nonneg_left few p_nonneg, congrArg (M.η * ·) mean])
  have selected := ex_inv_two_pow_selected_le p_nonneg p_half (S := M.kept) (k := 2 * M.N) (by push_cast; linarith)
  refine (ν.pr_le_ex (fun _ => mul_nonneg (Real.exp_pos _).le (Law.pr_nonneg _ _)) avoid).trans ?_
  rw [Law.ex_const_mul]
  refine mul_le_mul_of_nonneg_left ((Law.ex_comm ν _ _).trans_le ?_) (Real.exp_pos _).le
  calc _ ≤ ((coin p).iid (Fin q)).ex fun b => 2 ^ (M.N + 1) * (1 / 2 ^ #(M.kept.filter (b ·))) + ε :=
        Law.ex_mono _ fun b => by rw [mul_one_div]; exact h.pr_exact_le hε M.features _
    _ ≤ 2 ^ (M.N + 1) * (1 / 2 ^ (2 * M.N)) + ε := by
      rw [Law.ex_add, Law.ex_const, Law.ex_const_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left selected (by positivity)) le_rfl
    _ = _ := by rw [two_mul, pow_succ, pow_add]; field_simp

end CipherToDecoding.LowerBound
