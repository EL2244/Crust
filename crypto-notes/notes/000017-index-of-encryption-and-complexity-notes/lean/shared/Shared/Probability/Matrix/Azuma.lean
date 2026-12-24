import Shared.Probability.Matrix.GoldenThompson
import Shared.Probability.Concentration.Martingale
import Shared.Probability.Concentration.SubGaussian
import Shared.LinearAlgebra.Estimates

/-!
# The inequalities of Azuma and Hoeffding for real symmetric matrices

This is the method of Ahlswede and Winter. By the Golden–Thompson inequality, an increment of mean zero and norm at most
`c` multiplies the mean of `tr exp(l A)` by at most `exp(c² l² / 2)`.
-/

noncomputable section

open Real

private theorem exp_le_chord {x c : ℝ} (h : |x| ≤ c) : exp x ≤ cosh c + sinh c / c * x := by
  rcases ((abs_nonneg x).trans h).eq_or_lt with rfl | pos
  · simp [abs_nonpos_iff.1 h]
  obtain ⟨y, rfl⟩ : ∃ y, x = c * y := ⟨x / c, (mul_div_cancel₀ _ pos.ne').symm⟩
  have hy : |y| ≤ 1 := le_of_mul_le_mul_left (by rwa [abs_mul, abs_of_pos pos, ← mul_one c, mul_assoc, one_mul] at h) pos
  have chord := mul_le_mul_of_nonneg_right (exp_mul_le_one_sub_add_mul_exp (x := (y + 1) / 2)
    (by linarith [(abs_le.1 hy).1]) (by linarith [(abs_le.1 hy).2]) (2 * c)) (exp_pos (-c)).le
  rw [← exp_add, add_mul, mul_assoc _ (exp _), ← exp_add, show 2 * c * ((y + 1) / 2) + -c = c * y by ring,
    show 2 * c + -c = c by ring] at chord
  rw [← mul_assoc, div_mul_cancel₀ _ pos.ne', cosh_eq, sinh_eq]
  linarith

open scoped ComplexOrder MatrixOrder in
/-- On a ball of radius `c`, the function `X ↦ tr exp(l (A + X))` lies below an affine function. -/
theorem Matrix.IsHermitian.exists_sum_exp_add_le {𝕜 d : Type*} [RCLike 𝕜] [Fintype d] [DecidableEq d] {A : Matrix d d 𝕜}
    (hA : A.IsHermitian) (c l : ℝ) : ∃ (k : ℝ) (W : Matrix d d 𝕜), ∀ X : Matrix d d 𝕜, X.IsHermitian → X.opNorm ≤ c →
      RCLike.re (_root_.cfc (fun x => Real.exp (l * x)) (A + X)).trace ≤
        Real.exp (c ^ 2 * l ^ 2 / 2) * RCLike.re (_root_.cfc (fun x => Real.exp (l * x)) A).trace + k * RCLike.re (W * X).trace := by
  refine ⟨sinh (|l| * c) / (|l| * c) * l, _root_.cfc Real.exp (l • A), fun X hX le => ?_⟩
  have hA' := hA.real_smul l
  have hX' := hX.real_smul l
  have chord := (hX'.cfc_le_cfc_iff (f := Real.exp) (g := fun x => cosh (|l| * c) + sinh (|l| * c) / (|l| * c) * x)).2
    fun i => exp_le_chord ((hX'.abs_eigenvalues_le_opNorm i).trans
      ((Matrix.opNorm_real_smul l X).trans_le (mul_le_mul_of_nonneg_left le (abs_nonneg l))))
  rw [hX'.cfc_add, hX'.cfc_const, hX'.cfc_const_mul _ fun x => x, hX'.cfc_id] at chord
  have positive := hA'.posSemidef_cfc (f := Real.exp) fun _ => (exp_pos _).le
  have bound := (hA'.golden_thompson hX').trans (positive.re_trace_mul_le_of_le chord)
  rw [← smul_add] at bound
  simp only [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_add, Matrix.trace_smul, _root_.map_add,
    RCLike.smul_re] at bound
  have gauss := cosh_le_exp_half_sq (|l| * c)
  rw [mul_pow, sq_abs, mul_comm (l ^ 2)] at gauss
  rw [← (hA.add hX).smul_cfc l Real.exp, ← hA.smul_cfc l Real.exp]
  exact bound.trans (add_le_add (mul_le_mul_of_nonneg_right gauss positive.re_trace_nonneg) (_root_.mul_assoc _ _ _).ge)

namespace Law

variable {Ω d : Type*} [Fintype d] [DecidableEq d] {μ : Law Ω} {X : Ω → Matrix d d ℝ} {v : ℝ}

/-- An exponential tail bounds the mean. -/
theorem ex_le_one_add_log_of_tail {Y : Ω → ℝ} {K : ℝ} (hK : 0 < K)
    (tail : ∀ a ∈ μ.support, (μ.pr fun ω => Y a ≤ Y ω) ≤ K * exp (-Y a)) : μ.ex Y ≤ 1 + log K := by
  classical
  suffices ∀ S ⊆ μ.support, ∑ a ∈ S, μ.mass a * Y a ≤ (∑ a ∈ S, μ.mass a) * (1 + log K - log (∑ a ∈ S, μ.mass a)) by
    simpa only [← ex_eq_sum_support, sum_support_mass, log_one, sub_zero, one_mul] using this _ (Finset.Subset.refl _)
  intro S
  induction S using Finset.induction_on_min_value Y with
  | empty => simp
  | insert a S new least ih =>
    intro sub
    obtain ⟨ha, hS⟩ := Finset.insert_subset_iff.1 sub
    have le : μ.pr (· ∈ insert a S) ≤ K * exp (-Y a) :=
      (μ.pr_mono fun b hb => (Finset.mem_insert.1 hb).elim (fun e => e ▸ le_rfl) (least b)).trans (tail a ha)
    have m0 : 0 ≤ ∑ b ∈ S, μ.mass b := Finset.sum_nonneg fun _ _ => mass_nonneg _ _
    specialize ih hS
    rw [pr_mem] at le
    simp only [Finset.sum_insert new] at le ⊢
    generalize ∑ b ∈ S, μ.mass b = m at m0 ih le ⊢
    have pos := add_pos_of_pos_of_nonneg (mass_pos ha) m0
    have top := log_le_log pos le
    rw [log_mul hK.ne' (exp_pos _).ne', log_exp] at top
    have rest : m * (log (μ.mass a + m) - log m) ≤ μ.mass a := by
      rcases m0.eq_or_lt with rfl | m0
      · simpa using μ.mass_nonneg a
      · simpa using (le_div_iff₀' m0).1 (log_sub_log_le m0 pos)
    linarith [mul_le_mul_of_nonneg_left top (μ.mass_nonneg a)]

/-- A random symmetric matrix with `E tr exp(l X) ≤ d exp(v l² / 2)` for every real `l`. -/
structure MatrixSubGaussian (μ : Law Ω) (X : Ω → Matrix d d ℝ) (v : ℝ) : Prop where
  symmetric : ∀ ω, (X ω).IsHermitian
  moment : ∀ l : ℝ, (μ.ex fun ω => (cfc (fun x => exp (l * x)) (X ω)).trace) ≤ Fintype.card d * exp (v * l ^ 2 / 2)

theorem ex_sum_exp_add_le {A : Matrix d d ℝ} {c : ℝ} (hA : A.IsHermitian) (hX : ∀ ω, (X ω).IsHermitian)
    (mean : ∀ r s, (μ.ex fun ω => X ω r s) = 0) (bound : ∀ ω ∈ μ.support, (X ω).opNorm ≤ c) (l : ℝ) :
    (μ.ex fun ω => (cfc (fun x => exp (l * x)) (A + X ω)).trace) ≤
      exp (c ^ 2 * l ^ 2 / 2) * (cfc (fun x => exp (l * x)) A).trace := by
  obtain ⟨k, W, h⟩ := hA.exists_sum_exp_add_le c l
  have entries (Y : Matrix d d ℝ) : RCLike.re (W * Y).trace = ∑ r, ∑ s, W r s * Y s r := rfl
  refine (μ.ex_mono_support fun ω hω => h _ (hX ω) (bound ω hω)).trans_eq ?_
  rw [ex_add, ex_const]
  simp only [entries, ex_const_mul, ex_sum, mean, mul_zero, Finset.sum_const_zero, add_zero]
  rfl

/-- The matrix Azuma inequality: a martingale of symmetric matrices with increments of norm at most `c i`. -/
theorem matrix_azuma {B : ℕ → Type*} {F : ∀ i, Ω → B i} {M : ℕ → Ω → Matrix d d ℝ} {c : ℕ → ℝ} {n : ℕ}
    (hM : ∀ r s, μ.Martingale F (fun i ω => M i ω r s) n) (symm : ∀ i ≤ n, ∀ ω, (M i ω).IsHermitian)
    (start : ∀ ω, M 0 ω = 0) (bound : ∀ i < n, ∀ ω ∈ μ.support, (M (i + 1) ω - M i ω).opNorm ≤ c i) :
    μ.MatrixSubGaussian (M n) (∑ i ∈ Finset.range n, c i ^ 2) := by
  refine ⟨symm n le_rfl, fun l => ?_⟩
  suffices ∀ k ≤ n, (μ.ex fun ω => (cfc (fun x => exp (l * x)) (M k ω)).trace) ≤
    Fintype.card d * exp ((∑ i ∈ Finset.range k, c i ^ 2) * l ^ 2 / 2) from this n le_rfl
  intro k hk
  induction k with
  | zero => simp [start]
  | succ k ih =>
    rw [← μ.ex_condEx _ (F k), Finset.sum_range_succ, add_mul, add_div, exp_add, ← mul_assoc, mul_comm]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (ih (by omega)) (exp_pos _).le)
    rw [← ex_const_mul]
    refine μ.ex_mono_support fun ω hω => ?_
    have step := ex_sum_exp_add_le (μ := μ.cond (F k · = F k ω)) (X := fun a => M (k + 1) a - M k ω) (c := c k)
      (symm k (by omega) ω) (fun a => (symm _ hk a).sub (symm k (by omega) ω))
      (fun r s => by
        simp only [Matrix.sub_apply, ex_sub, ex_const]
        exact sub_eq_zero.2 ((hM r s).step k hk ω hω))
      (fun a ha => by
        obtain ⟨ha, same⟩ := (mem_support_cond (pr_fiber_pos (F k) hω)).1 ha
        rw [← show M k a = M k ω from Matrix.ext fun r s => (hM r s).known k (by omega) same]
        exact bound k hk a ha) l
    simpa only [add_sub_cancel, condEx] using step

/-- The matrix Hoeffding inequality: a sum of independent symmetric matrices of mean zero and norm at most `c i`. -/
theorem matrix_hoeffding {ι : Type*} [Finite ι] {A : ι → Type*} {μ : ∀ i, Law (A i)} {X : ∀ i, A i → Matrix d d ℝ}
    {c : ι → ℝ} (symm : ∀ i a, (X i a).IsHermitian) (mean : ∀ i r s, ((μ i).ex fun a => X i a r s) = 0)
    (bound : ∀ i, ∀ a ∈ (μ i).support, (X i a).opNorm ≤ c i) (S : Finset ι) :
    (Law.pi μ).MatrixSubGaussian (fun x => ∑ i ∈ S, X i (x i)) (∑ i ∈ S, c i ^ 2) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨fun _ => Matrix.isHermitian_zero, fun l => by simp⟩
  | insert k S new ih =>
    simp only [Finset.sum_insert new]
    refine ⟨fun x => (symm k _).add (ih.symmetric x), fun l => ?_⟩
    rw [ex_pi_update μ k, add_mul, add_div, exp_add, mul_left_comm]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (ih.moment l) (exp_pos _).le)
    rw [← ex_const_mul]
    refine ex_mono _ fun x => ?_
    have others (a : A k) : ∑ i ∈ S, X i (Function.update x k a i) = ∑ i ∈ S, X i (x i) :=
      Finset.sum_congr rfl fun i hi => by rw [Function.update_of_ne (ne_of_mem_of_not_mem hi new)]
    simp only [others, Function.update_self, add_comm (X k _)]
    exact ex_sum_exp_add_le (ih.symmetric x) (symm k) (mean k) (bound k) l

namespace MatrixSubGaussian

variable [Nonempty d]

theorem pr_opNorm_ge_le (h : μ.MatrixSubGaussian X v) (pos : 0 < v) {t : ℝ} (t0 : 0 ≤ t) :
    (μ.pr fun ω => t ≤ (X ω).opNorm) ≤ 2 * Fintype.card d * exp (-(t ^ 2 / (2 * v))) := by
  obtain ⟨l, l0, rfl⟩ : ∃ l, 0 ≤ l ∧ t = v * l := ⟨t / v, div_nonneg t0 pos.le, (mul_div_cancel₀ _ pos.ne').symm⟩
  have trace (s : ℝ) (ω : Ω) : (cfc (fun x => exp (s * x)) (X ω)).trace = ∑ i, exp (s * (h.symmetric ω).eigenvalues i) :=
    (h.symmetric ω).trace_cfc _
  have nonneg (s : ℝ) (ω : Ω) := (Finset.sum_nonneg fun _ _ => (exp_pos _).le).trans (trace s ω).ge
  have large (ω : Ω) (le : v * l ≤ (X ω).opNorm) :
      exp (l * (v * l)) ≤ (cfc (fun x => exp (l * x)) (X ω)).trace + (cfc (fun x => exp (-l * x)) (X ω)).trace := by
    obtain ⟨i, top⟩ := (h.symmetric ω).exists_abs_eigenvalues_eq_opNorm
    have term (s : ℝ) (hs : l * (v * l) ≤ s * (h.symmetric ω).eigenvalues i) :=
      ((exp_le_exp.2 hs).trans (Finset.single_le_sum (f := fun j => exp (s * (h.symmetric ω).eigenvalues j))
        (fun _ _ => (exp_pos _).le) (Finset.mem_univ i))).trans (trace s ω).ge
    rcases le_abs.1 (le.trans top.ge) with e | e
    · exact le_add_of_le_of_nonneg (term l (mul_le_mul_of_nonneg_left e l0)) (nonneg _ ω)
    · exact le_add_of_nonneg_of_le (nonneg _ ω) (term (-l) (by linarith [mul_le_mul_of_nonneg_left e l0]))
  refine ((μ.pr_mono large).trans (μ.pr_ge_le (fun ω => add_nonneg (nonneg l ω) (nonneg (-l) ω)) (exp_pos _))).trans ?_
  have := pos.ne'
  have minus := h.moment (-l)
  rw [neg_sq] at minus
  rw [div_le_iff₀ (exp_pos _), mul_assoc, ← exp_add, ex_add,
    show -((v * l) ^ 2 / (2 * v)) + l * (v * l) = v * l ^ 2 / 2 by field_simp; ring]
  exact (add_le_add (h.moment l) minus).trans_eq (by ring)

theorem ex_opNorm_sq_le (h : μ.MatrixSubGaussian X v) (pos : 0 < v) :
    (μ.ex fun ω => (X ω).opNorm ^ 2) ≤ 2 * v * (1 + log (2 * Fintype.card d)) := by
  have two := mul_pos two_pos pos
  rw [← div_le_iff₀' two, ← ex_div_const]
  refine ex_le_one_add_log_of_tail (mul_pos two_pos (Nat.cast_pos.2 Fintype.card_pos)) fun a _ =>
    le_trans (μ.pr_mono fun ω le => ?_) (h.pr_opNorm_ge_le pos (X a).opNorm_nonneg)
  exact le_of_pow_le_pow_left₀ two_ne_zero (X ω).opNorm_nonneg ((div_le_div_iff_of_pos_right two).1 le)

end MatrixSubGaussian

end Law
