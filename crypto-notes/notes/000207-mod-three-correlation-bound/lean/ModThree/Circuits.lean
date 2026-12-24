import ModThree.Frequencies.Three
import Shared.Complexity.Boolean.Smolensky
import Shared.LinearAlgebra.GrowthTactic

/-!
# Circuits with XOR gates (Corollary 4.1)

A random polynomial of low degree may be wrong about the circuit with probability up to `1 / 16`, which would swamp an
exponentially small bound. But the signs `(-1)^P` can be multiplied without raising the degree, so the error can be
corrected. The paper does this with a power series. We take a majority vote among `k` independent polynomials, which needs
no infinite sum and gives the same constant.
-/

noncomputable section

namespace ModThree

open Finset Real Filter Complexity
open scoped BigOperators

variable {ι : Type} {C : (ι → Bool) → Bool} {d : ℕ} {θ γ : ℝ}

/-- Razborov's approximation, with 5 random XORs at the output gate and `⌈log₂ 32s⌉` at the others. -/
theorem razborov {s h : ℕ} (pos : 1 ≤ s) (hC : InSizeDepth (.andOrMod 2) C s (h + 1)) :
    HasBooleanProbPolynomial 2 C (5 * Nat.clog 2 (32 * s) ^ h) (1 / 16) := by
  have r_pos : 0 < Nat.clog 2 (32 * s) := Nat.clog_pos one_lt_two (by omega)
  have no_gates {C : (ι → Bool) → Bool} (linear : DegreeModLE 2 C 1) :
      HasBooleanProbPolynomial 2 C (5 * Nat.clog 2 (32 * s) ^ h) (1 / 16) :=
    ⟨.pure C, fun g hg => by
      obtain rfl : g = C := by simpa [Law.support_pure] using hg
      exact HasDegreeLEIn.mono linear (Nat.mul_pos (by norm_num) (Nat.pow_pos r_pos)), by simp [Law.pr_pure]⟩
  obtain ⟨S, size, network⟩ := inSizeDepth_iff_network.1 hC
  cases network with
  | input _ i => exact no_gates (hasCubeDegreeLE_bit i)
  | const _ b => exact no_gates (HasDegreeLEIn.const (bit b))
  | @gate _ g args allowed below _ =>
    obtain ⟨μ, μ_degree, μ_error⟩ :=
      (mapInSizeDepth_iff_network (F := fun x a => args a x)).2 ⟨S, size, below⟩ |>.razborov_smolensky r_pos
    obtain ⟨ν, ν_degree, ν_error⟩ := allowed.hasBooleanProbPolynomial (t := 5) (by norm_num)
    refine ⟨μ.bind fun F => ν.map fun top x => top (F x), fun P hP => ?_, fun x => ?_⟩
    · obtain ⟨F, hF, hP⟩ := Law.mem_support_bind.1 hP
      obtain ⟨top, htop, rfl⟩ := Law.mem_support_map.1 hP
      simpa using (ν_degree top htop).comp (μ_degree F hF)
    · have rare : (s / (2 : ℕ) ^ Nat.clog 2 (32 * s) : ℝ) ≤ 1 / 32 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num), mul_comm, one_mul]
        exact_mod_cast Nat.le_pow_clog one_lt_two (32 * s)
      calc _ ≤ μ.ex fun F => (if F x ≠ fun a => args a x then 1 else 0) + 1 / 32 := μ.ex_mono fun F => by
            change ν.pr (fun top => top (F x) ≠ _) ≤ _
            split_ifs with wrong
            · exact (ν.pr_le_one _).trans (by norm_num)
            · exact not_not.1 wrong ▸ (ν_error _).trans (by norm_num)
        _ ≤ _ := by rw [Law.ex_add, Law.ex_const, ← Law.pr_eq]; linarith [μ_error x]

variable [Fintype ι] [DecidableEq ι]

/-- Even when multiplied by the sign of any polynomial of degree `d`, the function `F` has correlation at most `γ` with
the wave of frequency `θ`. -/
def Uncorrelated (d : ℕ) (θ γ : ℝ) (F : (ι → Bool) → ℝ) : Prop :=
  ∀ Q : (ι → Bool) → ZMod 2, HasCubeDegreeLE Q d → ‖𝔼 x, F x * (bitSign (Q x) * e (θ * weight x))‖ ≤ γ

/-- Multiplying two signs adds the polynomials, which does not raise the degree. -/
theorem Uncorrelated.sign_mul {F : (ι → Bool) → ℝ} (hF : Uncorrelated d θ γ F) {P : (ι → Bool) → ZMod 2}
    (hP : HasCubeDegreeLE P d) : Uncorrelated d θ γ fun x => bitSign (P x) * F x := fun Q hQ => by
  simpa only [bitSign_add, Complex.ofReal_mul, mul_assoc, mul_left_comm (F _ : ℂ)] using hF _ (hP.add hQ)

theorem Uncorrelated.average {α : Type} (μ : Law α) {F : α → (ι → Bool) → ℝ}
    (hF : ∀ a ∈ μ.support, Uncorrelated d θ γ (F a)) : Uncorrelated d θ γ fun x => μ.ex (F · x) := fun Q hQ =>
  (norm_expect_le_of_eq_sum μ.support (fun a => μ.mass a) _ (fun x => by simp [μ.ex_eq_sum_support, sum_mul, mul_assoc])
    fun a ha => hF a ha Q hQ).trans_eq (by simp [abs_of_nonneg (μ.mass_nonneg _), μ.sum_support_mass])

/-- `F` stays uncorrelated when it is multiplied by the probability that a random polynomial of degree `d` answers `b`,
since that probability is an average of signs of such polynomials. -/
theorem Uncorrelated.mul_pr {F : (ι → Bool) → ℝ} (hF : Uncorrelated d θ γ F) {μ : Law ((ι → Bool) → Bool)}
    (degree : ∀ P ∈ μ.support, DegreeModLE 2 P d) (b : Bool) : Uncorrelated d θ γ fun x => μ.pr (· x = b) * F x := by
  have signs (x : ι → Bool) :
      μ.pr (· x = b) = μ.ex fun P => (unif (ZMod 2)).ex fun c => bitSign (c * (bit (P x) + bit b)) :=
    μ.ex_congr fun P => by rw [ex_unif_F2]; cases b <;> cases h : P x <;> simp [h, bitSign_add]
  simp only [signs, ← Law.ex_mul_const]
  exact .average μ fun P hP => .average _ fun c _ => hF.sign_mul ((HasDegreeLEIn.add (degree P hP) (.const _)).const_mul c)

/-- If each of `k` independent votes is wrong with probability at most `1 / 16`, the mean sign of the majority is within
`2 / 2ᵏ` of the right sign. -/
theorem vote_error (k : ℕ) (q : Bool → ℝ) (c : Bool) (nonneg : ∀ b, 0 ≤ q b) (total : ∑ b, q b = 1)
    (rare : q (!c) ≤ 1 / 16) : |bitSign c - ∑ v : Fin k → Bool, bitSign (majority v) * ∏ i, q (v i)| ≤ 2 / 2 ^ k := by
  have one : ∑ v : Fin k → Bool, ∏ i, q (v i) = 1 := by rw [← Fintype.sum_pow, total, one_pow]
  have unlikely (v : Fin k → Bool) (wrong : majority v ≠ c) : ∏ i, q (v i) ≤ (1 / 4) ^ k := by
    have many : k ≤ 2 * #{i | ¬v i = c} := by
      have := card_filter_add_card_filter_not (s := univ) fun i => v i = true
      cases c <;> simp [majority, weight_eq_card] at wrong this ⊢ <;> omega
    calc _ ≤ ∏ i, if v i = c then 1 else (1 / 4 : ℝ) ^ 2 := Finset.prod_le_prod₀ (fun _ _ => nonneg _) fun i _ => by
          have := nonneg (!c)
          cases c <;> cases v i <;> simp at total rare this ⊢ <;> linarith
      _ ≤ _ := by
          rw [prod_ite, prod_const_one, one_mul, prod_const, ← pow_mul]
          exact pow_le_pow_of_le_one (by norm_num) (by norm_num) many
  rw [← mul_one (bitSign c), ← one, mul_sum, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (g := fun _ => 2 * (1 / 4 : ℝ) ^ k) fun v _ => ?_).trans_eq ?_)
  · by_cases right : majority v = c
    · simp [right]
    · have := prod_nonneg (s := univ) fun i _ => nonneg (v i)
      rw [← sub_mul, abs_mul, abs_of_nonneg this]
      exact mul_le_mul ((abs_sub _ _).trans (by norm_num)) (unlikely v right) this two_pos.le
  · simp only [sum_const, card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow]
    rw [mul_left_comm, ← mul_pow, div_eq_mul_inv 2, ← inv_pow]
    norm_num

/-- **Correcting the approximation.** If polynomials of degree `d` have correlation at most `t²`, then a function that
they approximate with error `1 / 16` has correlation at most `4t`. Each of the `2ᵏ` outcomes of `k` votes contributes at
most `t²`, and the majority is off by at most `2 / 2ᵏ`. The two balance when `2ᵏ` is about `1 / t`. -/
theorem correlation_le_of_approximation {t : ℝ} (pos : 0 < t) (le_one : t ≤ 1)
    (hC : HasBooleanProbPolynomial 2 C d (1 / 16))
    (hard : ∀ P : (ι → Bool) → ZMod 2, HasCubeDegreeLE P d → correlation P θ ≤ t ^ 2) : correlation (bit ∘ C) θ ≤ 4 * t := by
  obtain ⟨μ, degree, error⟩ := hC
  obtain ⟨k, low, high⟩ : ∃ k : ℕ, 1 ≤ 2 ^ k * t ∧ 2 ^ k * t ≤ 2 := by
    obtain ⟨k, low, high⟩ := exists_nat_pow_near ((one_le_div pos).2 le_one) one_lt_two
    exact ⟨k + 1, ((div_lt_iff₀ pos).1 high).le, by rw [pow_succ]; linarith [(le_div_iff₀ pos).1 low]⟩
  have outcome (v : Fin k → Bool) (s : Finset (Fin k)) : Uncorrelated d θ (t ^ 2) fun x => ∏ i ∈ s, μ.pr (· x = v i) := by
    induction s using Finset.induction_on with
    | empty => exact fun Q hQ => by simpa [correlation_eq] using hard Q hQ
    | insert i s hi ih => simpa only [prod_insert hi] using ih.mul_pr degree (v i)
  let vote (x : ι → Bool) : ℝ := ∑ v : Fin k → Bool, bitSign (majority v) * ∏ i, μ.pr (· x = v i)
  have main : ‖𝔼 x, vote x * e (θ * weight x)‖ ≤ 2 ^ k * t ^ 2 :=
    (norm_expect_le_of_eq_sum univ (fun v : Fin k → Bool => bitSign (majority v)) _
      (fun x => by simp [vote, sum_mul, mul_assoc]) fun v _ => outcome v univ _ (.const 0)).trans_eq (by simp)
  have rest : ‖𝔼 x, (bitSign (C x) - vote x : ℝ) * e (θ * weight x)‖ ≤ 2 / 2 ^ k := by
    refine norm_expect_le_of_forall_le fun x => ?_
    rw [norm_mul, norm_e, mul_one, Complex.norm_real, norm_eq_abs]
    exact vote_error k (fun b => μ.pr (· x = b)) _ (fun _ => μ.pr_nonneg _) (μ.map (· x)).sum_mass
      (le_trans (μ.pr_mono fun P h => by simp [h]) (error x))
  calc correlation (bit ∘ C) θ ≤ 2 ^ k * t ^ 2 + 2 / 2 ^ k := by
        simpa [correlation_eq, ← expect_add_distrib, sub_mul] using (norm_add_le _ _).trans (add_le_add main rest)
    _ ≤ 2 * t + 2 * t := add_le_add (by nlinarith only [high, pos]) ((div_le_iff₀ (by positivity)).2 (by linarith))
    _ = _ := by ring

/-- **Corollary 4.1.** -/
theorem circuits_with_xor : CircuitsWithXor := fun n s h C size depth hC => by
  obtain ⟨h, rfl⟩ := Nat.exists_eq_add_of_le' depth
  refine correlation_le_of_approximation (exp_pos _) (exp_le_one_iff.2 ?_) (razborov size hC) fun P hP =>
    (correlation_le_exp (Nat.mul_pos (by norm_num) (Nat.pow_pos (Nat.clog_pos one_lt_two (by omega)))) hP).trans_eq ?_
  · rw [neg_div, neg_nonpos]
    positivity
  · rw [← exp_nat_mul, show 2 * (h + 1) - 2 = h * 2 by omega, pow_mul]
    push_cast
    ring_nf

/-- Corollary 4.1 for polynomial size and constant depth. -/
theorem constant_depth : ConstantDepth := by
  rintro L ⟨c, h, circuit⟩
  have width : ∀ᶠ n : ℕ in atTop, (Nat.clog 2 (32 * n ^ (c + 1)) : ℝ) ≤ log n ^ 2 := by growth
  have large : ∀ᶠ n : ℕ in atTop, 1 ≤ n ∧ 800 ≤ log n ∧ 3 ≤ n / log n ^ (4 * h + 1) := by growth
  refine ⟨4 * h + 1, ?_⟩
  filter_upwards [circuit, width, large] with n circuit width ⟨pos, log_large, ratio⟩
  have size : 1 ≤ n ^ (c + 1) := Nat.pow_pos pos
  refine (circuits_with_xor n _ (h + 1) _ size (by omega)
    (circuit.mono (Nat.pow_le_pow_right pos (by omega)) (by omega))).trans ?_
  have r_pos : (0 : ℝ) < Nat.clog 2 (32 * n ^ (c + 1)) := by exact_mod_cast Nat.clog_pos one_lt_two (by omega)
  generalize (Nat.clog 2 (32 * n ^ (c + 1)) : ℝ) = r, log n = l at *
  have l_pos : 0 < l := by linarith
  have twice : 2 * (n / l ^ (4 * h + 1)) ≤ n / (400 * r ^ (2 * h)) :=
    calc _ = n / (l / 2 * (l ^ 2) ^ (2 * h)) := by ring
      _ ≤ _ := by gcongr; linarith
  calc _ ≤ exp 3 * exp (-n / (400 * r ^ (2 * h))) :=
        mul_le_mul_of_nonneg_right (by linarith [add_one_le_exp 3]) (exp_pos _).le
    _ ≤ _ := by rw [← exp_add, exp_le_exp, neg_div, neg_div]; linarith

end ModThree
