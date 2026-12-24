import Shared.Algebra.Hamming
import RandomShortening.Bias.Characters

/-!
# Relations among random rows, and forms that kill them all

The two computations behind Lemma 5.4 and the spanning claim of Lemma 5.2, in coordinates. Each is a sum over all
codewords, in which the zero codeword, the few of large bias and the rest are treated separately.
-/

noncomputable section

namespace RandomShortening.Bias

open Finset

variable {F ι : Type} [Field F] [Fintype F] [Fintype ι] {d : ℕ} {p : Params F} {ν : Law (Fin d → F)}

/-- No nonzero codeword vanishes on slightly more than `d` random rows. -/
theorem pr_common_zero_le (h : SmallBias F p.β ν) (enough : d + 3 * p.g ≤ Fintype.card ι)
    (few : Fintype.card ι ≤ 2 * 2 ^ p.κ) : (ν.iid ι).pr (fun u => ∃ c ≠ 0, ∀ i, c ⬝ᵥ u i = 0) ≤ 2 * p.β := by
  classical
  have sizes := p.sizes
  have hq := two_le_card F
  have q_pos : (0 : ℝ) < Nat.card F := by linarith
  have all (c : Fin d → F) (hc : c ≠ 0) : ν.pr (c ⬝ᵥ · = 0) ^ Fintype.card ι ≤ 4⁻¹ ^ p.g :=
    calc _ ≤ (11 / 20 : ℝ) ^ Fintype.card ι := pow_le_pow_left₀ (ν.pr_nonneg _)
            ((h.flat p.β_pos.le).pr_le_of_ne_top (mt LinearMap.ker_eq_top.1 (form_ne_zero hc))) _
      _ ≤ (11 / 20) ^ (3 * p.g) := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      _ ≤ _ := (pow_mul ..).trans_le (pow_le_pow_left₀ (by norm_num) (by norm_num) _)
  have most (c : Fin d → F) (hc : |bias ν (form c)| ≤ threshold p) :
      ν.pr (c ⬝ᵥ · = 0) ^ Fintype.card ι ≤ (Nat.card F : ℝ)⁻¹ ^ Fintype.card ι * 2 := by
    have : ν.pr (c ⬝ᵥ · = 0) ≤ (Nat.card F : ℝ)⁻¹ * (1 + Nat.card F * threshold p) := by
      have := (div_le_iff₀ (by linarith)).1 (abs_le.1 hc).2
      simp only [dotProductEquiv_apply_apply] at this
      rw [le_inv_mul_iff₀ q_pos]
      linarith [threshold_pos p]
    refine (pow_le_pow_left₀ (ν.pr_nonneg _) this _).trans ?_
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left (one_add_pow_le_two p few (by omega)) (pow_pos (inv_pos.2 q_pos) _).le
  obtain ⟨extra, total⟩ := Nat.exists_eq_add_of_le (Nat.le_of_add_right_le enough)
  calc _ ≤ (ν.iid ι).pr fun u => ∃ c ∈ univ.erase 0, ∀ i, c ⬝ᵥ u i = 0 := Law.pr_mono _ fun u => by simp
    _ ≤ ∑ c ∈ univ.erase 0, ν.pr (c ⬝ᵥ · = 0) ^ Fintype.card ι :=
        (Law.pr_exists_mem_le ..).trans_eq (sum_congr rfl fun c _ => ν.pr_iid_forall (c ⬝ᵥ · = 0))
    _ ≤ _ := sum_le_of_few_large h (by positivity) (mul_pos (pow_pos (inv_pos.2 q_pos) _) two_pos).le all most
    _ = p.β + (Nat.card F : ℝ)⁻¹ ^ extra * 2 := by
        rw [total, pow_add, ← mul_assoc, ← mul_assoc, ← mul_pow, ← mul_pow, mul_inv_cancel₀ q_pos.ne', one_pow, one_mul,
          show (2 * 4⁻¹ : ℝ) = 2⁻¹ by norm_num, Params.β]
    _ ≤ 2 * p.β := by
        have := inv_card_pow_le F (show p.g + 1 ≤ extra by omega)
        rw [pow_succ, ← Params.β] at this
        linarith

variable [DecidableEq F]

omit [Fintype F] in
theorem prod_ite_eq_pow_hammingNorm (s : ι → F) (z : ℝ) : ∏ i, (if s i = 0 then 1 else z) = z ^ hammingNorm s := by
  rw [hammingNorm_eq_sum, ← prod_pow_eq_pow_sum]
  exact prod_congr rfl fun i _ => by split_ifs <;> simp

theorem sum_pow_hammingNorm [DecidableEq ι] (z : ℝ) :
    ∑ s : ι → F, z ^ hammingNorm s = (1 + (Nat.card F - 1) * z) ^ Fintype.card ι := by
  have one : ∑ t : F, (if t = 0 then 1 else z) = 1 + (Nat.card F - 1) * z := by
    rw [sum_congr rfl fun (t : F) _ => show (if t = 0 then 1 else z) = z + if t = 0 then 1 - z else 0 by split_ifs <;> ring]
    simp [sum_add_distrib]
    ring
  rw [← one, ← card_univ, ← prod_const, prod_univ_sum]
  simp [prod_ite_eq_pow_hammingNorm]

/-- A combination of rows can be named at about `κ + a` bits for each term. -/
theorem sum_pow_hammingNorm_le_two [DecidableEq ι] (p : Params F) (few : Fintype.card ι ≤ 2 ^ p.κ) :
    ∑ s : ι → F, ((2⁻¹ : ℝ) ^ (p.κ + p.a + 2)) ^ hammingNorm s ≤ 2 := by
  have pos : (0 : ℝ) < 2⁻¹ ^ (p.κ + p.a + 2) := by positivity
  have := mul_le_mul_of_nonneg_right (two_le_card F) pos.le
  rw [sum_pow_hammingNorm]
  exact (pow_le_pow_left₀ (by linarith) (by linarith) _).trans (one_add_pow_le_two p (by omega) le_rfl)

/-- Once its coefficients are rescaled at random, a combination of `w` rows vanishes with probability the mean of
`bias ^ w` over all codewords. -/
theorem pr_rescaled_sum_eq_zero (ν : Law (Fin d → F)) (s : ι → F) :
    ((ν.iid ι).prod ((scalar F).iid ι)).pr (fun w => ∑ i, (w.2 i * s i) • w.1 i = 0) =
      (unif (Fin d → F)).ex fun c => bias ν (form c) ^ hammingNorm s := by
  calc _ = ((ν.iid ι).prod ((scalar F).iid ι)).ex fun w =>
          (unif (Fin d → F)).ex fun c => sign (form c (∑ i, (w.2 i * s i) • w.1 i)) :=
        Law.ex_congr _ fun w => by simp only [dotProductEquiv_apply_apply, ex_sign_dotProduct]; congr
    _ = _ := (Law.ex_comm ..).trans (Law.ex_congr _ fun c => ?_)
  simp only [Law.ex_prod, map_sum, map_smul, smul_eq_mul, mul_assoc, ex_sign_sum]
  rw [Law.ex_pi_prod _ fun i x => sign (s i * form c x), ← prod_ite_eq_pow_hammingNorm]
  refine prod_congr rfl fun i _ => ?_
  split_ifs with hs
  · simp [hs, sign_zero]
  · simp only [sign_mul_left hs, bias_form, dotProductEquiv_apply_apply]

/-- The union bound for a long relation, as a mean over all codewords. -/
theorem pr_long_relation_le_ex [DecidableEq ι] (ν : Law (Fin d → F)) (w : ℕ) :
    (ν.iid ι).pr (fun u => ∃ s : ι → F, w ≤ hammingNorm s ∧ ∑ i, s i • u i = 0) ≤
      (unif (Fin d → F)).ex fun c => ∑ s : ι → F with w ≤ hammingNorm s, |bias ν (form c)| ^ hammingNorm s := by
  rw [← (ν.iid ι).prod_map_fst ((scalar F).iid ι), Law.pr_map, Law.ex_sum]
  calc _ ≤ ((ν.iid ι).prod ((scalar F).iid ι)).pr fun x =>
          ∃ s ∈ ({s | w ≤ hammingNorm s} : Finset (ι → F)), ∑ i, (x.2 i * s i) • x.1 i = 0 := Law.pr_mono_support _ ?_
    _ ≤ _ := (Law.pr_exists_mem_le ..).trans <| sum_le_sum fun s _ =>
          (pr_rescaled_sum_eq_zero ν s).trans_le (Law.ex_mono _ fun c => (le_abs_self _).trans_eq (abs_pow ..))
  rintro ⟨u, t⟩ mem ⟨s, long, zero⟩
  have ht (i : ι) : t i ≠ 0 := ne_zero_of_mem_scalar (Law.mem_support_pi.1 (Law.mem_support_prod.1 mem).2 i)
  refine ⟨fun i => (t i)⁻¹ * s i, mem_filter.2 ⟨mem_univ _, by simpa [hammingNorm, ht] using long⟩, ?_⟩
  simpa only [mul_inv_cancel_left₀ (ht _)] using zero

omit [DecidableEq F] in
private theorem weak_term_le {x : ℝ} {b K : ℕ} (hx : 1 ≤ x) (cube : x ^ 3 ≤ (Nat.card F : ℝ) ^ 2) (hb : b ≤ K) :
    x ^ b ≤ (Nat.card F : ℝ) ^ (2 * (K / 3 + 1)) := by
  refine (pow_le_pow_right₀ hx (by omega : b ≤ 3 * (K / 3 + 1))).trans ?_
  rw [pow_mul, pow_mul]
  exact pow_le_pow_left₀ (by positivity) cube _

/-- **Lemma 5.4, in coordinates.** Up to `K` rows in dimension nearly `K` have a long relation hardly more often than
uniform vectors would. -/
theorem pr_long_relation_le (h : SmallBias F p.β ν) {K w : ℕ} (large : 100 * p.g ≤ K) (small : K ≤ 2 ^ p.κ)
    (few : Fintype.card ι ≤ K) (hd : 99 * K ≤ 100 * d) (hw : 0 < w) :
    (ν.iid ι).pr (fun u => ∃ s : ι → F, w ≤ hammingNorm s ∧ ∑ i, s i • u i = 0) ≤
      (Nat.card F : ℝ) ^ Fintype.card ι / (Nat.card F : ℝ) ^ d + (Nat.card F : ℝ)⁻¹ ^ (K / 4) + 2⁻¹ ^ (p.g / 4 * w) := by
  classical
  have sizes := p.sizes
  have hq := two_le_card F
  have q_pos : (0 : ℝ) < Nat.card F := by linarith
  let term (c : Fin d → F) : ℝ := ∑ s : ι → F with w ≤ hammingNorm s, |bias ν (form c)| ^ hammingNorm s
  have term_le (c : Fin d → F) : term c ≤ (1 + (Nat.card F - 1) * |bias ν (form c)|) ^ Fintype.card ι :=
    (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => by positivity).trans_eq (sum_pow_hammingNorm _)
  have zero : term 0 ≤ (Nat.card F : ℝ) ^ Fintype.card ι := by simpa [↓bias_form, sign_zero] using term_le 0
  have all (c : Fin d → F) (hc : c ≠ 0) : term c ≤ (Nat.card F : ℝ) ^ (2 * (K / 3 + 1)) :=
    (term_le c).trans <| weak_term_le (le_add_of_nonneg_right (mul_nonneg (by linarith) (abs_nonneg _)))
      (one_add_bias_cube_le h (form_ne_zero hc)) few
  -- At small bias each term of the relation pays for its own name, and has `g / 4` bits to spare.
  have most (c : Fin d → F) (hc : |bias ν (form c)| ≤ threshold p) : term c ≤ 2⁻¹ ^ (p.g / 4 * w) := by
    have each {n : ℕ} (hn : w ≤ n) :
        |bias ν (form c)| ^ n ≤ 2⁻¹ ^ (p.g / 4 * w + 1) * ((2⁻¹ : ℝ) ^ (p.κ + p.a + 2)) ^ n := by
      refine (pow_le_pow_left₀ (abs_nonneg _) hc n).trans ?_
      rw [threshold, ← pow_mul, ← pow_mul, ← pow_add]
      refine pow_le_pow_of_le_one (by norm_num) (by norm_num) ?_
      linarith [Nat.mul_le_mul_right n (by omega : p.g / 4 + 1 + (p.κ + p.a + 2) ≤ p.g / 3),
        Nat.mul_le_mul_left (p.g / 4) hn]
    calc term c ≤ ∑ s : ι → F, 2⁻¹ ^ (p.g / 4 * w + 1) * ((2⁻¹ : ℝ) ^ (p.κ + p.a + 2)) ^ hammingNorm s :=
          (sum_le_sum fun s hs => each (mem_filter.1 hs).2).trans
            (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => by positivity)
      _ ≤ 2⁻¹ ^ (p.g / 4 * w + 1) * 2 := by
          rw [← mul_sum]
          exact mul_le_mul_of_nonneg_left (sum_pow_hammingNorm_le_two p (few.trans small)) (by positivity)
      _ = _ := by rw [pow_succ]; ring
  have rest := sum_le_of_few_large h (pow_pos q_pos _).le (by positivity) all most
  have few_large :
      2 ^ p.g * (Nat.card F : ℝ) ^ (2 * (K / 3 + 1)) ≤ (Nat.card F : ℝ)⁻¹ ^ (K / 4) * (Nat.card F : ℝ) ^ d := by
    refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ two_pos.le hq _) (pow_pos q_pos _).le).trans ?_
    rw [inv_pow, le_inv_mul_iff₀ (pow_pos q_pos _), ← pow_add, ← pow_add]
    exact pow_le_pow_right₀ (by linarith) (by omega)
  have card : (Fintype.card (Fin d → F) : ℝ) = (Nat.card F : ℝ) ^ d := by simp
  refine (pr_long_relation_le_ex ν w).trans (show (unif _).ex term ≤ _ from ?_)
  rw [ex_unif, ← add_sum_erase _ _ (mem_univ 0), card, div_le_iff₀ (pow_pos q_pos _), add_mul, add_mul,
    div_mul_cancel₀ _ (pow_pos q_pos _).ne', add_assoc]
  exact add_le_add zero (rest.trans (add_le_add few_large (mul_comm ..).le))

end RandomShortening.Bias
