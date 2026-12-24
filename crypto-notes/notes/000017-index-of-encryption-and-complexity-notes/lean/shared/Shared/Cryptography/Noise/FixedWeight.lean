import Shared.Algebra.Codes.Volume
import Shared.Cryptography.Noise.Basic
import Shared.Probability.Concentration.Binomial

/-!
# Errors of fixed weight

Given its weight, Bernoulli noise is uniform among the strings of that weight. So decoding and LPN are equally hard as
search problems, up to the probability of that weight.
-/

noncomputable section
namespace Cryptography
open Complexity Finset

variable {n k w S : ℕ} {η ε : ℝ}

theorem Noise.card_weight (n w : ℕ) : #{e : Str n | hammingNorm e = w} = n.choose w := by
  simpa using Code.card_hammingNorm_eq (ι := Fin n) (A := F2) w

/-- A law that depends only on the weight is uniform on each weight. -/
theorem Noise.mass_cond_weight {μ : Law (Str n)} (same : ∀ e e', hammingNorm e = hammingNorm e' → μ.mass e = μ.mass e')
    (pos : 0 < μ.pr (hammingNorm · = w)) (e : Str n) :
    (μ.cond (hammingNorm · = w)).mass e = if hammingNorm e = w then 1 / (n.choose w : ℝ) else 0 := by
  rw [Law.mass_cond pos]
  split_ifs with h
  · have total : μ.pr (hammingNorm · = w) = n.choose w * μ.mass e := by
      rw [Law.pr_eq_sum, sum_congr rfl fun e' he' => same e' e ((mem_filter.1 he').2.trans h.symm), sum_const, card_weight,
        nsmul_eq_mul]
    rw [total] at pos ⊢
    rw [mul_comm, ← div_div, div_self (right_ne_zero_of_mul pos.ne')]
  · rfl

open Noise

theorem mass_fixedWeight (le : w ≤ n) (e : Str n) :
    (fixedWeight n w).mass e = if hammingNorm e = w then 1 / (n.choose w : ℝ) else 0 := by
  obtain ⟨e₀, h⟩ := card_pos.1 (card_weight n w ▸ Nat.choose_pos le)
  exact mass_cond_weight (fun _ _ _ => by rw [mass_unif, mass_unif]) (pr_unif_pos ⟨e₀, (mem_filter.1 h).2⟩) e

theorem mem_support_fixedWeight (le : w ≤ n) {e : Str n} : e ∈ (fixedWeight n w).support ↔ hammingNorm e = w := by
  rw [Law.mem_support, mass_fixedWeight le]
  simp [(Nat.choose_pos le).ne']

theorem cond_weight_eq_fixedWeight {μ : Law (Str n)} (same : ∀ e e', hammingNorm e = hammingNorm e' → μ.mass e = μ.mass e')
    (pos : 0 < μ.pr (hammingNorm · = w)) : μ.cond (hammingNorm · = w) = fixedWeight n w := by
  obtain ⟨e, he⟩ := μ.exists_of_pr_pos pos
  exact Law.ext_mass fun _ => by
    rw [mass_cond_weight same pos, mass_fixedWeight (by simpa [he] using hammingNorm_le_card_fintype (x := e))]

/-! ## Permuting the positions -/

theorem Noise.exists_perm_of_weight_eq {e e' : Str n} (h : hammingNorm e = hammingNorm e') :
    ∃ π : Equiv.Perm (Fin n), e ∘ π = e' := by
  rcases isEmpty_or_nonempty (Fin n) with _ | _
  · exact ⟨1, funext isEmptyElim⟩
  have rate (e : Str n) : law e = bernoulliBit (hammingNorm e / n) := by
    rw [law, Law.map_eq_bernoulliBit, pr_unif, Fintype.card_fin, hammingNorm,
      filter_congr fun i _ => (by decide : ∀ b : F2, b = 1 ↔ b ≠ 0) (e i)]
  exact (exists_perm_of_law_eq (X := e') (Y := e) (by rw [rate, rate, h])).imp fun _ => funext

/-- A law that is invariant under permutations depends only on the weight. -/
theorem Noise.mass_eq_of_invariant {μ : Law (Str n)} (inv : ∀ π : Equiv.Perm (Fin n), μ.map (· ∘ π) = μ) (e e' : Str n)
    (h : hammingNorm e = hammingNorm e') : μ.mass e = μ.mass e' := by
  obtain ⟨π, rfl⟩ := exists_perm_of_weight_eq h
  exact (μ.mass_map_of_injective π.surjective.injective_comp_right e).symm.trans (congrArg (Law.mass · (e ∘ π)) (inv π))

theorem fixedWeight_map_perm (le : w ≤ n) (π : Equiv.Perm (Fin n)) : (fixedWeight n w).map (· ∘ π) = fixedWeight n w :=
  Law.ext_mass fun e => by
    obtain ⟨e, rfl⟩ : ∃ e' : Str n, e' ∘ π = e := ⟨e ∘ π.symm, by ext; simp⟩
    refine (Law.mass_map_of_injective _ π.surjective.injective_comp_right e).trans ?_
    rw [mass_fixedWeight le, mass_fixedWeight le, hammingNorm_comp_equiv]

/-- A uniform permutation of a string is uniform among the strings of its weight. -/
theorem law_perm_eq_fixedWeight (e : Str n) : (law fun π : Equiv.Perm (Fin n) => e ∘ π) = fixedWeight n (hammingNorm e) := by
  have sure : (law fun π : Equiv.Perm (Fin n) => e ∘ π).pr (hammingNorm · = hammingNorm e) = 1 :=
    (unif _).pr_eq_one fun π => hammingNorm_comp_equiv π e
  exact (Law.cond_eq_self (Law.pr_eq_one_iff.1 sure)).symm.trans (cond_weight_eq_fixedWeight
    (mass_eq_of_invariant fun σ => law_comp (law_mul_right σ) fun π : Equiv.Perm (Fin n) => e ∘ π) (sure ▸ one_pos))

/-! ## Bernoulli noise -/

theorem bernoulli_cond_weight (h0 : 0 ≤ η) (h1 : η ≤ 1) (pos : 0 < (binomial n η).mass w) :
    (bernoulliBits (Fin n) η).cond (hammingNorm · = w) = fixedWeight n w :=
  cond_weight_eq_fixedWeight (fun e e' h => by simp only [mass_bernoulli_eq_pow h0 h1, h])
    (by rwa [pr_bernoulli_hammingNorm h0 h1 (· = w), Fintype.card_fin])

theorem binomial_bind_fixedWeight (h0 : 0 ≤ η) (h1 : η ≤ 1) : (binomial n η).bind (fixedWeight n) = bernoulliBits (Fin n) η := by
  rw [← Law.map_bind_cond (bernoulliBits (Fin n) η) hammingNorm, bernoulli_map_hammingNorm h0 h1, Fintype.card_fin]
  exact Law.bind_congr_support _ fun w hw => (bernoulli_cond_weight h0 h1 (Law.mass_pos hw)).symm

/-- At the rate `w / n`, the weight `w` is the most likely of the `n + 1` weights. -/
theorem Noise.le_mass_binomial (le : w ≤ n) : 1 / (n + 1 : ℝ) ≤ (binomial n (w / n)).mass w := by
  rcases n.eq_zero_or_pos with rfl | pos
  · simp [Nat.le_zero.1 le, Law.mass_pure]
  let term (j : ℕ) := n.choose j * (w ^ j * (n - w) ^ (n - j))
  have step {j : ℕ} (h : j < n) : ∃ c, term (j + 1) * (j + 1) = c * ((n - j) * w) ∧ term j * (j + 1) = c * ((n - w) * (j + 1)) :=
    ⟨n.choose j * (w ^ j * (n - w) ^ (n - (j + 1))), by rw [mul_right_comm, Nat.choose_succ_right_eq]; ring,
      by simp only [term, show n - j = n - (j + 1) + 1 by omega]; ring⟩
  have largest (j : ℕ) (hj : j ≤ n) : term j ≤ term w := by
    rcases le_total j w with h | h
    · induction h using Nat.decreasingInduction with
      | self => rfl
      | of_succ j h ih =>
        obtain ⟨c, next, this⟩ := step (h.trans_le le)
        refine (Nat.le_of_mul_le_mul_right ?_ j.succ_pos).trans (ih (by omega))
        exact next ▸ this ▸ Nat.mul_le_mul_left c (Nat.mul_le_mul (by omega) h)
    · induction j, h using Nat.le_induction with
      | base => rfl
      | succ j h ih =>
        obtain ⟨c, next, this⟩ := step hj
        refine (Nat.le_of_mul_le_mul_right ?_ j.succ_pos).trans (ih (by omega))
        exact next ▸ this ▸ Nat.mul_le_mul_left c (Nat.mul_le_mul (by omega) (by omega))
  have n0 : (0 : ℝ) < n := Nat.cast_pos.2 pos
  have mass (j : ℕ) (hj : j ≤ n) : (binomial n (w / n)).mass j = term j / (n : ℝ) ^ n := by
    rw [mass_binomial (by positivity) ((div_le_one n0).2 (Nat.cast_le.2 le)), one_sub_div n0.ne', div_pow, div_pow,
      div_mul_div_comm, ← pow_add, Nat.add_sub_cancel' hj, ← mul_div_assoc]
    simp [term, Nat.cast_sub le]
  rw [div_le_iff₀' (by positivity)]
  calc 1 = ∑ j ∈ range (n + 1), (binomial n (w / n)).mass j :=
        (Law.sum_mass_of_subset _ fun j hj => mem_range_succ_iff.2 (le_of_mem_support_binomial hj)).symm
    _ ≤ ∑ _j ∈ range (n + 1), (binomial n (w / n)).mass w := sum_le_sum fun j hj => by
        rw [mass j (mem_range_succ_iff.1 hj), mass w le]
        exact div_le_div_of_nonneg_right (Nat.cast_le.2 (largest j (mem_range_succ_iff.1 hj))) (by positivity)
    _ = _ := by simp

/-- **From LPN to decoding,** at any rate that gives the weight `w` probability at least `1 / C`. -/
theorem decoding_of_lpn {C : ℝ} (h : (lpn k n η).SearchHard S ε) (h0 : 0 ≤ η) (h1 : η ≤ 1) (hC : 0 < C)
    (likely : 1 / C ≤ (binomial n η).mass w) : (decoding n k w).SearchHard S (C * ε) := by
  have pos := (one_div_pos.2 hC).trans_le likely
  have weight : (bernoulliBits (Fin n) η).pr (hammingNorm · = w) = (binomial n η).mass w := by
    rw [pr_bernoulli_hammingNorm h0 h1 (· = w), Fintype.card_fin, Law.mass]
  refine h.of_error_le hC.le fun E => ?_
  rw [← bernoulli_cond_weight h0 h1 pos]
  refine (Law.pr_cond_le (weight ▸ pos) E).trans ?_
  rw [weight]
  exact (div_le_div_of_nonneg_left (Law.pr_nonneg _ _) (one_div_pos.2 hC) likely).trans_eq (by simp [lpn, mul_comm])

theorem decoding_of_lpn_at_mean (h : (lpn k n (w / n)).SearchHard S ε) (le : w ≤ n) :
    (decoding n k w).SearchHard S ((n + 1) * ε) :=
  decoding_of_lpn h (by positivity) (div_le_one_of_le₀ (Nat.cast_le.2 le) n.cast_nonneg) (by positivity) (le_mass_binomial le)

/-- **From decoding to LPN,** if decoding is hard at every typical weight. -/
theorem lpn_of_decoding {typical : ℕ → Prop} (h : ∀ w, typical w → (decoding n k w).SearchHard S ε) (hε : 0 ≤ ε) (h0 : 0 ≤ η)
    (h1 : η ≤ 1) : (lpn k n η).SearchHard S (ε + (binomial n η).pr (¬typical ·)) := by
  rw [NoisyEquations.SearchHard, lpn, ← binomial_bind_fixedWeight h0 h1]
  rw [show NoisyEquations.planted ⟨unif _, unif (Str k), _⟩ = _ from (decoding n k 0).planted_mix (binomial n η) (fixedWeight n)]
  exact fun D hD => (binomial n η).ex_le_add_pr hε (fun _ => Law.pr_le_one _ _) fun w hw => h w (not_not.1 hw) D hD

end Cryptography
