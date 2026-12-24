import PRFDepth.Statements
import PRFDepth.Distinguisher.AllLengths
/-!
# A useless distinguisher, with explicit bounds (Proposition 6.1)

A length `k ≥ 1` is relevant at the parameter `n` if `8 e n ≤ k`, and we take `a k = k / 4`, `ρ = 2 σ` and `t = n`.
-/
noncomputable section
namespace PRFDepth
open Cryptography Finset

theorem sum_half_pow_div_le (I : Finset ℕ) : ∑ i ∈ I, (1 : ℝ) / 2 ^ (i / 32) ≤ 64 := by
  have blocks (N : ℕ) : ∑ i ∈ range (32 * N), (1 : ℝ) / 2 ^ (i / 32) = 64 - 64 / 2 ^ N := by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Nat.mul_succ, sum_range_add, ih, sum_congr rfl (g := fun _ => (1 : ℝ) / 2 ^ N) fun i hi => by
        rw [show (32 * N + i) / 32 = N by have := mem_range.1 hi; omega], sum_const, card_range, nsmul_eq_mul, pow_succ]
      field_simp
      ring
  obtain ⟨N, hN⟩ := I.exists_nat_subset_range
  exact (sum_le_sum_of_subset_of_nonneg (hN.trans (range_mono (by omega))) fun _ _ _ => by positivity).trans
    ((blocks N).trans_le (sub_le_self _ (by positivity)))

theorem sum_two_rpow_neg_le {N : Finset ℕ} (large : ∀ n ∈ N, 5 ≤ n) : ∑ n ∈ N, 2 * (2 : ℝ) ^ (-(n : ℝ)) ≤ 1 / 8 := by
  obtain ⟨M, below⟩ := N.exists_nat_subset_range
  have geometric : ∑ n ∈ N, (2⁻¹ : ℝ) ^ n ≤ 2⁻¹ ^ 5 / (1 - 2⁻¹) :=
    (sum_le_sum_of_subset_of_nonneg (fun n hn => mem_Ico.2 ⟨large n hn, mem_range.1 (below hn)⟩) fun _ _ _ => by positivity).trans
      (geom_sum_Ico_le_of_lt_one (by norm_num) (by norm_num))
  simp only [Real.rpow_neg zero_le_two, Real.rpow_natCast, ← inv_pow, ← mul_sum]
  linarith

/-- **Proposition 6.1.** -/
theorem useless_distinguisher : UselessDistinguisher := by
  intro m r w l e σ L G R seeds hG calls hσ hm hR
  let V (n : ℕ) := hG.scoring n (fun k => 1 ≤ k ∧ 8 * e n ≤ k) fun k => k / 4
  have few (n : ℕ) : 2 * (r n * w n : ℝ) ≤ 2 ^ (e n : ℝ) := by rw [Real.rpow_natCast]; exact_mod_cast calls n
  have sound (n : ℕ) (long : (2 * σ n) ^ r n * (2 * n + r n) ≤ G.outputLength n) : (V n).Sound (2 * 2 ^ (-(n : ℝ))) := by
    have one : (1 : ℝ) ≤ σ n := by exact_mod_cast hσ n
    refine soundness hG (ρ := 2 * σ n) (by linarith) (few n) (fun k hl ⟨pos, hk⟩ => ?_) ?_
    · have stretch : (m k : ℝ) ≤ σ n * k := by exact_mod_cast hm n k pos hl
      have room : (8 : ℝ) * e n ≤ k := by exact_mod_cast hk
      nlinarith [(e n).cast_nonneg (α := ℝ)]
    · rw [seeds]
      exact_mod_cast (Nat.mul_le_mul_left _ (by omega : n + n ≤ 2 * n + r n)).trans long
  have stable (n k : ℕ) (pos : 1 ≤ k) (hk : 8 * e n ≤ k) : (V n).StableAt k (1 / 2 ^ (k / 32 * 4)) := by
    refine (stability_of_few_calls hG (relevant := fun k => 1 ≤ k ∧ 8 * e n ≤ k) ⟨pos, hk⟩ (few n)
      (by linarith [k.cast_nonneg (α := ℝ)])).mono ?_
    have room : (8 : ℝ) * e n ≤ k := by exact_mod_cast hk
    have floor : (8 : ℝ) * (k / 32 * 4 : ℕ) ≤ k := by exact_mod_cast (by omega : 8 * (k / 32 * 4) ≤ k)
    rw [one_div, ← Real.rpow_natCast, ← Real.rpow_neg zero_le_two]
    exact Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
  have B : Budget V (fun n => 384 ≤ n ∧ (2 * σ n) ^ r n * (2 * n + r n) ≤ G.outputLength n) (fun _ : ℕ => R) (· + 384)
      fun i => 1 / 2 ^ ((i + 384) / 32) :=
    { δ n := 2 * 2 ^ (-(n : ℝ))
      S i := 2 ^ ((i + 384) / 32)
      β i := 1 / 2 ^ ((i + 384) / 32 * 4)
      δ_pos n := by positivity
      ε_pos i := by positivity
      sound n hn := sound n hn.2
      blind i := ⟨one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ one_le_two (by omega)), L (i + 384),
        fun c y => (hR _ c y).mono le_rfl le_rfl fun q hq => ⟨hq.1, fun n u h => stable n _ (by omega) (hq.2 n u h)⟩⟩
      sum_δ N large := sum_two_rpow_neg_le fun n hn => le_trans (by norm_num) (large n hn).1
      sum_β I := by
        refine (sum_le_sum (g := fun i => 3 / 2 ^ 12 * ((1 : ℝ) / 2 ^ (i / 32))) fun i _ => ?_).trans ?_
        · have term (x : ℝ) (hx : 1 ≤ x) : (2 * x + 1) * (1 / x ^ 4) / (1 / x) ^ 2 ≤ 3 / x := by
            have pos : 0 < x := by linarith
            rw [show (2 * x + 1) * (1 / x ^ 4) / (1 / x) ^ 2 = (2 + 1 / x) / x by field_simp]
            exact div_le_div_of_nonneg_right (by linarith [(div_le_one pos).2 hx]) pos.le
          rw [pow_mul, Nat.cast_pow, Nat.cast_ofNat]
          refine (term _ (one_le_pow₀ one_le_two)).trans_eq ?_
          rw [show (i + 384) / 32 = i / 32 + 12 by omega, pow_add]
          field_simp
        · rw [← mul_sum]
          linarith [sum_half_pow_div_le I] }
  obtain ⟨f, T, accepts, rejects, useless⟩ := B.exists_pair hG
  exact ⟨f, T, accepts, fun n large long => rejects n ⟨large, long⟩, fun k hk => Nat.sub_add_cancel hk ▸ useless (k - 384)⟩

end PRFDepth
