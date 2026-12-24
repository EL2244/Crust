import DecodingToLWE.BinaryProblems.NoiseRate
import DecodingToLWE.BinaryProblems.SystematicForm

/-! # From one syndrome to many LPN samples (Lemma 8.1 and Proposition 8.2 (a))

In systematic form a syndrome consists of a few LPN samples. To make more, add up `2 t` of them at a time. If the syndrome is
real, the sums look like fresh LPN samples, and if it is uniform they look uniform. Both claims come from `Tools/RandomSums`, and
so they too rest on the hardness of decoding.

Unlike the paper's lemma, this one does not keep the original instance in view or condition the errors. The folder `LongLists`
builds its encryption in a way that needs neither. -/

noncomputable section
namespace DecodingToLWE
open Classical Matrix
local prefix:max "#" => Fintype.card
local notation "F₂" => ZMod 2

/-- LPN with noise rate `p` whose secret is one half of a vector of weight `t`. -/
abbrev sparseSecretLPN (m N : Type) [Fintype m] [Fintype N] (t : ℕ) (p : ℝ) :=
  noisyEquations (unif (Matrix m N F₂)) ((· ∘ Sum.inl) <$> exactWeight F₂ (N ⊕ N) t) (iid (sparseEntry F₂ p) m)

variable {N m : Type} [Fintype N] [Fintype m] {t K j : ℕ} {p : ℝ}

/-- **The hybrids of Step 3.** If a subset sum with `t` summands is hard, then so is LPN whose errors are those of a sum. -/
theorem Decoding.hybrids [Subroutines] {u C : Type} [Fintype u] [Fintype C] {D : Law (C → ℤ)} {e : N ⊕ N → ℤ}
    (h : ProgramHard (knapsack (u → F₂) D).adv (K ^ 90)) (weight : Always D (HasOnes t)) (he : HasOnes t e) (rows : #N < #u)
    (room : #C + 2 * t ≤ 2 * #N) (two : 2 ≤ K) (hN : 2 * #N ≤ K) (hm : #m ≤ K) :
    ProgramHard (noisyEquations (unif (Matrix m N F₂)) ((· ∘ Sum.inl) <$> modulo 2 (ones (N ⊕ N) t))
      (iid (inRing F₂ ((· ⬝ᵥ e) <$> ones _ (2 * t))) m)).adv (K ^ 20) := by
  have size : #(N ⊕ N) = 2 * #N := by rw [Fintype.card_sum, two_mul]
  have hM : #(N ⊕ N) ≤ K := by omega
  replace hN : #N ≤ K := by omega
  have := Gates.bits (L := K ^ 2) (by poly)
  -- Each step ends with the passage to systematic form, which loses a factor 4.
  have loss : 4 * ((K ^ 40 : ℕ) : ℝ)⁻¹ ≤ ((K ^ 30 : ℕ) : ℝ)⁻¹ := by
    simpa only [Nat.cast_ofNat] using mul_inv_le_inv (F := 4) (L := K ^ 40) (L' := K ^ 30) (Nat.pow_pos (by omega)) (by poly)
  -- H₀ and H₁: sums of real samples look like LPN samples. No sum meets more than the `t` errors that there are.
  have never : ((ones (N ⊕ N) (2 * t)).pr fun f => t < hammingNorm (f * e)) = 0 :=
    pr_eq_zero fun f _ => not_lt.2 (he.2 ▸ hammingNorm_comp_le_hammingNorm (f · * ·) fun _ => mul_zero _)
  have h₀₁ := (manySums_sparse (a := 40) h weight rows two two hN hM hm e (by rw [he.2]; omega)
    (never.trans_le (by positivity))).reduces
    (moreSamples_of_manySums (B := gates (K ^ 2)) _ _ _) (by poly) (by poly) (by poly) loss
  -- H₁ and H₂: the given samples look uniform.
  have h₁₂ := ((h.mono (L' := K ^ (40 + 12)) (Nat.pow_pos (by omega)) (by poly)).more_summands (w := 0) weight rows.le (by omega)
    two two (by poly) hM).reduces ((systematic_of_subsetSum (B := gates (K ^ 2)) _).laws _
      (moreSamples_prog (m := m) (modulo 2 (ones _ (2 * t)))) rfl rfl) (by poly) (by poly) (by poly) loss
  -- H₂ and H₃: sums of uniform samples look uniform.
  have h₂₃ := (manySums_uniform (a := 40) h weight rows two two hN hM hm (by omega)).reduces
    (moreSamples_of_manySums (B := gates (K ^ 2)) _ _ _) (by poly) (by poly) (by poly) loss
  rw [he.arranged_eq] at h₀₁
  rw [Nat.add_zero] at h₁₂
  rw [systematic_uniform, iid, pi_unif, ← noisy_random_eq _ _ (unif _)] at h₂₃
  intro A attack
  replace attack := ((attackOps_mono (L := K ^ 30) (by poly)).lift attack).le (d := K ^ 30) (by poly)
  have three := mul_inv_le_inv (F := 3) (L := K ^ 30) (L' := K ^ 20) (Nat.pow_pos (by omega)) (by poly)
  rw [Nat.cast_ofNat] at three
  have h₁₃ := (Decision.adv_triangle _ _ _ A).trans (add_le_add (h₁₂ A attack) (h₂₃ A attack))
  have h₀₃ := (Decision.adv_triangle _ _ _ A).trans (add_le_add ((Decision.adv_symm _ _ A).trans_le (h₀₁ A attack)) h₁₃)
  exact h₀₃.trans (by linarith only [three])

/-- If decoding is hard for a slightly shortened code, then LPN is hard at the rate of Lemma 8.1 and at every higher rate, with
a sparse secret and with a uniform one. -/
theorem Decoding.lpn [Subroutines]
    (h : ProgramHard (searchSyndrome (Fin (#N + 1)) (exactWeight F₂ (Fin (2 * #N - 2 * t)) t)).adv (K ^ 4000)) (two : 2 ≤ K)
    (hN : 2 * #N ≤ K) (hm : #m ≤ K) (ht : 6 * t ≤ #N) (lo : (1 - (1 - 3 * (t : ℝ) / #N) ^ t) / 2 ≤ p) (hi : p ≤ 1 / 2) :
    ProgramHard (sparseSecretLPN m N t p).adv K ∧ ProgramHard (LPN m N F₂ p).adv K := by
  have size : #(N ⊕ N) = 2 * #N := by rw [Fintype.card_sum, two_mul]
  have unknowns : #N ≤ K := by omega
  have pos (a : ℕ) : 0 < K ^ a := Nat.pow_pos (by omega)
  obtain ⟨e, he⟩ := exists_hasOnes (M := N ⊕ N) (n := t) (by omega)
  obtain ⟨η, η0, small, rate⟩ := Decoding.exists_noiseRate he size ht
  have syndrome := Decoding.pseudorandom (K := K ^ 90) (h.mono (Nat.pow_pos (pos _)) (by poly)) (by poly) (by poly) (by poly)
    (fun _ => True) (by rw [Law.pr_true]; exact inv_le_one_of_one_le₀ (Nat.one_le_cast.2 (pos _)))
  rw [Law.cond_true] at syndrome
  have sums := Decoding.hybrids (m := m) syndrome (always_hasOnes (by rw [Fintype.card_fin]; omega)) he (by simp)
    (by rw [Fintype.card_fin]; omega) two hN hm
  rw [rate, Decoding.modulo_ones] at sums
  have sparse := sums.noisier η0 (small.trans lo) hi (pos 15) (by poly)
  exact ⟨sparse.mono (by omega) (by poly), sparse.equations_mono le_rfl le_rfl (by omega) (by poly)⟩

/-- **Lemma 8.1.** If decoding `t` errors at length 2 n + 2 is K ^ 20000 · 2 ^ (16 t² / n)-hard, then LPN with `n` unknowns is
`K`-hard at every noise rate `p` with 1 - 2 p ≤ (1 - 3 t / n) ^ t. -/
theorem Decoding.many_samples [Subroutines] (h : ProgramHard (decoding (#N + 1) t).adv (K ^ 20000 * 2 ^ j))
    (few : 16 * t ^ 2 ≤ j * #N) (hN : 2 * (#N + 1) ≤ K) (hm : #m ≤ K) (ht : 6 * t ≤ #N)
    (lo : (1 - (1 - 3 * (t : ℝ) / #N) ^ t) / 2 ≤ p) (hi : p ≤ 1 / 2) :
    ProgramHard (sparseSecretLPN m N t p).adv K ∧ ProgramHard (LPN m N F₂ p).adv K := by
  have two : 2 ≤ K := by omega
  have unknowns : #N ≤ K := by omega
  refine Decoding.lpn (Decoding.shorten (j := j) (h.mono (by positivity) (Nat.mul_le_mul_right _ (by poly))) (by poly) (by poly)
    (by poly) (by omega) (by omega) ?_) two (by omega) hm ht lo hi
  calc 4 * t * (2 * (#N + 1) - (2 * #N - 2 * t)) ≤ 4 * t * (2 * t + 2) := Nat.mul_le_mul_left _ (by omega)
    _ ≤ 16 * t ^ 2 := by linarith [Nat.le_self_pow two_ne_zero t]
    _ ≤ j * (2 * #N - 2 * t) := few.trans (Nat.mul_le_mul_left _ (by omega))

/-- **Proposition 8.2 (a).** If decoding `t` errors is hard, then LPN is hard at every noise rate from 2 t² / k up. -/
theorem lpn_of_decoding [Subroutines] {k m : ℕ} (h : ProgramHard (decoding (k + 1) t).adv (K ^ 20001)) (few : 16 * t ^ 2 ≤ k)
    (hk : 2 * (k + 1) ≤ K) (hm : m ≤ K) (lo : 2 * (t : ℝ) ^ 2 / k ≤ p) (hi : p ≤ 1 / 2) :
    ProgramHard (LPN (Fin m) (Fin k) F₂ p).adv K := by
  have two : 2 ≤ K := by omega
  have square : t ≤ t ^ 2 := Nat.le_self_pow two_ne_zero t
  have rate : (1 - (1 - 3 * (t : ℝ) / k) ^ t) / 2 ≤ p := by
    have small : 3 * (t : ℝ) / k ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast (by omega : 3 * t ≤ k)) k.cast_nonneg
    have bernoulli := one_add_mul_le_pow (a := -(3 * (t : ℝ) / k)) (by linarith) t
    have nonneg : 0 ≤ 2 * (t : ℝ) ^ 2 / k := by positivity
    rw [← sub_eq_add_neg, show (t : ℝ) * -(3 * t / k) = -(3 / 2) * (2 * t ^ 2 / k) by ring] at bernoulli
    linarith
  have many := Decoding.many_samples (N := Fin k) (m := Fin m) (t := t) (K := K) (j := 1) (p := p)
  rw [Fintype.card_fin, Fintype.card_fin] at many
  exact (many (h.mono (by positivity) (by poly)) (by omega) hk hm (by omega) rate hi).2

/-! ## A constant noise rate

Under Polylog-Decoding, the encryption with a short key (Section 9) uses O(√n) errors. The noise rate then stays below a constant
less than 1/2. -/

theorem exp_le_bias {n c : ℕ} (ht : 6 * t < n) (few : t ^ 2 ≤ c * n) : Real.exp (-(6 * c)) ≤ (1 - 3 * (t : ℝ) / n) ^ t := by
  have pos : (0 : ℝ) < n := Nat.cast_pos.2 (by omega)
  have half : 3 * (t : ℝ) / n ≤ 1 / 2 := by rw [div_le_div_iff₀ pos two_pos]; exact_mod_cast (by omega : 3 * t * 2 ≤ 1 * n)
  have total : t * (3 * (t : ℝ) / n) ≤ 3 * c := by
    rw [← mul_div_assoc, div_le_iff₀ pos]; exact_mod_cast (by linarith : t * (3 * t) ≤ 3 * c * n)
  have nonneg : 0 ≤ 3 * (t : ℝ) / n := by positivity
  generalize 3 * (t : ℝ) / n = x at *
  refine (Real.exp_le_exp.2 (show _ ≤ t * -(2 * x) by linarith)).trans ?_
  rw [Real.exp_nat_mul]
  refine pow_le_pow_left₀ (Real.exp_pos _).le ?_ t
  rw [Real.exp_neg, ← one_div, div_le_iff₀ (Real.exp_pos _)]
  linarith [mul_le_mul_of_nonneg_left (Real.add_one_le_exp (2 * x)) (show 0 ≤ 1 - x by linarith),
    mul_nonneg nonneg (sub_nonneg.2 half)]

/-- **LPN at a constant noise rate** is as hard as decoding with `t² ≤ c n` errors, up to a constant power. -/
theorem constant_noise_lpn [Subroutines] (c : ℕ) : ∃ (p : ℝ) (C n₀ : ℕ), 0 ≤ p ∧ p < 1 / 2 ∧ 0 < C ∧
    ∀ n ≥ n₀, ∀ (t K : ℕ) (m N : Type) [Fintype m] [Fintype N],
      t ^ 2 ≤ c * n → #N + 1 = n → 2 * n ≤ K → #m ≤ K → ProgramHard (decoding n t).adv (K ^ C) →
      ProgramHard (sparseSecretLPN m N t p).adv K ∧ ProgramHard (LPN m N F₂ p).adv K := by
  obtain ⟨C, hC⟩ : ∃ C, 20000 + 32 * c ≤ C := ⟨_, le_rfl⟩
  have pos := Real.exp_pos (-(6 * (2 * c : ℕ)))
  have le : Real.exp (-(6 * (2 * c : ℕ))) ≤ 1 := Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity))
  refine ⟨(1 - Real.exp (-(6 * (2 * c : ℕ)))) / 2, C, 72 * c + 2, by linarith, by linarith, by omega, ?_⟩
  rintro _ large t K m N _ _ few rfl hK hm h
  have two : 2 ≤ K := by omega
  replace few : t ^ 2 ≤ 2 * c * #N := few.trans ((Nat.mul_le_mul_left c (show _ ≤ 2 * #N by omega)).trans_eq (by ring))
  have ht : 6 * t < #N := lt_of_not_ge fun many => by
    linarith [Nat.mul_le_mul many many, Nat.mul_lt_mul_of_pos_right (show 72 * c < #N by omega) (show 0 < #N by omega)]
  exact Decoding.many_samples (j := 32 * c) (h.mono (by positivity) (by poly)) (by linarith) hK hm ht.le
    (by linarith [exp_le_bias ht few]) (by linarith)

end DecodingToLWE
