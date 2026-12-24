import PermutedCodes.HeavyNoise.ManyBlocks
import PermutedCodes.Tower.Codes

/-!
# Every constant noise rate (Theorem 9.1 and Remark 9.5)

Given the key, the rows of a permuted code are independent noisy codewords, so the tests `B` and `B'` recognize every code
of low enough degree. Over a large enough fixed field, the codes of the tower have such a degree and still have linear
dual distance.
-/

noncomputable section

namespace PermutedCodes

open Complexity Finset Equiv Filter Topology

namespace HeavyNoise

variable {K : Type} [Field K] [Fintype K] {N Q k : ℕ} {C : LinearCode K (Fin N)} {η : ℝ}

/-! ## The rows of a permuted code -/

/-- One sample of a permuted code, for a fixed key. -/
def sample (C : LinearCode K (Fin N)) (η : ℝ) (σ : Perm (Fin N)) (π : Fin N → Perm K) : Law (Fin N → K) :=
  (unif C).bind fun c => Law.pi fun i => resample η (π i (c.1 (σ i)))

theorem le_pr_permutedCode {E : (Fin Q → Fin N → K) → Prop} {a : ℝ} (h : ∀ σ π, a ≤ ((sample C η σ π).iid (Fin Q)).pr E) :
    a ≤ (permutedCode C η Q).pr E := by
  have rows : permutedCode C η Q = (unif _).bind fun σ => (unif _).bind fun π => (sample C η σ π).iid (Fin Q) := by
    simp only [sample, Law.pi_bind, ← unif_pi]
    rfl
  simp only [rows, Law.pr_bind]
  exact Law.const_le_ex _ fun σ => Law.const_le_ex _ (h σ)

theorem isNoisyWord_sample (hη : η ∈ Set.Icc (0 : ℝ) (1 - 1 / k)) (σ : Perm (Fin N)) (π : Fin N → Perm K) :
    IsNoisyWord k (1 - η) C (sample C η σ π) := by
  classical
  let clean (c : C) (i : Fin N) := π i (c.1 (σ i))
  let noisy (c : C) := Law.pi fun i => resample η (clean c i)
  have entry (c i) := Law.pr_pi_apply (fun i => resample η (clean c i)) i (· = clean c i)
  have one (c i) : 1 - η ≤ (noisy c).pr (· i = clean c i) := by
    rw [entry, sub_le_comm, ← Law.pr_not]
    exact pr_resample_ne hη.1 _
  have two (c i i') :
      (noisy c).pr (· i = clean c i) / k ≤ (noisy c).pr fun y => y i = clean c i ∧ y i' = clean c i' := by
    rw [div_eq_mul_one_div]
    obtain rfl | ne := eq_or_ne i i'
    · simpa only [and_self] using mul_le_of_le_one_right (Law.pr_nonneg ..) (by linarith [hη.1, hη.2])
    have both := Law.pr_pi_forall_mem (fun i => resample η (clean c i)) {i, i'} fun i a => a = clean c i
    simp only [prod_pair ne, ← entry, forall_mem_insert, mem_singleton, forall_eq] at both
    exact both ▸ mul_le_mul_of_nonneg_left (by linarith [hη.2, one c i']) (Law.pr_nonneg ..)
  refine ⟨σ, π, C × (Fin N → K), (unif C).bind fun c => (noisy c).map (c, ·), Prod.snd,
    fun ω => {i | ω.2 i ≠ clean ω.1 i}, rfl, fun ω => ⟨ω.1, ω.1.2, by simp [clean]⟩, fun i => ?_, fun i i' => ?_⟩
  · simpa using Law.const_le_ex (unif C) (one · i)
  · simpa [← Law.ex_div_const] using Law.ex_mono (unif C) (two · i i')

/-! ## The advantage of the two tests -/

/-- The advantage in Theorem 9.1(a) is at least the inverse polynomial `1 / (2 k N ^ Δ)`. -/
theorem inv_poly_le (hk : 0 < k) (pos : 0 < N) (hη : η ≤ 1 - 1 / k) :
    (1 / (2 * k * N ^ Nat.clog 2 (k ^ 2)) : ℝ) ≤ (1 - η) ^ height 2 N / 2 :=
  calc _ = (1 / (k * N ^ Nat.clog 2 (k ^ 2)) : ℝ) / 2 := by ring
    _ ≤ (1 / k : ℝ) ^ height 2 N / 2 := by
      rw [div_pow, one_pow]
      gcongr
      exact_mod_cast pow_height_two_le hk pos
    _ ≤ _ := by gcongr; linarith

section
variable [DecidableEq K] (hk : 2 ≤ k) (hC : HasLowDegree k C) (hq : 64 * rho k ^ 2 ≤ Fintype.card K)
  (large : Large k (Fintype.card K) N)
include hk hC hq large

theorem le_adv_flatTest (hη : η ∈ Set.Icc (0 : ℝ) (1 - 1 / k)) (hQ : height 2 N ≤ Q) :
    (1 - η) ^ height 2 N / 2 ≤ Adv (flatTest k) (permutedCode C η Q) := by
  have pos : (0 : ℝ) < 1 / k := by positivity
  have rate : 1 / k ≤ 1 - η := le_sub_comm.1 hη.2
  have structured := le_pr_permutedCode fun σ π =>
    ((isNoisyWord_sample hη σ π).le_acceptance hk (pos.trans_le rate) hC hq large).trans_eq (pr_flatTest _ hQ).symm
  have uniform : acceptance k (unif (Fin N → K)) ≤ falseAlarm (Fintype.card K) (height 2 N) N * (1 - η) ^ height 2 N :=
    (acceptance_unif_le (by omega) (by have := large.ten_le; omega)).trans <| le_of_eq_of_le (by simp [div_eq_mul_inv])
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ pos.le rate _) (falseAlarm_nonneg ..))
  rw [Adv, unif_fun (Fin Q), pr_flatTest _ hQ]
  linarith

theorem le_adv_repeatedTest (hη : η ∈ Set.Icc (0 : ℝ) (1 - 1 / k)) (hQ : numBlocks k N * height 2 N ≤ Q) :
    1 - totalError (Fintype.card K) N ≤ Adv (repeatedTest k) (permutedCode C η Q) := by
  have structured := le_pr_permutedCode fun σ π =>
    (isNoisyWord_sample hη σ π).le_pr_repeatedTest hk (le_sub_comm.1 hη.2) hC hq large hQ
  have uniform := pr_repeatedTest_unif_le (K := K) (by omega) (by have := large.ten_le; omega) hQ
  rw [Adv, unif_fun (Fin Q), totalError]
  linarith

theorem heavyNoiseBounds : HeavyNoiseBounds k (flatTest k) (repeatedTest k) C := by
  have rows : ⌈2 * Real.logb 2 N⌉₊ = height 2 N := mod_cast (height_eq 2 N).symm
  simp only [HeavyNoiseBounds, rows]
  have pos : 0 < N := by have := large.ten_le; omega
  refine ⟨pow_height_two_le (by omega) pos, fun η hη =>
    ⟨fun Q hQ => ⟨inv_poly_le (by omega) pos hη.2, le_adv_flatTest hk hC hq large hη hQ⟩, fun Q hQ => ?_⟩⟩
  exact le_of_eq_of_le (by rw [totalError, falseAlarm]; ring)
    (le_adv_repeatedTest hk hC hq large hη (le_of_eq_of_le (by rw [numBlocks]; ring) hQ))

end

/-! ## The codes -/

theorem rho_le_ell (k : ℕ) : 8 * rho k ≤ ell k := Nat.le_pow_clog one_lt_two _

theorem exists_ell_eq (hk : 2 ≤ k) : ∃ e ≥ 3, ell k = 2 ^ e :=
  ⟨_, (Nat.pow_le_pow_iff_right one_lt_two).1 (le_trans (by have := @rho_pos k; omega) (rho_le_ell k)), rfl⟩

theorem exists_ell_sq_eq (hk : 2 ≤ k) : ∃ b ≥ 1, 2 ^ b = ell k ^ 2 :=
  let ⟨e, _, h⟩ := exists_ell_eq hk
  ⟨e * 2, by omega, by rw [h, pow_mul]⟩

theorem rho_sq_le_ell_sq (k : ℕ) : 64 * rho k ^ 2 ≤ ell k ^ 2 :=
  le_of_eq_of_le (by ring) (Nat.pow_le_pow_left (rho_le_ell k) 2)

/-- The codes of Proposition 7.1 have `D / N ≤ 4 / ℓ ≤ 1 / (2 ρ)`. -/
theorem hasLowDegree_of_tower (hC : IsTowerCode (ell k) C) : HasLowDegree k C := by
  obtain ⟨J, X, length, effective, degree, code⟩ := hC.exists_curve
  have big := rho_le_ell k
  generalize ell k = ℓ at *
  have points : 2 * rho k * (2 * ℓ + 1) ≤ ℓ ^ 2 - ℓ := Nat.le_sub_of_add_le <| by
    have := Nat.mul_le_mul_right ℓ big
    have := Nat.mul_le_mul_right ℓ hC.1.eight_le
    linarith
  refine ⟨X, effective, ?_, code.subset⟩
  rw [degree]
  exact_mod_cast le_of_eq_of_le (mul_assoc ..).symm ((Nat.mul_le_mul_right _ points).trans length.ge)

omit [Fintype K] in
theorem HasLowDegree.isAGCode (hk : 0 < k) : HasLowDegree k C → IsAGCode (1 / (2 * rho k)) C := fun ⟨X, _, low, code⟩ => by
  have := rho_pos hk
  refine ⟨X, ?_, code⟩
  rw [one_div, inv_mul_eq_div, le_div_iff₀' (by positivity)]
  exact_mod_cast low

/-- The family of Theorem 9.1. -/
theorem exists_family [Coded K] (hk : 2 ≤ k) (card : Fintype.card K = ell k ^ 2) :
    ∃ C : CodeFamily K, C.Explicit ∧ (∀ n, IsTowerCode (ell k) (C.code n)) ∧
      ∀ n : ℕ, n ≤ C.N n ∧ C.N n ≤ ell k ^ 3 * max n 1 ∧ n < dualDistance (C.code n) := by
  have hK : Tower.IsSquareField K (ell k) := ⟨exists_ell_eq hk, card⟩
  generalize ell k = ℓ at *
  obtain ⟨C, explicit, tower, size⟩ := Tower.exists_family hK
  refine ⟨C, explicit, tower, fun n => ?_⟩
  obtain ⟨J, above, below, length, dual⟩ := size n
  refine ⟨?_, ?_, lt_of_le_of_lt (mod_cast above) dual⟩
  · exact above.trans (Nat.le_of_dvd (Nat.pos_of_ne_zero (C.N_ne_zero n)) (Dvd.intro_left _ length.symm))
  · exact length.trans_le ((Nat.mul_le_mul (Nat.sub_le ..) below).trans_eq (by ring))

/-- If the length is linear in `n`, then polynomially many samples are at most a power of `n`. -/
theorem exists_power_ge {N f : ℕ → ℕ} {c : ℕ} (linear : ∀ n, N n ≤ c * max n 1) (hf : Shared.PolyBounded f) :
    ∃ d : ℕ, ∀ᶠ n in atTop, f (N n) ≤ n ^ d :=
  Shared.polyBounded_iff_eventually.1 (hf.comp (.mono (by fun_prop) linear))

end HeavyNoise

open HeavyNoise

/-- **Remark 9.5.** -/
theorem heavy_noise_all_codes : HeavyNoiseAllCodes := by
  classical
  intro k hk K _ _ _ hq
  obtain ⟨N₀, large⟩ := eventually_atTop.1 (eventually_large k (Fintype.card K))
  exact ⟨flatTest k, repeatedTest k, N₀, polyTime_flatTest k, polyTime_repeatedTest k, fun N hN X effective low C sub =>
    heavyNoiseBounds hk ⟨X, effective, low, sub⟩ hq (large N hN)⟩

/-- **Remark 9.5, last sentence.** Over a field with `ℓ ^ 2` elements, where `ℓ ≥ 8 ρ`, this covers `deg G ≤ 3 N / (ℓ - 1)`. -/
theorem heavy_noise_square_fields {k ℓ : ℕ} (hk : 2 ≤ k) (hℓ : 8 * rho k ≤ ℓ) (K : Type) [Field K] [Fintype K] [Coded K]
    (card : Fintype.card K = ℓ ^ 2) : ∃ (B B' : Test K) (N₀ : ℕ), PolyTime B ∧ PolyTime B' ∧
      ∀ N ≥ N₀, ∀ X : Curve K N, 0 ≤ X.G → (ℓ - 1) * deg X.G ≤ 3 * N →
        ∀ C : LinearCode K (Fin N), (C : Set (Fin N → K)) ⊆ X.code → HeavyNoiseBounds k B B' C := by
  obtain ⟨B, B', N₀, fast, fast', bounds⟩ := heavy_noise_all_codes k hk K
    (card ▸ le_of_eq_of_le (by ring) (Nat.pow_le_pow_left hℓ 2))
  refine ⟨B, B', N₀, fast, fast', fun N hN X effective low => bounds N hN X effective ?_⟩
  have := rho_pos (k := k) (by omega)
  have := mul_le_mul_of_nonneg_right (show (6 * rho k : ℤ) ≤ ℓ - 1 by omega) (deg_nonneg effective)
  linarith

/-- **Theorem 9.1.** -/
theorem every_noise_rate : EveryNoiseRate := by
  classical
  intro k hk K _ _ _ card
  obtain ⟨C, explicit, tower, size⟩ := exists_family hk card
  have low (n) := hasLowDegree_of_tower (tower n)
  obtain ⟨N₀, large⟩ := eventually_atTop.1 (eventually_large k (Fintype.card K))
  exact ⟨C, flatTest k, repeatedTest k, N₀, explicit, polyTime_flatTest k, polyTime_repeatedTest k,
    fun n => (low n).isAGCode (by omega), fun n hn => by simpa only [max_eq_left hn] using size n,
    fun n hn => heavyNoiseBounds hk (low n) (card ▸ rho_sq_le_ell_sq k) (large _ hn)⟩

/-- The conjecture fails at every noise rate below 1, over some fixed field. -/
theorem conjecture_fails_at_every_rate : ∀ η ∈ Set.Ico (0 : ℝ) 1, ∃ b ≥ 1,
    ∀ (K : Type) [Field K] [Fintype K] [Coded K], Fintype.card K = 2 ^ b → ¬ PermutedCodesConjecture K η := by
  classical
  intro η hη
  obtain ⟨k, hk, rate⟩ : ∃ k : ℕ, 2 ≤ k ∧ η ≤ 1 - 1 / k := by
    obtain ⟨k, h⟩ := exists_nat_one_div_lt (sub_pos.2 hη.2)
    have : k ≠ 0 := by rintro rfl; norm_num at h; linarith [hη.1]
    exact ⟨k + 1, by omega, by push_cast; linarith⟩
  obtain ⟨b, hb, field⟩ := exists_ell_sq_eq hk
  refine ⟨b, hb, fun K _ _ _ card conjecture => ?_⟩
  rw [field] at card
  obtain ⟨C, explicit, tower, size⟩ := exists_family hk card
  have low (n) := hasLowDegree_of_tower (tower n)
  obtain ⟨d, enough⟩ := exists_power_ge (fun n => (size n).2.1) (polyBounded_rows (k := k) (by omega))
  have long : Tendsto C.N atTop atTop := tendsto_atTop_mono (fun n => (size n).1) tendsto_id
  refine not_negligible ?_ (conjecture C explicit (fun n => (size n).2.2.le) d _ (polyTime_repeatedTest k))
  refine tendsto_adv ((tendsto_totalError (Fintype.card K)).comp long) ?_
  filter_upwards [enough, long.eventually (eventually_large k (Fintype.card K))] with n hQ large
  exact le_adv_repeatedTest hk (low n) (card ▸ rho_sq_le_ell_sq k) large ⟨hη.1, rate⟩ hQ

end PermutedCodes
