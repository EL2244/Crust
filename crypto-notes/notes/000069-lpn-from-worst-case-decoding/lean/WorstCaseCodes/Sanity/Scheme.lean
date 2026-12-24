import Shared.Cryptography.Noise.Alekhnovich
import Shared.Cryptography.Noise.FixedWeight
import Shared.Cryptography.Noise.Sanity
import WorstCaseCodes.Alekhnovich.Scheme

/-!
# Tests of the statements about Alekhnovich's scheme

The statements cover about `√k` errors, of either kind, and the scheme is broken with too few. The bit 1 decrypts to a fair
coin. The bit 0 decrypts correctly with probability `1 - o(1)` for `k ^ (1/2 - ε)` errors, and to a coin with a small constant
bias at the rate `1 / √k`. Amplification by repetition is proved only for the shared library's variant of the scheme, which is
the one that `public_keys_below_quarter` uses.
-/

noncomputable section
namespace WorstCaseCodes
open Complexity Cryptography Filter Matrix

/-! ## About `√k` errors are covered -/

theorem sqrt_rate_covered :
    ∀ᶠ k : ℕ in atTop, NoiseAtLeast ((k : ℝ) ^ (-0.51 : ℝ)) (bernoulliBits (Fin (2 * k)) (1 / √k)) := by
  have range : ∀ᶠ k : ℕ in atTop, (k : ℝ) ^ (-0.51 : ℝ) ≤ 1 / √k ∧ 1 / √k ≤ 1 / 2 := by growth
  exact range.mono fun k both => .inl ⟨_, both.1, both.2, rfl⟩

theorem sqrt_weight_covered : ∀ᶠ k : ℕ in atTop, NoiseAtLeast ((k : ℝ) ^ (-0.51 : ℝ)) (fixedWeight (2 * k) ⌈√k⌉₊) := by
  have range : ∀ᶠ k : ℕ in atTop, (k : ℝ) ^ (-0.51 : ℝ) * (2 * k : ℕ) ≤ ⌈√k⌉₊ ∧ 2 * ⌈√k⌉₊ ≤ 2 * k := by growth
  exact range.mono fun k both => .inr ⟨_, both.1, both.2, rfl⟩

/-! ## Errors are needed -/

/-- At a rate below `1 / k` there are usually no errors, and Gaussian elimination breaks LPN. -/
theorem not_lpnHard_of_one_lt {φ : ℝ} (lt : 1 < φ) : ¬LPNHard φ := fun hard => by
  have low : ∀ᶠ k : ℕ in atTop, 0 ≤ (k : ℝ) ^ (-φ) ∧ (k : ℝ) ^ (-φ) ≤ 1 / 2 - 1 / (k : ℝ) ^ 1 := by growth
  have room : ∀ᶠ k : ℕ in atTop, 2 * k ≤ k ^ 6 ∧ 21 * (2 * k) ^ 5 + 2 * k * (2 * k) ≤ k ^ 6 ∧
      1 / (k ^ 6 : ℕ) + 2 * k * (k : ℝ) ^ (-φ) < 1 / 2 ∧ (1 : ℝ) / 2 ^ k ≤ 1 / 2 := by growth
  obtain ⟨k, search, many, size, small, half⟩ := ((DecisionLPN.search hard low 6).and room).exists
  have clean : (lpn k (2 * k) 0).SearchHard _ _ := (search (2 * k) many).of_close (P' := lpn k (2 * k) 0) (Close.refl _)
    (Close.refl _) (Noise.close_bernoulli _ _ _)
  have solved := lpn_without_noise (clean.mono size le_rfl) (by omega)
  rw [Fintype.card_fin, sub_zero, abs_of_nonneg (by positivity), pow_mul', sq, div_mul_cancel_right₀ (by positivity),
    ← one_div] at solved
  push_cast at solved small
  linarith

/-- The scheme does not hide its bit if the errors are usually zero. The test takes the dot product of the ciphertext with
the sum of the columns of `A`. -/
theorem alekhnovichScheme_needs_errors {k S : ℕ} {ε : ℝ} {errors : Law (Str (2 * k))} (pos : 0 < k)
    (size : 4 * k * (k + 1) ≤ S) (hides : (alekhnovichScheme k errors).Hides S ε) :
    1 / 4 - errors.pr (· ≠ 0) ≤ ε := by
  have p := IsProj.id (α := Equations k (2 * k) × Str (2 * k))
  have test := ringCirc_F2.dotProduct (p.snd.hasCirc (s := 0)) (ringCirc_F2.mulVec (p.fst.fst.hasCirc (s := 0))
    ((IsProj.const (fun _ => 1 : Str k)).hasCirc (s := 0)))
  have advantage := (abs_le.1 (hides 1 0 _ (test.mono (by simp only [Fintype.card_fin]; nlinarith)))).2
  have ones : (fun _ => 1 : Str k) ≠ 0 := fun zero => one_ne_zero (congrFun zero ⟨0, pos⟩)
  have one : (((alekhnovichScheme k errors).view fun _ => 1).pr
      fun x => ¬x.2 ⬝ᵥ x.1.1 *ᵥ (fun _ => 1 : Str k) = 1) ≤ 1 / 2 + 1 / 4 := by
    simp only [Encryption.view, alekhnovichScheme, ite_true, Law.pr_bind, Law.pr_map, Law.ex_bind, Law.ex_map, Law.ex_const]
    refine (Law.ex_le_add_pr _ (bad := fun A => A *ᵥ (fun _ => 1 : Str k) = 0) (by norm_num)
      (fun _ => Law.pr_le_one _ _) fun A nonzero => ?_).trans (add_le_add le_rfl ?_)
    · rw [Law.pr_not, pr_eq_of_unif (Noise.law_dotProduct nonzero) 1, ZMod.card]
      norm_num
    · rw [pr_eq_of_unif (Noise.law_mulVec ones) 0, Fintype.card_fun, ZMod.card, Fintype.card_fin]
      exact one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast Nat.pow_le_pow_right two_pos (by omega : 2 ≤ 2 * k))
  have zero : (((alekhnovichScheme k errors).view fun _ => 0).pr
      fun x => x.2 ⬝ᵥ x.1.1 *ᵥ (fun _ => 1 : Str k) = 1) ≤ errors.pr (· ≠ 0) := by
    simp only [Encryption.view, alekhnovichScheme, zero_ne_one, ite_false, Law.pr_bind, Law.pr_map, Law.ex_bind, Law.ex_map]
    refine Law.ex_le_const _ fun A => Law.ex_le_const _ fun s => Law.ex_le_const _ fun e =>
      Law.ex_le_const_support _ fun y hy => Law.pr_mono _ fun e' odd clean => ?_
    obtain ⟨-, columns, -⟩ := (Law.mem_support_cond (pr_unif_pos ⟨0, by simp⟩)).1 hy
    rw [clean, add_zero, dotProduct_mulVec, columns, zero_dotProduct] at odd
    exact zero_ne_one odd
  rw [Law.pr_not] at one
  linarith

/-! ## The two decryption errors -/

/-- An encryption of 0 is decrypted wrongly only if the two errors meet an odd number of times. -/
theorem alekhnovichScheme_error_zero {k : ℕ} (errors : Law (Str (2 * k))) :
    ((alekhnovichScheme k errors).gen.ex fun keys => (alekhnovichScheme k errors).error keys 0) =
      errors.ex fun e => errors.pr fun e' => e' ⬝ᵥ e ≠ 0 := by
  have each (A s e) : (alekhnovichScheme k errors).error ((A, A *ᵥ s + e), e) 0 = errors.pr fun e' => e' ⬝ᵥ e ≠ 0 := by
    simp only [Encryption.error, alekhnovichScheme, zero_ne_one, ite_false, Law.pr_bind, Law.pr_map]
    refine (Law.ex_congr_support _ fun y hy => ?_).trans (Law.ex_const _ _)
    obtain ⟨-, columns, right⟩ := (Law.mem_support_cond (pr_unif_pos ⟨0, by simp⟩)).1 hy
    rw [dotProduct_add, dotProduct_mulVec, columns, zero_dotProduct, zero_add] at right
    simp [add_dotProduct, right]
  exact ((unif _).ex_congr fun A => ((unif _).ex_congr fun s => errors.ex_congr (each A s)).trans (Law.ex_const _ _)).trans
    (Law.ex_const _ _)

/-- At the rate `η = O(1 / √k)` that probability stays away from 1/2, and at lower rates it tends to 0. -/
theorem alekhnovichScheme_error_zero_bernoulli (k : ℕ) {η : ℝ} (h0 : 0 ≤ η) (h1 : η ≤ 1) :
    ((alekhnovichScheme k (bernoulliBits _ η)).gen.ex fun keys => (alekhnovichScheme k (bernoulliBits _ η)).error keys 0) =
      1 / 2 - (1 - 2 * η ^ 2) ^ (2 * k) / 2 := by
  have wrong (x : F2) : (if x ≠ 0 then 1 else 0 : ℝ) = 1 / 2 - bitSign x / 2 := by
    rcases F2.eq_zero_or_one x with rfl | rfl <;> norm_num
  rw [alekhnovichScheme_error_zero]
  simp only [Law.pr_eq]
  rw [Law.ex_comm]
  simp only [wrong, Law.ex_sub, Law.ex_const, Law.ex_div_const, Alekhnovich.bias_innerProduct h0 h1]

/-- Two errors of weight `t` seldom have a position in common. -/
theorem alekhnovichScheme_error_zero_fixedWeight {k t : ℕ} (le : t ≤ 2 * k) :
    ((alekhnovichScheme k (fixedWeight _ t)).gen.ex fun keys => (alekhnovichScheme k (fixedWeight _ t)).error keys 0) ≤
      t ^ 2 / (2 * k) := by
  have position (i : Fin (2 * k)) : (fixedWeight (2 * k) t).pr (· i ≠ 0) = t / (2 * k) := by
    have same (j) : (fixedWeight (2 * k) t).pr (· j ≠ 0) = (fixedWeight (2 * k) t).pr (· i ≠ 0) := by
      conv_rhs => rw [← fixedWeight_map_perm le (Equiv.swap i j)]
      simp only [Law.pr_map, Function.comp_apply, Equiv.swap_apply_left]
    have total : ∑ j, (fixedWeight (2 * k) t).pr (· j ≠ 0) = t := by
      simp only [Law.pr_eq, ← Law.ex_sum]
      refine (Law.ex_congr_support _ fun e he => ?_).trans (Law.ex_const _ _)
      rw [← (mem_support_fixedWeight le).1 he, hammingNorm_eq_sum]
      simp
    simp only [same, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at total
    rw [← total, show (2 * k : ℝ) = (2 * k : ℕ) by push_cast; rfl, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.2 i.pos.ne')]
  rw [alekhnovichScheme_error_zero]
  refine Law.ex_le_const_support _ fun e he => le_trans (Law.pr_mono _ fun e' odd => ?_)
    ((Law.pr_exists_mem_le_card_mul _ {i | e i ≠ 0} fun i _ => (position i).le).trans_eq ?_)
  · obtain ⟨i, -, common⟩ := Finset.exists_ne_zero_of_sum_ne_zero odd
    exact ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ i, right_ne_zero_of_mul common⟩, left_ne_zero_of_mul common⟩
  · rw [sq, mul_div_assoc, ← (mem_support_fixedWeight le).1 he]
    rfl

/-- With Alekhnovich's own parameters, an encryption of 0 is decrypted correctly with probability `1 - o(1)`. -/
theorem alekhnovichScheme_decrypts_zero {ε δ : ℝ} (pos : 0 < ε) (lt : ε < 1 / 2) (hδ : 0 < δ) : ∀ᶠ k : ℕ in atTop,
    let E := alekhnovichScheme k (fixedWeight _ ⌈(k : ℝ) ^ (1 / 2 - ε)⌉₊)
    (E.gen.ex fun keys => E.error keys 0) ≤ δ := by
  have few : ∀ᶠ k : ℕ in atTop, ⌈(k : ℝ) ^ (1 / 2 - ε)⌉₊ ≤ 2 * k ∧
      (⌈(k : ℝ) ^ (1 / 2 - ε)⌉₊ : ℝ) ^ 2 / (2 * k) ≤ δ := by growth
  exact few.mono fun k both => (alekhnovichScheme_error_zero_fixedWeight both.1).trans both.2

/-- Under a nonzero secret key, an encryption of 1 is decrypted to a fair coin. -/
theorem alekhnovichScheme_error_one {k : ℕ} (errors : Law (Str (2 * k))) (key : Equations k (2 * k)) {e : Str (2 * k)}
    (nonzero : e ≠ 0) : (alekhnovichScheme k errors).error (key, e) 1 = 1 / 2 := by
  simpa [Encryption.error, alekhnovichScheme, F2.ne_one_iff] using pr_eq_of_unif (Noise.law_dotProduct nonzero) 0

end WorstCaseCodes
