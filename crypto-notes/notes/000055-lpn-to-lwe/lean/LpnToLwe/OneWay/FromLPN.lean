import LpnToLwe.Definitions
import Shared.Algebra.Codes.Random
import Shared.Algebra.Hamming
import Shared.Complexity.PolyTime.Calculus.Matrix
import Shared.Cryptography.Noise.LPN
import Shared.Cryptography.OneWay.Existence
import Shared.Cryptography.Spaces
import Shared.LinearAlgebra.GrowthTactic
import Shared.Probability.Concentration.Binomial

/-!
# Subexponentially hard LPN is a one-way function

Lemma 14.2. The function maps `A`, `x` and the coins of a sparse vector `e` to `A` and `A x + e`, and says whether `e`
is light. Most codes have no light codeword, and then every preimage contains the true `x`.

We raise the noise to the constant rate `1 / 256`, and take `A` as part of the input. That gives a function that is
computable in polynomial time, and so a one-way function in the usual sense.
-/

noncomputable section
namespace LpnToLwe
open Complexity Cryptography Filter Finset Matrix

variable {k m : ℕ}

/-- Each error is the product of eight coins. -/
def errorOfCoins (coins : Fin m → Str 8) : Str m := fun i => ∏ j, coins i j

/-- The one-way function. -/
def noisyEncoding (k : ℕ) (z : Matrix (Fin (8 * k)) (Fin k) F2 × Str k × (Fin (8 * k) → Str 8)) :
    (Matrix (Fin (8 * k)) (Fin k) F2 × Str (8 * k)) × Bool :=
  ((z.1, z.1 *ᵥ z.2.1 + errorOfCoins z.2.2), 2 * hammingNorm (errorOfCoins z.2.2) ≤ k)

theorem law_errorOfCoins : law errorOfCoins = bernoulliBits (Fin m) (1 / 256) := by
  refine law_eq_bernoulli (X := fun c : Str 8 => ∏ j, c j) ?_
  have one : ∀ a : F2, a = 1 ↔ a ≠ 0 := by decide
  rw [Law.pr_congr _ (F := fun c => ∀ j, c j = 1) fun c => by
      simp only [one, prod_ne_zero_iff, mem_univ, true_imp_iff],
    pr_unif_forall (· = 1), pr_unif_eq]
  norm_num

/-- The error is usually light, by Markov's inequality. -/
theorem pr_heavy_error_le (hk : 0 < k) :
    ((bernoulliBits (Fin (8 * k)) (1 / 256)).pr fun e => k < 2 * hammingNorm e) ≤ 1 / 16 := by
  have mean := ex_binomial_cast (p := 1 / 256) (by norm_num) (by norm_num) (8 * k)
  rw [pr_bernoulli_hammingNorm (by norm_num) (by norm_num) (k < 2 * ·), Fintype.card_fin]
  refine (Law.pr_mono _ fun w h => ?_).trans ((Law.pr_gt_le _ Nat.cast_nonneg (c := k / 2) (by positivity)).trans_eq
    (by rw [mean]; push_cast; field_simp; norm_num))
  exact (div_lt_iff₀' two_pos).2 (mod_cast h)

/-- A random code of rate `1 / 8` rarely has a non-zero codeword of weight at most `k`. -/
theorem pr_light_codeword_le :
    ((unif (Matrix (Fin (8 * k)) (Fin k) F2)).pr fun A => ∃ x, x ≠ 0 ∧ hammingNorm (A *ᵥ x) ≤ k) ≤ (1 / 2) ^ k := by
  have ball := (le_div_iff₀ (by positivity)).2
    (Code.ballVolume_mul_pow_le 2 (8 * k) k one_half_pos.le one_half_lt_one.le)
  rw [← pr_unif_equiv (transposeAddEquiv _ _ F2).toEquiv]
  simp only [AddEquiv.toEquiv_eq_coe, EquivLike.coe_coe, transposeAddEquiv_apply, mulVec_transpose]
  grw [LinearCode.pr_exists_light_encoding_le, ZMod.card, Fintype.card_fin, Fintype.card_fin, ball]
  rw [pow_mul, pow_mul, ← div_pow, ← div_pow, ← mul_pow]
  exact pow_le_pow_left₀ (by positivity) (by norm_num) k

/-- An inverter finds the secret, unless the error is heavy or the code has a light codeword. -/
theorem oneWay_noisyEncoding {S : ℕ} (hard : (lpn k (8 * k) (1 / 256)).SearchHard S (1 / 2)) (hk : 3 ≤ k) :
    OneWay (noisyEncoding k) S (3 / 4) := fun I hI => by
  have found : ((unif _).pr fun z => (I ((noisyEncoding k z).1, true)).2.1 = z.2.1) ≤ 1 / 2 := by
    have := hard (fun y => (I (y, true)).2.1) (IsProj.id.snd.fst.comp_circ (hI.comp_proj (IsProj.id.prodMk (.const _))))
    rw [lpn, ← law_errorOfCoins] at this
    simp only [pr_unif_prod]
    exact this
  have heavy : ((unif (Matrix (Fin (8 * k)) (Fin k) F2 × Str k × (Fin (8 * k) → Str 8))).pr fun z =>
      k < 2 * hammingNorm (errorOfCoins z.2.2)) ≤ 1 / 16 := by
    simpa only [pr_unif_prod, Law.ex_const, ← law_errorOfCoins, pr_law] using pr_heavy_error_le (k := k) (by omega)
  have ambiguous := (pr_unif_fst (Ξ := Str k × (Fin (8 * k) → Str 8)) _).trans_le
    (pr_light_codeword_le.trans (pow_le_pow_of_le_one (by norm_num) (by norm_num) hk))
  refine ((Law.pr_le_add _ fun z same => ?_).trans
    (add_le_add found ((Law.pr_or_le _ _ _).trans (add_le_add heavy ambiguous)))).trans (by norm_num)
  rcases lt_or_ge k (2 * hammingNorm (errorOfCoins z.2.2)) with h | light
  · exact .inr (.inl h)
  rw [show ((noisyEncoding k z).1, true) = noisyEncoding k z from Prod.ext rfl (decide_eq_true light).symm]
  generalize I (noisyEncoding k z) = z' at same
  simp only [noisyEncoding, Prod.mk.injEq, decide_eq_decide, light, iff_true] at same
  obtain ⟨⟨matrix, word⟩, light'⟩ := same
  refine or_iff_not_imp_left.2 fun ne => .inr ⟨_, sub_ne_zero.2 ne, ?_⟩
  rw [mulVec_sub, sub_eq_sub_iff_add_eq_add.2 ((matrix ▸ word).trans (add_comm _ _))]
  exact (hammingNorm_sub_le _ _).trans (by omega)

/-- **Lemma 14.2**, with a one-way function in the usual sense as its conclusion. -/
theorem SubexponentialLPN.oneWayFunctionExists {φ : ℝ} (h : SubexponentialLPN φ) (hφ : 0 < φ) :
    OneWayFunctionExists Subexponentially := by
  obtain ⟨θ, hθ, hard⟩ := h
  have computable : Efficient noisyEncoding := by unfold noisyEncoding errorOfCoins; efficient
  refine .of_weak (q := fun _ => 4) computable (by fun_prop) (by simp) ⟨θ / 2, by positivity, ?_⟩
  have rare : ∀ᶠ k : ℕ in atTop, (k : ℝ) ^ (-φ) ≤ 1 / 256 := by growth
  have size : ∀ᶠ k : ℕ in atTop,
      (2 : ℝ) ^ ⌊(k : ℝ) ^ (θ / 2)⌋₊ + 2 * (8 * k) * (k + 1) + k ≤ (2 : ℝ) ^ (k : ℝ) ^ θ := by growth
  filter_upwards [hard, rare, size, eventually_ge_atTop 3] with k hard rare size large
  convert oneWay_noisyEncoding (S := 2 ^ ⌊(k : ℝ) ^ (θ / 2)⌋₊)
    (lpn_search_mono hard le_rfl le_rfl rare (by norm_num) (Nat.le_floor (by push_cast; exact size))) large using 1
  norm_num

end LpnToLwe
