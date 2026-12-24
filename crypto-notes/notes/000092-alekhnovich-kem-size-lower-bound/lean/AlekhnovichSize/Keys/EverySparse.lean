import AlekhnovichSize.Keys.Weight
import AlekhnovichSize.Keys.EverySparse.RowSums
import AlekhnovichSize.Keys.EverySparse.Shortening
import Shared.LinearAlgebra.Binomial

/-!
# Finding every sparse vector (Lemma B.2)

A decoder is guaranteed to work only on random errors, but the recipient chooses its sparse vector after seeing the matrix. The
lemma removes that difficulty in four steps.

1. `exists_decoder_for_lighter`: when the matrix is uniform, the decoder can be made to find any fixed light error.
2. `exists_shortening`: show it random sums of the rows of a given matrix `H`, with a few columns deleted.
3. `RowTest.pr_falls_le`: for a fixed error, these sums are much worse than uniform rows for only a fraction `2^(-Ω(d²))` of
   the matrices.
4. That is small enough for a union bound over all light errors.

The paper's length `N` is `2k`. Increasing the weight is charged a factor `N²` here, where the paper has `(t + 1)²`.
-/

noncomputable section
namespace AlekhnovichSize
open Complexity Cryptography Finset Matrix Real EverySparse

private theorem card_sparse_le (N t : ℕ) : #{e : Str N | hammingNorm e ≤ t} ≤ (N + 1) ^ t := by
  refine le_trans ?_ (Nat.sum_choose_le_add_one_pow N t)
  simp only [← Noise.card_weight]
  exact (card_le_card fun e he => by simpa [Nat.lt_succ_iff] using he).trans card_biUnion_le

private theorem two_rpow_mono {x y : ℝ} (h : x ≤ y) : (2 : ℝ) ^ x ≤ 2 ^ y := rpow_le_rpow_of_exponent_le one_le_two h

/-- The bound for one error, with the paper's constants. -/
private theorem pr_falls_le_two_rpow {r d k : ℕ} (g : RowTest r (2 * k)) (hits : g.Hits (0.95 ^ (2 * d))) (hk : r + d = k)
    (d_le : 50 * d ≤ k) (large : (100 : ℝ) ≤ d) (few : (r : ℝ) ≤ 2 ^ (d / 100 : ℝ)) :
    ((unif (Words k k)).pr fun H => HasDistance H ∧
      ((unif _).ex fun U => g.mean (rowSums U H)) + r * (8 * 2 ^ (-(d / 100) : ℝ)) < (unif _).ex g.mean) ≤
      2 ^ (-0.09 * d ^ 2 : ℝ) := by
  have hk : (r + d : ℝ) = k := by exact_mod_cast hk
  have d_le : (50 * d : ℝ) ≤ k := by exact_mod_cast d_le
  obtain ⟨s, s_le, le_s⟩ : ∃ s : ℕ, (s : ℝ) ≤ 0.88 * d ∧ 0.88 * d < (s + 1 : ℝ) :=
    ⟨_, Nat.floor_le (by positivity), Nat.lt_floor_add_one _⟩
  have ρ : (0.95 : ℝ) ^ (2 * d) ≤ 2 ^ (-0.148 * d : ℝ) := by
    rw [pow_mul, rpow_mul_natCast zero_le_two]
    exact pow_le_pow_left₀ (by positivity) (by numerical) d
  refine (g.pr_falls_le (s := s) (μ := 2 ^ (-0.118 * d : ℝ)) (fun ζ h => (hits ζ h).trans ρ) (by positivity) ?_ ?_ ?_).trans ?_
  · rw [show (2 / 2 ^ r : ℝ) = 2 ^ (1 - r : ℝ) by simp [rpow_sub], ← rpow_add two_pos]
    exact two_rpow_mono (by push_cast; linarith)
  · rw [← rpow_mul_natCast zero_le_two, ← rpow_add two_pos]
    exact (two_rpow_mono (by push_cast; linarith)).trans (le_mul_of_one_le_left (by positivity) (by norm_num))
  · rw [← rpow_natCast, ← rpow_natCast, ← rpow_sub two_pos]
    exact two_rpow_mono (by push_cast; linarith)
  · refine (mul_le_mul_of_nonneg_right few (by positivity)).trans ?_
    rw [← rpow_sub two_pos, ← rpow_mul_natCast zero_le_two, ← rpow_add two_pos]
    exact two_rpow_mono (by nlinarith)

/-- **Lemma B.2.** Let a circuit solve `SD(2r, r, t)` with probability `ε`, and let `k = r + d`. Then for almost every `k × 2k`
matrix, a randomized circuit that calls it once finds *every* error of weight at most `t`, with a probability not much below `ε`. -/
theorem every_sparse_vector {r d k t T : ℕ} {ε : ℝ} {decode : Words r r × Str r → Str (2 * r)} (small : HasCirc decode T)
    (pos : 0 < ε) (solves : ε ≤ (SD (2 * r) r t).pr fun p => decode p.1 = p.2) (hk : r + d = k) (light : 10 * t ≤ k)
    (d_le : 50 * d ≤ k) (le_d : 100 * logb 2 (8 * (2 * k) ^ 3 / ε) ≤ d) (le_d_sq : 25 * (t + 1) * logb 2 (4 * k) ≤ d ^ 2) :
    ∃ R : Randomized (Words k k × Str k) (Str (2 * k)), HasGates R (60 * ((2 * k) ^ 5 + T)) ∧
      ((unif (Words k k)).pr fun H => ∃ e, hammingNorm e ≤ t ∧
        (R.pr fun f => f (H, H *ᵥ e) = e) < ε * (1 - t / (2 * r)) ^ (2 * d) / (2 * (2 * k) ^ 2)) ≤
      2 ^ (-d ^ 2 / 20 : ℝ) + 2 ^ (-0.06 * k : ℝ) := by
  rcases Nat.eq_zero_or_pos k with rfl | k0
  · refine ⟨.pure fun _ => 0, fun f hf => ?_, (Law.pr_le_one ..).trans (by simp; positivity)⟩
    obtain rfl : f = fun _ => 0 := by simpa using hf
    exact (IsProj.const _).hasCirc
  -- The circuit.
  obtain ⟨R₀, gates₀, finds⟩ := exists_decoder_for_lighter (t := t) small (by omega) (by omega)
  have N2 : (2 : ℝ) ≤ 2 * k := by exact_mod_cast (by omega : 2 ≤ 2 * k)
  have r_le : (r : ℝ) ≤ k := by exact_mod_cast (by omega : r ≤ k)
  obtain ⟨R, gates, tests⟩ := exists_shortening (m := k) (N := 2 * k) (δ := 2 * d) (η := ε / (2 * k) ^ 2) gates₀
    (fun e he => le_trans (div_le_div₀ (Law.pr_nonneg ..) solves (by positivity) (by push_cast; nlinarith)) (finds e he))
    (by omega) (by omega) (by omega) (by omega) (by omega)
  refine ⟨R, fun f hf => (gates f hf).mono (by have := Nat.pow_le_pow_left (show 2 * r ≤ 2 * k by omega) 5; omega), ?_⟩
  -- What the hypotheses say about the parameters.
  have ratio : 8 * (2 * k) ^ 3 / ε ≤ 2 ^ (d / 100 : ℝ) := (logb_le_iff_le_rpow one_lt_two (by positivity)).1 (by linarith)
  have length : (2 * k : ℝ) ≤ 2 ^ (d / 100 : ℝ) :=
    le_trans (by linarith [le_self_pow₀ (one_le_two.trans N2) three_ne_zero])
      ((le_div_self (by positivity) pos (solves.trans (Law.pr_le_one ..))).trans ratio)
  have large : (1 : ℝ) ≤ d / 100 := (rpow_le_rpow_left_iff one_lt_two).1 (by rw [rpow_one]; linarith)
  have gap : r * (8 * 2 ^ (-(d / 100) : ℝ)) ≤ ε / (2 * k) ^ 2 / 2 :=
    calc _ ≤ (k * (8 * (8 * (2 * k) ^ 3 / ε)⁻¹) : ℝ) := by rw [rpow_neg zero_le_two]; gcongr
      _ = _ := by field_simp
  have count : (#{e : Str (2 * k) | hammingNorm e ≤ t} : ℝ) ≤ 2 ^ (d ^ 2 / 25 : ℝ) := by
    refine le_trans (b := (4 * k : ℝ) ^ (t + 1)) ?_ ((logb_le_iff_le_rpow one_lt_two (by positivity)).1 ?_)
    · exact_mod_cast (card_sparse_le _ t).trans ((Nat.pow_le_pow_left (by omega) t).trans
        (Nat.pow_le_pow_right (show 0 < 4 * k by omega) t.le_succ))
    · rw [logb_pow]; push_cast; linarith
  -- Each light error is missed for very few matrices of large distance.
  have one (e) (he : hammingNorm e ≤ t) : ((unif (Words k k)).pr fun H => HasDistance H ∧
      (R.pr fun f => f (H, H *ᵥ e) = e) < ε * (1 - t / (2 * r)) ^ (2 * d) / (2 * (2 * k) ^ 2)) ≤ 2 ^ (-0.09 * d ^ 2 : ℝ) := by
    obtain ⟨g, hits, mean, bounds⟩ := tests e he
    refine le_trans (Law.pr_mono _ fun H => And.imp_right fun missed => ?_)
      (pr_falls_le_two_rpow g hits hk d_le (by linarith) (by linarith))
    contrapose! missed
    refine le_trans (le_of_eq (by push_cast; ring)) ((mul_le_mul_of_nonneg_left (b := ε / (2 * k) ^ 2 / 2) (by linarith)
      ((even_two_mul d).pow_nonneg _)).trans (bounds H))
  -- The union bound.
  refine le_trans (Law.pr_le_add _ fun H ⟨e, he, missed⟩ => ?_) (add_le_add
    ((Law.pr_exists_mem_le_card_mul _ {e | hammingNorm e ≤ t} fun e he => one e (mem_filter.1 he).2).trans ?_)
    ((pr_light_codeword_le k (2 * k)).trans ?_))
  · exact or_iff_not_imp_right.2 fun far => ⟨e, by simpa using he, fun ζ h₁ h₂ h₃ => far ⟨ζ, h₁, h₂, h₃⟩, missed⟩
  · refine (mul_le_mul_of_nonneg_right count (by positivity)).trans ?_
    rw [← rpow_add two_pos]
    exact two_rpow_mono (by linarith)
  · rw [← rpow_natCast, ← rpow_sub two_pos]
    exact two_rpow_mono (by push_cast; linarith)

end AlekhnovichSize
