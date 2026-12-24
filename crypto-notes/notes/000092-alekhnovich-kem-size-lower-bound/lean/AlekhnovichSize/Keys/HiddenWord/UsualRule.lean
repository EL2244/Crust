import AlekhnovichSize.Keys.HiddenWord.Check
import AlekhnovichSize.Keys.HiddenWord.HardToFind
import Shared.Cryptography.Noise.LPN
import Shared.LinearAlgebra.Estimates

/-!
# No efficient predictor beats the usual rule (Lemma B.4, Steps 3 and 4)

If the sender's error is hard to find, then so is an error with `O(log M)` fewer ones, and its syndrome looks random. Here `M`
is a bound on the length and on the recipient's circuits. So a predictor scores the same in the check on real and on uniform
syndromes. At most one word `z B + y` is light, and the algorithm of Goldreich and Levin finds `z` if the predictor has a large
term there. With that term removed, nothing is left that could pass the check. So the predictor does no better than the usual
rule `⟨z, B f⟩`.

To lower the noise rate, the paper computes a second moment. Here it is enough that the extra errors are absent with probability
`1 / poly(M)`.
-/

noncomputable section
namespace AlekhnovichSize.HiddenWord
open Complexity Cryptography Cube Finset Matrix Real

variable {k M : ℕ} {p δ : ℝ} {y : Words k k → Str (2 * k)} {D : Words k k × Str k → F2}

/-- The paper's set `𝒳`: some nontrivial sum of the rows of `B` has weight at most `n / 10`. -/
def HasLightSum (B : Words k k) : Prop := ∃ z, z ≠ 0 ∧ 10 * hammingNorm (z ᵥ* B) ≤ 2 * k

theorem pr_hasLightSum_le (k : ℕ) : (unif (Words k k)).pr HasLightSum ≤ exp (-k / 400) := by
  refine (Law.pr_exists_le_card_mul_const _ (p := 2 ^ (0.469 * (2 * k : ℕ) : ℝ) / 2 ^ (2 * k)) fun z => ?_).trans
    (le_trans (le_of_eq ?_) (light_fraction_le k))
  · by_cases zero : z = 0
    · rw [Law.pr_eq_zero _ fun _ h => h.1 zero]; positivity
    simp only [ne_eq, zero, not_false_eq_true, true_and]
    rw [pr_unif_comp (law_vecMul zero) (10 * hammingNorm · ≤ 2 * k), pr_unif, card_str, Nat.cast_pow, Nat.cast_ofNat]
    exact div_le_div_of_nonneg_right (card_light_le _) (by positivity)
  · rw [card_str, pow_mul', Nat.cast_pow, Nat.cast_ofNat]
    field_simp

/-- Outside `𝒳`, at most one word `z B + y` has weight `n / 20` or less. -/
theorem exists_only_light (B : Words k k) (y : Str (2 * k)) :
    ∃ x, ¬HasLightSum B → ∀ w ≠ x, k < 10 * hammingNorm (w ᵥ* B + y) := by
  by_cases some : ∃ x, 10 * hammingNorm (x ᵥ* B + y) ≤ k
  · refine some.imp fun x light far w ne => not_le.1 fun also => far ⟨w - x, sub_ne_zero.2 ne, ?_⟩
    have := hammingNorm_sub_le (w ᵥ* B + y) (x ᵥ* B + y)
    rw [add_sub_add_right_eq_sub, ← sub_vecMul] at this
    omega
  · exact ⟨0, fun _ w _ => not_le.1 fun light => some ⟨w, light⟩⟩

/-- The sender's error is the sum of an error from `μ`, whose syndrome looks random, and one from `γ`, which is enough to
randomize its inner product with every word of weight above `n / 20`. -/
structure Splitting (χ μ γ : Law (Str (2 * k))) (M : ℕ) : Prop where
  sum : χ = γ.bind fun g => μ.map (· + g)
  random : (syndromeDecoding k μ).map Prod.fst ≈[M ^ 15, 1 / M ^ 15] unif _
  damps : ∀ x, k < 10 * hammingNorm x → |γ.bias x| ≤ 2 / M

/-- **Step 3: a smaller noise rate.** -/
theorem exists_splitting (hard : Unpredictable (syndromeDecoding k (bernoulliBits (Fin (2 * k)) p)) (M ^ 345) (1 / M ^ 365))
    (p1 : p ≤ 1 / 40) (errors : 5 * log M ≤ p * k) (pos : 0 < k) (length : 2 * k ≤ M) :
    ∃ μ γ, Splitting (bernoulliBits (Fin (2 * k)) p) μ γ M := by
  have M1 : (1 : ℝ) ≤ M := by exact_mod_cast show 1 ≤ M by omega
  have k0 : (0 : ℝ) < k := by exact_mod_cast pos
  obtain ⟨q, q0, hq⟩ : ∃ q, 0 ≤ q ∧ q * k = 5 * log M :=
    ⟨5 * log M / k, by have := log_nonneg M1; positivity, div_mul_cancel₀ _ k0.ne'⟩
  have q1 : q ≤ p := le_of_mul_le_mul_right (hq.trans_le errors) k0
  obtain ⟨p', -, -, split⟩ := exists_bernoulli_add (ι := Fin (2 * k)) q0 q1 (by linarith)
  have sum : bernoulliBits (Fin (2 * k)) p = (bernoulliBits _ q).bind fun g => (bernoulliBits _ p').map (· + g) :=
    split.trans (Law.ext' fun φ => by simp only [Law.ex_bind, Law.ex_map, Law.ex_comm (bernoulliBits _ p'), add_comm])
  have inverse (c : ℕ) : exp (-(c * log M)) = 1 / M ^ c := by rw [Real.exp_neg, exp_nat_mul, exp_log (by positivity), one_div]
  have absent : 1 / M ^ 20 ≤ (bernoulliBits (Fin (2 * k)) q).mass 0 := by
    simp only [mass_bernoulli_eq_pow q0 (show q ≤ 1 by linarith), hammingNorm_zero, pow_zero, one_mul, ← inverse]
    exact le_trans (exp_le_exp.2 (by simp; linarith)) (exp_neg_two_mul_le_one_sub_pow q0 (by linarith) _)
  have hard' : Unpredictable (syndromeDecoding k (bernoulliBits (Fin (2 * k)) p')) ((M ^ 15) ^ 23) (1 / (M ^ 15 : ℕ) ^ 23) := by
    intro find small
    have found := hard find (small.mono (by rw [← pow_mul]))
    simp only [syndromeDecoding, sum, Law.pr_bind, Law.pr_map, Law.ex_comm (unif (Words k k))] at found ⊢
    have := (Law.mass_mul_le_ex _ (fun _ => Law.ex_nonneg _ _ fun _ => Law.pr_nonneg _ _) 0).trans found
    simp only [add_zero] at this
    refine le_of_mul_le_mul_left (a := (1 / M ^ 20 : ℝ)) (le_trans ?_ (this.trans_eq (by push_cast; field_simp))) (by positivity)
    exact mul_le_mul_of_nonneg_right absent (Law.ex_nonneg _ _ fun _ => Law.pr_nonneg _ _)
  have : M ≤ M ^ 15 := Nat.le_self_pow (by omega) _
  refine ⟨_, _, sum, Indist.mono (syndrome_pseudorandom_of_search hard' (by omega) (by omega) (by omega)) le_rfl (by simp), ?_⟩
  intro x heavy
  have : (k : ℝ) < 10 * hammingNorm x := by exact_mod_cast heavy
  rw [bias_bernoulli q0 (by linarith), abs_of_nonneg (pow_nonneg (by linarith) _)]
  calc _ ≤ exp (-((1 : ℕ) * log M)) := (one_sub_pow_le_exp_neg_mul (by linarith) _).trans (exp_le_exp.2 (by push_cast; nlinarith))
    _ ≤ _ := by rw [inverse, pow_one]; gcongr; norm_num

private theorem glSize_le (length : k ≤ M) (large : 1000 ≤ M) : glSize k M M ≤ M ^ 14 := by
  have step (c : ℕ) : 1000 * M ^ c ≤ M ^ (c + 1) := by rw [pow_succ']; gcongr
  have h₃ : k * M ^ 2 ≤ M ^ 3 := by rw [pow_succ' M 2]; gcongr
  have h₄ : k * M ^ 2 + 3 ≤ M ^ 4 := by linarith [show _ ≤ M ^ 4 from step 3, Nat.one_le_pow 3 M (by omega)]
  calc _ ≤ M * (M ^ 4 * M ^ 8 + (M ^ 4) ^ 3) := by
        unfold glSize
        gcongr
        exacts [by omega, by linarith [show _ ≤ M ^ 8 from step 7, Nat.le_self_pow (n := 7) (by omega) M]]
    _ = 2 * M ^ 13 := by ring
    _ ≤ _ := le_trans (by omega) (step 13)

/-- **Step 4.** For almost every matrix, some usual rule is nearly as good as the predictor `D`. -/
theorem Splitting.pr_beats_le {χ μ γ : Law (Str (2 * k))} (split : Splitting χ μ γ M) (nonneg : ∀ x, 0 ≤ χ.bias x) (pos : 0 < k)
    (length : 2 * k ≤ M) (large : 1000 ≤ M) (hy : HasCirc y M) (hD : HasCirc D M) :
    ((unif _).pr fun B => ¬HasLightSum B ∧ ∀ z, χ.bias (z ᵥ* B + y B) + 4 / M ≤ padCorrelation χ B (y B) (D ⟨B, ·⟩)) ≤ 1 / M := by
  have M1 : (1000 : ℝ) ≤ M := by exact_mod_cast large
  let Beats (B : Words k k) := ¬HasLightSum B ∧ ∀ z, χ.bias (z ᵥ* B + y B) + 4 / M ≤ padCorrelation χ B (y B) (D ⟨B, ·⟩)
  choose x only using fun B => exists_only_light B (y B)
  -- If a circuit `z` takes care of the one light word, then the check tells real syndromes from uniform ones wherever `D` wins.
  have rare {z : Words k k → Str k} (hz : HasCirc z (M ^ 14)) :
      ((unif _).pr fun B => Beats B ∧ (z B = x B ∨ |coeffAt (bitSign <| D ⟨B, ·⟩) (x B)| ≤ 2 / M)) ≤ 1 / M ^ 11 := by
    have h₁ : M ≤ M ^ 14 := Nat.le_self_pow (by omega) _
    have h₅ : (2 * k) ^ 5 ≤ M ^ 14 := (Nat.pow_le_pow_left length 5).trans (Nat.pow_le_pow_right (by omega) (by omega))
    have h₁₅ : 1000 * M ^ 14 ≤ M ^ 15 := by rw [pow_succ' M 14]; gcongr
    have same := ex_gap_score_sq_le (split.random.mono (by omega) le_rfl) pos γ (hy.mono h₁) (hD.mono h₁) hz
    calc _ ≤ (unif _).pr fun B => (8 / M ^ 2) ^ 2 ≤ gap μ B (score γ B (y B) (D ⟨B, ·⟩) (z B)) ^ 2 := by
          refine Law.pr_mono _ fun B ⟨⟨far, beats⟩, gone⟩ => pow_le_pow_left₀ (by positivity) ?_ 2
          have real := sq_le_score_syndrome γ B (y B) _ (z B) split.sum (nonneg _) (by positivity) (beats _)
          have ideal := score_uniform_le γ B (y B) _ (z B) (fun w ne => split.damps _ (only B far w ne)) gone
          exact le_trans (le_of_eq (by ring)) (sub_le_sub real ideal)
      _ ≤ 64 * (1 / M ^ 15) / (8 / M ^ 2) ^ 2 :=
          (Law.pr_ge_le _ (fun _ => sq_nonneg _) (by positivity)).trans (div_le_div_of_nonneg_right same (by positivity))
      _ = _ := by field_simp; norm_num
  -- Where the term of the light word is small, any circuit will do. Where it is large, we use Goldreich–Levin.
  have small := rare (IsProj.const 0).hasCirc
  have big := pr_correlated_le (μ := unif _) (y := id) (x := x) (good := Beats) (M := M) (by omega) (fun z hz =>
    le_trans (Law.pr_mono _ fun B h => ⟨h.1, .inl h.2⟩) (rare (hz.mono (glSize_le (by simp; omega) large)))) hD
  refine le_trans (le_trans (Law.pr_le_add _ fun B beats => ?_) (add_le_add small big)) ?_
  · have : coeffAt (bitSign <| D ⟨B, ·⟩) (x B) = 2 * (agreement (D ⟨B, ·⟩) (x B) - 1 / 2) := by
      simp only [coeffAt, bitSign_mul_bitSign, Law.ex_ite, agreement, dotProduct_comm]
      ring
    refine (le_total |agreement (D ⟨B, ·⟩) (x B) - 1 / 2| (1 / M)).imp (fun le => ⟨beats, .inr ?_⟩) fun le => ⟨beats, le⟩
    rw [this, abs_mul, abs_two, div_eq_mul_one_div 2]
    gcongr
  · have : (k : ℝ) ≤ M := by exact_mod_cast show k ≤ M by omega
    calc _ = (4 * k * M ^ 2 + 5 : ℝ) / M ^ 11 := by rw [Fintype.card_fin]; ring
      _ ≤ (M ^ 4 : ℝ) / M ^ 5 := by
          refine div_le_div₀ (by positivity) ?_ (by positivity) (pow_le_pow_right₀ (by linarith) (by omega))
          nlinarith [show (4 * k + 5 : ℝ) ≤ M ^ 2 by nlinarith, show (1 : ℝ) ≤ M ^ 2 by nlinarith]
      _ = _ := by field_simp

/-- **Only a hidden word lets an efficient recipient predict the pad.** If the sender's error is hard to find, then the
correlation of any small circuit is little more than the chance that the public word hides a sparse one. -/
theorem padCorrelation_le_pr_hidden
    (hard : Unpredictable (syndromeDecoding k (bernoulliBits (Fin (2 * k)) p)) (M ^ 345) (1 / M ^ 365)) (p0 : 0 ≤ p)
    (p1 : p ≤ 1 / 40) (errors : 10 * log M ≤ p * k) (pos : 0 < k) (length : 2 * k ≤ M) (large : 1000 ≤ M) (δ0 : 0 ≤ δ)
    (hy : HasCirc y M) (hD : HasCirc D M) :
    ((unif _).ex fun B => padCorrelation (bernoulliBits _ p) B (y B) (D ⟨B, ·⟩)) ≤
      ((unif _).pr fun B => ∃ ξ, IsHiddenWord p δ B (y B) ξ) + (δ + 6 / M) := by
  have M1 : (1 : ℝ) ≤ M := by exact_mod_cast show 1 ≤ M by omega
  have bias := bias_bernoulli (ι := Fin (2 * k)) p0 (by linarith)
  obtain ⟨μ, γ, split⟩ := exists_splitting hard p1 (by linarith [log_nonneg M1]) pos length
  have beats := split.pr_beats_le (fun x => bias x ▸ pow_nonneg (by linarith) _) pos length large hy hD
  have light : (unif (Words k k)).pr HasLightSum ≤ 1 / M := by
    rw [← exp_log (show (0 : ℝ) < 1 / M by positivity), one_div, log_inv]
    exact (pr_hasLightSum_le k).trans (exp_le_exp.2 (by nlinarith [k.cast_nonneg (α := ℝ)]))
  have exceptions := (Law.pr_or_le _ (fun B => ∃ ξ, IsHiddenWord p δ B (y B) ξ) _).trans
    (add_le_add le_rfl ((Law.pr_or_le _ _ _).trans (add_le_add light beats)))
  refine le_trans (Law.ex_le_add_pr _ (c := δ + 4 / M) (by positivity) (fun _ => padCorrelation_le_one ..) fun B good => ?_)
    ((add_le_add le_rfl exceptions).trans_eq (by ring))
  by_contra! high
  refine good (or_iff_not_imp_left.2 fun none => or_iff_not_imp_left.2 fun far => ⟨far, fun z => ?_⟩)
  have : (1 - 2 * p) ^ hammingNorm (z ᵥ* B + y B) < δ := not_le.1 fun sparse => none ⟨_, ⟨z, rfl⟩, sparse⟩
  rw [bias]
  linarith

end AlekhnovichSize.HiddenWord
