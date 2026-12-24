import AlekhnovichSize.Keys.HiddenWord.OneWord
import Shared.Complexity.Circuit.Majority
import Shared.Probability.Concentration.Binomial

/-!
# Both sparse vectors are hard to find (Lemma B.4, Steps 1 and 5)

An eavesdropper that finds the sender's error `f` knows the pad `⟨y, f⟩`. One that finds a sparse word `ξ = z B + y` can decrypt
by the usual rule. In both cases we have to see that its wrong answers do no harm.
-/

noncomputable section
namespace AlekhnovichSize
open Complexity Cryptography Cryptography.Noise Finset Matrix Real

variable {k T : ℕ} {p δ ε : ℝ} {key : Randomized (Words k k) (Str (2 * k))}

/-- Any function of the weight has a small circuit: count in binary, and look the answer up. -/
theorem hasCirc_of_weight {n : ℕ} (pos : 0 < n) (g : ℕ → F2) : HasCirc (fun x : Str n => g (hammingNorm x)) (9 * n ^ 5) := by
  obtain ⟨b, lower, upper⟩ : ∃ b, n < 2 ^ (b + 1) ∧ 2 ^ b ≤ n :=
    ⟨_, Nat.lt_pow_succ_log_self one_lt_two n, Nat.pow_log_le_self 2 pos.ne'⟩
  have hb : b < n := Nat.lt_two_pow_self.trans_le upper
  have counter := hasCirc_bin_card (univ : Finset (Fin n)) (f := fun i (x : Str n) => x i) (s := 0)
    (fun i _ => (IsProj.apply i).hasCirc) (b + 1)
  refine (((HasCirc.table fun w : Str (b + 1) => g (num w)).comp counter).congr fun x => ?_).mono ?_
  · have : hammingNorm x ≤ n := hammingNorm_le_card_fintype.trans (by simp)
    rw [show #{i | x i = 1} = hammingNorm x from Cube.card_ones x, num_bin (by omega)]
  calc _ ≤ 2 * n * (3 * n) + n * (0 + n * (3 * n)) :=
        add_le_add (Nat.mul_le_mul (by rw [card_str]; omega) (by simp; omega))
          (by rw [card_univ, Fintype.card_fin]; gcongr <;> omega)
    _ = 6 * n ^ 2 + 3 * n ^ 3 := by ring
    _ ≤ _ := by linarith [Nat.pow_le_pow_right pos (show 2 ≤ 5 by omega), Nat.pow_le_pow_right pos (show 3 ≤ 5 by omega)]

/-- The chance that a random code of rate one half has a light word, in a handier form. -/
theorem light_fraction_le (k : ℕ) : 2 ^ (0.469 * (2 * k : ℕ) : ℝ) / 2 ^ k ≤ exp (-k / 400) := by
  rw [← rpow_natCast 2 k, ← rpow_sub two_pos, rpow_def_of_pos two_pos, exp_le_exp]
  push_cast
  nlinarith [half_lt_log_two, k.cast_nonneg (α := ℝ)]

/-- **The sender's error is hard to find.** The eavesdropper accepts a candidate that is light and has the right syndrome, and
otherwise tosses a coin. It is misled only if the error is heavy or the code has a light word. -/
theorem PadHidden.error_hard (hidden : PadHidden (bernoulliBits _ p) key (180 * ((2 * k) ^ 5 + T)) ε) (pos : 0 < k) (p0 : 0 ≤ p)
    (p1 : p ≤ 1 / 40) : Unpredictable (syndromeDecoding k (bernoulliBits (Fin (2 * k)) p)) T (ε + 2 * exp (-k / 400)) := by
  classical
  intro find small
  let χ := bernoulliBits (Fin (2 * k)) p
  let light (x : Str (2 * k)) : F2 := if 10 * hammingNorm x ≤ k then 1 else 0
  have tests : HasCirc light _ := hasCirc_of_weight (by omega) fun w => if 10 * w ≤ k then 1 else 0
  let guess (coin : F2) (x : Words k k × Str (2 * k) × Str k) : F2 :=
    if light (find (x.1, x.2.2)) = 1 then if x.1 *ᵥ find (x.1, x.2.2) = x.2.2 then x.2.1 ⬝ᵥ find (x.1, x.2.2) else coin else coin
  have gates (coin) : HasCirc (guess coin) (18 * ((2 * k) ^ 5 + (9 * (2 * k) ^ 5 + T))) := by unfold guess; circuit [small, tests]
  let Bad (B : Words k k) := ∃ x, x ≠ 0 ∧ 10 * hammingNorm x ≤ 2 * k ∧ B *ᵥ x = 0
  have bad : (unif _).pr Bad ≤ exp (-k / 400) := (pr_light_codeword_le k (2 * k)).trans (light_fraction_le k)
  have heavy : χ.pr (k < 10 * hammingNorm ·) ≤ exp (-k / 400) := by
    rw [pr_bernoulli_hammingNorm p0 (by linarith) (k < 10 * ·), Fintype.card_fin]
    refine le_trans (Law.pr_mono _ fun w hw => ?_) ((hoeffding_binomial_upper (ε := 1 / 40) p0 (by linarith) _
      (by norm_num)).trans_eq (congrArg exp (by push_cast; ring)))
    have : (k : ℝ) < 10 * w := by exact_mod_cast hw
    push_cast
    nlinarith [k.cast_nonneg (α := ℝ)]
  have gain (y B f) :
      (if find (B, B *ᵥ f) = f then 1 else 0) - (if Bad B then 1 else 0) - (if k < 10 * hammingNorm f then 1 else 0) ≤
      (bitSign (y ⬝ᵥ f + guess 0 (B, y, B *ᵥ f)) + bitSign (y ⬝ᵥ f + guess 1 (B, y, B *ᵥ f))) / 2 := by
    simp only [guess, light]
    generalize find (B, B *ᵥ f) = g
    by_cases accept : 10 * hammingNorm g ≤ k ∧ B *ᵥ g = B *ᵥ f
    · simp only [accept, ite_true]
      by_cases right : g = f
      · simp only [right, F2.module_add_self, bitSign_zero]
        split_ifs <;> norm_num
      have misled : Bad B ∨ k < 10 * hammingNorm f := or_iff_not_imp_right.2 fun h =>
        ⟨g - f, sub_ne_zero.2 right, by have := hammingNorm_sub_le g f; omega, by rw [mulVec_sub, accept.2, sub_self]⟩
      have := neg_le_of_abs_le (abs_bitSign (y ⬝ᵥ f + y ⬝ᵥ g)).le
      rw [ite_eq_right right]
      rcases misled with h | h <;> rw [ite_eq_left h] <;> split_ifs <;> linarith
    · have tossed (coin : F2) : (if (if 10 * hammingNorm g ≤ k then 1 else 0 : F2) = 1 then
          if B *ᵥ g = B *ᵥ f then y ⬝ᵥ g else coin else coin) = coin := by split_ifs <;> simp_all
      have : g = f → k < 10 * hammingNorm f := fun right => by simpa [right] using accept
      simp only [tossed, bitSign_add, bitSign_zero, bitSign_one]
      split_ifs <;> first | linarith | tauto
  have total := key.ex_mono fun y => (unif _).ex_mono fun B => χ.ex_mono (gain (y B) B)
  simp only [Law.ex_sub, Law.ex_div_const, Law.ex_add, Law.ex_const, Law.pr_eq, χ] at total bad heavy
  have h₀ := hidden (guess 0) ((gates 0).mono (by omega))
  have h₁ := hidden (guess 1) ((gates 1).mono (by omega))
  simp only [padCorrelation] at h₀ h₁
  simp only [syndromeDecoding, Law.pr_eq, Law.ex_bind, Law.ex_map]
  linarith

/-- `ξ` is a sparse word hidden in `y`: it has the form `z B + y`, and errors at the rate `p` leave `⟨ξ, f⟩` with bias at least
`δ`. -/
def IsHiddenWord (p δ : ℝ) (B : Words k k) (y ξ : Str (2 * k)) : Prop := (∃ z, z ᵥ* B + y = ξ) ∧ δ ≤ (1 - 2 * p) ^ hammingNorm ξ

/-- **A hidden word is hard to find.** The eavesdropper solves for `z` and decrypts by the usual rule, whose correlation is never
negative. -/
theorem PadHidden.word_hard (hidden : PadHidden (bernoulliBits _ p) key (180 * ((2 * k) ^ 5 + T)) ε) (p0 : 0 ≤ p) (p1 : p ≤ 1 / 40)
    {find : Words k k × Str (2 * k) → Str (2 * k)} (small : HasCirc find T) :
    δ * (key.ex fun y => (unif _).pr fun B => IsHiddenWord p δ B (y B) (find (B, y B))) ≤ ε := by
  classical
  refine le_trans ?_ (hidden (fun x => ((find (x.1, x.2.1) + x.2.1) ᵥ* generalizedInverse x.1) ⬝ᵥ x.2.2) (by circuit [small]))
  simp only [Law.pr_eq, ← Law.ex_const_mul, padCorrelation_linear, bias_bernoulli p0 (show p ≤ 1 by linarith)]
  refine Law.ex_mono _ fun y => Law.ex_mono _ fun B => ?_
  split_ifs with found
  · obtain ⟨⟨z, hz⟩, sparse⟩ := found
    rwa [← hz, add_add_cancel_right, vecMul_vecMul, vecMul_vecMul, ← Matrix.mul_assoc, mul_generalizedInverse_mul, hz, mul_one]
  · exact (mul_zero δ).trans_le (pow_nonneg (by linarith) _)

end AlekhnovichSize
