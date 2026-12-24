import Vrf.Symmetric.ManyIdeal.Proof.Ascon
import Vrf.Symmetric.Sharp.Main
/-! # The error terms have values -/
noncomputable section
namespace Vrf.Symmetric.AsconVrf
open Classical Common Vrf.Core Qrom
set_option exponentiation.threshold 600
/-- With no quantum query the cost of the keyed calls is linear, and the classical bound is at most 1.03 Q/2^128. -/
def Costs : Prop := (∀ h n m ε η, Ideal.splitAny 0 0 h n m ε η = max (2 * ε) η * h + 3 * (n + m) * ε) ∧
  ∀ h u n m g g' Q : ℕ, n + m ≤ 2 ^ 64 → h + 2 * (n + m) + g + g' + 1 ≤ Q → u + m + 1 ≤ Q → Q ≤ 2 ^ 128 →
    idealErrAny h (u + m + 1) n m g g' ≤ 1.03 * Q / 2 ^ 128
/-- **The quantum figure for listing,** where W bounds the work on P and that on hashes. Each request ends a layer. -/
def QuantumListing128 : Prop := EachWorld fun X In e E => ∀ m (B : ((keyedOn X In e).crowd m).values.guessing.Player (List _))
  q d h q' d' u n (g g' : ℕ) (W : ℝ), BudgetAny B q d h q' d' u n → (∀ pk, Law.Calls guesses (B pk) g) → (∀ pk, Leaves (·.length ≤ g') (B pk)) →
  n + m ≤ 2 ^ 64 → work q (max d (n + 1)) h ≤ W → work q' d' (u + m + 1 : ℕ) ≤ W → W ≤ 2 ^ 128 → fat X In e E ≤ 1 / 2 ^ 234 →
  (keyedOn X In e).listingAny m (idealWorld X In E) B ≤ √(8.19 * W / 2 ^ 128) + (W / 2 ^ 138) ^ 4 + 1 / 2 ^ 61 + g / 2 ^ 320 + g' / 2 ^ 128

theorem costs : Costs := ⟨fun h n m ε η => by simp [Ideal.splitAny], fun _ _ _ _ _ _ _ => Sharp.errAny_le⟩
theorem split_le {q d h n m : ℕ} {ε W : ℝ} (e0 : 0 ≤ ε) (w : work q (max (d : ℝ) (n + 1)) h ≤ W) (hW : ε * W ≤ 2) :
    Ideal.splitAny q d h n m ε 0 ≤ √(8 * ε * W) + 3 * (n + m) * ε := by
  have q0 := (Nat.cast_nonneg q : (0 : ℝ) ≤ q); have h0 := (Nat.cast_nonneg h : (0 : ℝ) ≤ h); have d0 := (Nat.cast_nonneg d : (0 : ℝ) ≤ d)
  have d1 : (d : ℝ) ≤ max (d : ℝ) (n + 1) := le_max_left ..
  have d2 : (n + 1 : ℝ) ≤ max (d : ℝ) (n + 1) := le_max_right ..
  unfold work at w
  generalize max (d : ℝ) (n + 1) = D at w d1 d2
  have sa := Real.sq_sqrt (mul_nonneg q0 (d0.trans d1)); have a0 := Real.sqrt_nonneg (q * D)
  have sc := Real.sq_sqrt h0; have c0 := Real.sqrt_nonneg (h : ℝ)
  have se := Real.sq_sqrt (show 0 ≤ 2 * ε by linarith); have s0 := Real.sqrt_nonneg (2 * ε)
  generalize √(q * D : ℝ) = a at *
  generalize √(h : ℝ) = c at *
  generalize √(2 * ε) = s at *
  have t₁ : √(2 * ε * q * d) ≤ s * a := Real.sqrt_le_iff.2 ⟨by positivity, by rw [mul_pow, se, sa, mul_assoc]; gcongr⟩
  have t₂ : √(8 * ε * q * (n + 1)) ≤ 2 * (s * a) := Real.sqrt_le_iff.2 ⟨by positivity, by
    rw [mul_pow, mul_pow, se, sa, show 2 ^ 2 * (2 * ε * (q * D)) = 8 * ε * q * D by ring]; gcongr⟩
  have hw : h ≤ W := by nlinarith [mul_nonneg a0 c0, sq_nonneg a]
  have sc2 : s * c ≤ 2 := by
    refine (pow_le_pow_iff_left₀ (mul_nonneg s0 c0) zero_le_two two_ne_zero).1 ?_
    rw [mul_pow, se, sc]; nlinarith [mul_le_mul_of_nonneg_left hw e0]
  have t₃ : 2 * ε * h ≤ 2 * (s * c) := by
    rw [← se, ← sc, ← mul_pow]; nlinarith [mul_nonneg s0 c0]
  have t₄ : 2 * s * (c + 2 * a) ≤ √(8 * ε * W) := Real.le_sqrt_of_sq_le (by
    rw [mul_pow, mul_pow, se, show 8 * ε * W = 2 ^ 2 * (2 * ε) * W by ring]; gcongr)
  rw [Ideal.splitAny, max_eq_left (by linarith : 0 ≤ 2 * ε)]
  linarith
theorem quantumListing128 (H : ListingAny) : QuantumListing128 := by
  intro Z Z' V V' X In e E he h₁ h₂ hE m B q d h q' d' u n g g' W b bg bl hn w w' hW hf
  have := H Z Z' V V' X In e E he h₁ h₂ hE m B q d h q' d' u n g g' b bg bl
  have s := split_le (m := m) (ε := loadAny) (by norm_num [loadAny]) w (by rw [loadAny]; linarith)
  have c := choose_le (n := n) (by omega)
  have c' := choose_few (m := m) (by omega)
  have hn' : (n : ℝ) + m ≤ 2 ^ 64 := by exact_mod_cast hn
  have n0 := (Nat.cast_nonneg n : (0 : ℝ) ≤ n); have m0 := (Nat.cast_nonneg m : (0 : ℝ) ≤ m)
  have f := mul_le_mul_of_nonneg_left hf m0
  have y0 : 0 ≤ work q' d' (u + m + 1 : ℕ) := sq_nonneg _
  simp only [rareAny, rare] at this
  generalize work q' d' (u + m + 1 : ℕ) = y at *
  have s1 : √(8 * loadAny * W) ≤ √(8.19 * W / 2 ^ 128) := Real.sqrt_le_sqrt (by rw [loadAny]; linarith)
  have a4 : y ^ 4 / 2 ^ 552 ≤ (W / 2 ^ 138) ^ 4 := by rw [div_pow, ← pow_mul]; gcongr
  have a2 : y ^ 2 ≤ (2 ^ 128) ^ 2 := by gcongr; linarith
  generalize Ideal.splitAny q d h n m loadAny 0 = x at *
  generalize √(8 * loadAny * W) = r at *
  rw [loadAny] at s
  linarith
end Vrf.Symmetric.AsconVrf
