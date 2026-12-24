import SecretSBoxes.Mac.CircularSecurity
import SecretSBoxes.Mac.Predictor
import SecretSBoxes.Scheme

/-!
# Public keys from CBC-MAC (Theorems 1.1 and 8.2)

* `Mac/Equations`: run backwards, a sample is a random example of the secret function `S x₁ + Q u`.
* `Mac/HiddenSBox`: by the minimax theorem, one distribution hides the S-box from all circuits.
* `Mac/CutTheChain`: because the state is one word, each bit of that function is a short sum of products.
* `Mac/Predictor`: some bit is hard to predict, since a predictor would reveal the S-box.
* `Mac/Labels` and `Mac/CircularSecurity`: the lone lookup `S x₁` gives labels.
* `Scheme`: these two requirements give public keys.
-/

namespace SecretSBoxes
open Filter Mac

/-- With about `√r` segments the sum of products has length about `N ^ √r`, and `N ^ r ^ (1/2 + ε)` is a high enough power of
that. This gap is what makes the theorem possible. -/
theorem Mac.choose_cuts {ε C : ℝ} (pos : 0 < ε) (C_pos : 0 < C) : ∀ᶠ r : ℕ in atTop,
    ∃ k : ℕ, 2 ≤ k ∧ r ≤ (k + 1) * k ∧ C * (k + 1 : ℕ) * ((k + 1 : ℕ) : ℝ) ^ ε ≤ (r : ℝ) ^ (1 / 2 + ε) := by
  have gap : ∀ᶠ r : ℕ in atTop, C * (√r + 3) * (√r + 3) ^ ε ≤ (r : ℝ) ^ (1 / 2 + ε) := by growth
  filter_upwards [gap] with r gap
  have few : ((r.sqrt + 2 + 1 : ℕ) : ℝ) ≤ √r + 3 := by push_cast; linarith [Real.nat_sqrt_le_real_sqrt (a := r)]
  exact ⟨r.sqrt + 2, by omega, (Nat.lt_succ_sqrt r).le.trans (Nat.mul_le_mul (by omega) (by omega)),
    le_trans (by gcongr) gap⟩

/-- **Theorem 8.2.** -/
theorem mac_worst_case_suffices : MacWorstCaseSuffices := by
  intro ε pos
  obtain ⟨c, labels⟩ := labels_are_hard
  obtain ⟨C, C_pos, scheme⟩ := requirements_give_public_keys pos c
  filter_upwards [choose_cuts pos C_pos, eventually_ge_atTop 2] with r ⟨k, two_cuts, covers, short⟩ two_words ρ enough
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' two_words
  have from_requirements : GivesPublicKeys (Requirements (k + 1) (k + 1) c) ρ :=
    scheme _ _ ρ k.succ_pos k.succ_pos (short.trans enough)
  have from_hidden_sbox : GivesPublicKeys (SBoxIsHidden n) ρ :=
    ((sum_is_unpredictable ρ two_cuts (by omega)).and (labels n ρ)).givesPublicKeys from_requirements
  exact (sbox_is_hidden n ρ).givesPublicKeys from_hidden_sbox

/-- **Theorem 1.1.** A circuit that usually fails under a uniform S-box does so under some fixed one. -/
theorem mac_gives_public_keys : MacGivesPublicKeys := by
  intro ε pos
  filter_upwards [mac_worst_case_suffices ε pos] with r worst_case ρ enough
  refine (worst_case ρ enough).of_imp (.of_forall fun w Z hard A small => ?_)
  exact (Law.exists_le_ex _ (success A)).imp fun S below => below.trans_lt (hard A small)

end SecretSBoxes
