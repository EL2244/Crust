import ShallowCiphers.Prediction.OneBit

/-! # A cipher that is hard to predict is hard to learn

Hardness of learning is measured against the length v of the key. A block length of n = v^η makes the round keys fit
into v bits if η < 1/α, and it makes 2^(v^σ) too small to predict the cipher if σ < sη. -/

noncomputable section
namespace ShallowCiphers
open Complexity Cryptography Filter

/-- What holds at all large block lengths holds at one between y and 2y. -/
theorem CipherFamily.exists_length (E : CipherFamily) {P : ℕ → Prop} (h : ∀ᶠ n in atTop, P n) :
    ∀ᶠ y in atTop, ∃ n ∈ E.lengths, y ≤ n ∧ n ≤ 2 * y ∧ P n := by
  filter_upwards [E.enough_lengths, eventually_forall_ge_atTop.2 h] with y ⟨n, allowed, lower, upper⟩ holds
  exact ⟨n, allowed, lower, upper, holds n lower⟩

theorem learning_is_hard {E : CipherFamily} {α s σ : ℝ} (shallow : E.Shallow) (one_le_α : 1 ≤ α)
    (keys : E.KeyExponent α) (hard : E.HardToPredict s) (σ_pos : 0 < σ) (σ_lt : σ * α < s) : LearningIsHard σ := by
  have α_pos : 0 < α := by linarith
  have s_pos : 0 < s := (mul_pos σ_pos α_pos).trans σ_lt
  obtain ⟨η, above, below⟩ := exists_between (show σ / s < 1 / α by rwa [div_lt_div_iff₀ s_pos α_pos, one_mul])
  have η_pos : 0 < η := (div_pos σ_pos s_pos).trans above
  rw [div_lt_iff₀ s_pos] at above
  rw [lt_one_div η_pos α_pos] at below
  obtain ⟨ε, ε_pos, ε_lt⟩ := exists_between (sub_pos.2 below)
  have gap : η * (α + ε) < 1 := (lt_div_iff₀' η_pos).1 (by linarith)
  have η_lt : η < 1 := by nlinarith
  have grows : Tendsto (fun v : ℕ => ⌊(v : ℝ) ^ η⌋₊) atTop atTop := by growth
  have fits : ∀ᶠ v : ℕ in atTop, ((2 * ⌊(v : ℝ) ^ η⌋₊ : ℕ) : ℝ) ^ (α + ε) ≤ v ∧ 400 * ⌊(v : ℝ) ^ η⌋₊ ≤ v ∧
      v * expSize σ v ≤ expSize s ⌊(v : ℝ) ^ η⌋₊ := by growth
  obtain ⟨c, shallow⟩ := shallow
  refine ⟨c + 7, ?_⟩
  filter_upwards [fits, grows.eventually <| E.exists_length <| (eventually_gt_atTop 0).and <| shallow.and <|
    hard.and (keys ε ε_pos)]
    with v ⟨keys_fit, blocks_fit, learner_fits⟩ ⟨n, allowed, lower, upper, pos, shallow, hard, short⟩
  replace keys_fit : E.keyLength n ≤ v := Nat.cast_le.1 <| (short allowed).trans (le_trans (by gcongr) keys_fit)
  replace learner_fits : n * expSize σ v ≤ expSize s n :=
    ((Nat.mul_le_mul_right _ (by omega)).trans learner_fits).trans (expSize_mono_length s_pos.le lower)
  obtain ⟨name, distinct⟩ := exists_code (Fin n) (k := n.log2 + 1) (by simpa using Nat.lt_log2_self.le)
  have v_le : v ≤ v ^ (c + 7) := Nat.le_self_pow (by omega) v
  have log_le : n.log2 ≤ v.log2 := log2_mono (by omega)
  have log_pos : 1 ≤ v.log2 := (Nat.le_log2 (by omega)).2 (by omega)
  have names : 2 ^ (n.log2 + 1) * 100 ≤ v ^ (c + 7) := by have := Nat.log2_self_le pos.ne'; omega
  refine ⟨_, by have := n.log2_le_self; omega, namedBit (E.encrypt n) name v, ?_, fun learned => ?_⟩
  · exact (hasDepth_namedBit distinct Nat.lt_log2_self.le v (shallow allowed)).mono
      (by linarith [Nat.mul_le_mul_left c log_le])
  · refine hard allowed ((predicted_of_learned distinct keys_fit ?_ learned).mono learner_fits)
    rw [mul_one_div, div_le_div_iff₀ (pow_pos (Nat.cast_pos.2 (by omega)) _) (by norm_num), one_mul]
    exact_mod_cast names

end ShallowCiphers
