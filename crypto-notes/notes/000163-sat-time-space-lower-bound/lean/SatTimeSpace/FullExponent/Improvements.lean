import Mathlib
/-!
# The improvements, and faster batches

`Improvements` lists all that the proof of the main theorem uses of the four properties. The list
holds for machines and for the system of rules, so what follows from it serves twice.
-/
namespace SatTimeSpace

/-- The steps of Sections 7, 8 and 10.1, as rules on exponents. Here `joined η κ` stands for
complementation of statements whose cases have the exponent η, once so many of them have been joined
that the input has the exponent κ. -/
structure Improvements (c : ℚ) (speedup complement batch : ℚ → Prop) (joined : ℚ → ℚ → Prop) :
    Prop where
  speedup_one : speedup 1
  complement_one : complement 1
  /-- Lemma 7.3. -/
  batch_of_speedup {ν γ : ℚ} : 0 ≤ ν → 1 ≤ γ → speedup ν → complement γ → batch (ν / γ)
  /-- Lemma 7.4. -/
  speedup_of_batch {β : ℚ} : 0 ≤ β → batch β → speedup (c * β / (1 + β))
  /-- Proposition 8.5. -/
  complement_of_batch {β γ η : ℚ} : 0 ≤ β → 1 ≤ γ → 1 ≤ η → η ≤ 3 →
    β * (η - 1) ≤ (c - 1) * η → (c - 1) * η + (c - 1) * β * (η - 1) ≤ γ →
    batch β → complement γ → complement η
  /-- Lemma 10.1. -/
  less_time {β γ η z κ : ℚ} : 0 ≤ β → 1 ≤ γ → 1 ≤ η → η ≤ 3 → 1 ≤ z → 1 ≤ κ →
    β * (η - 1) ≤ (c - 1) * η - z → (c - 1) * η + (c - 1) * β * (η - 1) ≤ (1 + γ) * z →
    batch β → complement γ → joined (c * z) κ → joined η κ
  /-- The last step in the proof of Proposition 10.3. -/
  joined_of_complement {γ : ℚ} : 1 ≤ γ → γ ≤ c → complement γ → joined c (c / γ)
  /-- The first step in that proof. -/
  batch_of_joined {ν η κ : ℚ} : 0 ≤ ν → 0 < η → 1 ≤ κ → speedup ν → joined η κ → batch (ν * κ / η)

namespace Improvements
variable {c ν β γ η₀ κ : ℚ} {speedup complement batch : ℚ → Prop} {joined : ℚ → ℚ → Prop}

/-- **Lemma 10.2.** Under conditions (10.1) and (10.2), each round of hiding shrinks the exponent of
the cases by a fixed factor, until it is c. -/
theorem repeated_hiding (R : Improvements c speedup complement batch joined) (hc : 1 < c)
    (hβ : 0 ≤ β) (hγ : 1 ≤ γ) (hκ : 1 ≤ κ) (low : c ≤ η₀) (high : η₀ ≤ 3)
    (fast : (c - 1) * η₀ + (c - 1) * β * (η₀ - 1) < (1 + γ) * η₀ / c)
    (enough : β * (η₀ - 1) ≤ (c - 1) * η₀ - η₀ / c)
    (hB : batch β) (hC : complement γ) (start : joined c κ) : joined η₀ κ := by
  have c_pos : 0 < c := by linarith
  have d_pos : 0 < c - 1 := by linarith
  have γ_pos : 0 < 1 + γ := by linarith
  have η₀_pos : 0 < η₀ := by linarith
  -- For η ≤ η₀, the exponent β (η - 1) of the length of a batch is at most μ η.
  obtain ⟨μ, μ_nonneg, hμ⟩ : ∃ μ, 0 ≤ μ ∧ β * (η₀ - 1) = μ * η₀ :=
    ⟨_, div_nonneg (mul_nonneg hβ (by linarith)) η₀_pos.le, (div_mul_cancel₀ _ η₀_pos.ne').symm⟩
  have length : ∀ η ≤ η₀, β * (η - 1) ≤ μ * η := fun η hη => le_of_mul_le_mul_right
    (by linarith [congrArg (· * η) hμ, mul_le_mul_of_nonneg_left hη hβ]) η₀_pos
  have fits : 1 ≤ (c - 1 - μ) * c := le_of_mul_le_mul_right
    (by linarith [(div_le_iff₀ c_pos).1 (by linarith : η₀ / c ≤ (c - 1 - μ) * η₀)]) η₀_pos
  -- So one round takes η to max(c, r η).
  obtain ⟨r, r_nonneg, hr⟩ : ∃ r, 0 ≤ r ∧ c * (c - 1) * (1 + μ) = r * (1 + γ) :=
    ⟨c * (c - 1) * (1 + μ) / (1 + γ), by positivity, (div_mul_cancel₀ _ γ_pos.ne').symm⟩
  have r_lt : r < 1 := by
    rw [mul_assoc (c - 1) β, hμ, lt_div_iff₀ c_pos] at fast
    exact lt_of_mul_lt_mul_right (by linarith [congrArg (· * η₀) hr]) (mul_pos γ_pos η₀_pos).le
  have rounds : ∀ (n : ℕ) η, c ≤ η → η ≤ η₀ → r ^ n * η ≤ c → joined η κ := by
    intro n
    induction n with
    | zero => exact fun η low _ done => le_antisymm low (by simpa using done) ▸ start
    | succ n ih =>
      intro η above below soon
      have shrinks : max c (r * η) ≤ η := max_le above (mul_le_of_le_one_left (by linarith) r_lt.le)
      have next := ih (max c (r * η)) (le_max_left _ _) (shrinks.trans below) (by
        rcases le_total c (r * η) with h | h
        · rwa [max_eq_right h, ← mul_assoc, ← pow_succ]
        · rw [max_eq_left h]; exact mul_le_of_le_one_left c_pos.le (pow_le_one₀ r_nonneg r_lt.le))
      rw [← mul_div_cancel₀ (max c (r * η)) c_pos.ne'] at next
      have z_le : max c (r * η) / c ≤ (c - 1 - μ) * η := (div_le_iff₀ c_pos).2
        (by linarith [mul_le_mul_of_nonneg_right fits (by linarith : 0 ≤ η)])
      have z_ge : (c - 1) * (1 + μ) * η ≤ (1 + γ) * (max c (r * η) / c) := by
        rw [← mul_div_assoc, le_div_iff₀ c_pos]
        linarith [congrArg (· * η) hr, mul_le_mul_of_nonneg_left (le_max_right c (r * η)) γ_pos.le]
      exact R.less_time hβ hγ (by linarith) (by linarith) ((one_le_div c_pos).2 (le_max_left _ _)) hκ
        (by linarith [length η below])
        (by linarith [mul_le_mul_of_nonneg_left (length η below) d_pos.le]) hB hC next
  obtain ⟨n, small⟩ := exists_pow_lt_of_lt_one (div_pos c_pos η₀_pos) r_lt
  exact rounds n η₀ low le_rfl ((lt_div_iff₀ η₀_pos).1 small).le

/-- **Proposition 10.3.** The exponent ν / γ of Lemma 7.3 improves by the factor c / η₀. -/
theorem faster_batches (R : Improvements c speedup complement batch joined) (hc : 1 < c)
    (hν : 0 ≤ ν) (hβ : 0 ≤ β) (hγ : 1 ≤ γ) (γ_le : γ ≤ c) (low : c ≤ η₀) (high : η₀ ≤ 3)
    (fast : (c - 1) * η₀ + (c - 1) * β * (η₀ - 1) < (1 + γ) * η₀ / c)
    (enough : β * (η₀ - 1) ≤ (c - 1) * η₀ - η₀ / c)
    (hS : speedup ν) (hB : batch β) (hC : complement γ) : batch (ν * (c / γ) / η₀) :=
  have hκ : 1 ≤ c / γ := (one_le_div (by linarith)).2 γ_le
  R.batch_of_joined hν (by linarith) hκ hS
    (R.repeated_hiding hc hβ hγ hκ low high fast enough hB hC (R.joined_of_complement hγ γ_le hC))

end Improvements
end SatTimeSpace
