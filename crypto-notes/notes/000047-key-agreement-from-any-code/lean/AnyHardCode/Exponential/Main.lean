import AnyHardCode.Exponential.FalseSymmetry.Main
import AnyHardCode.Exponential.LargeLengths
import AnyHardCode.Exponential.Protocol
import AnyHardCode.Statements

/-! # One exponentially hard code

The proof of Theorem 12.1 has four steps.

1. `eventually_falseSymmetry`: an exponentially hard code has a false symmetry. Many small sets of columns seem to be
   interchangeable, and are not.
2. `Layout.active_and_hides`: a random layout finds such sets with probability 1 / polylog.
3. `Setting.deriveCycle`: a derivation, which sends `Õ(n^6.5)` bits, refutes the claim that they are interchangeable.
4. `exists_protocol_at_linear_cost`: a refutation can be run as a protocol that executes each round only `O(l)` times.

`exists_protocol` puts the last three together. -/

namespace AnyHardCode
open Complexity Exponential Filter Real

/-- The gap `γ = η / 4R` is small enough to rule out the advantage `η`, and it costs only a factor `48 R³`. -/
theorem Exponential.exists_gap {S R loss σ : ℕ} {η : ℝ} (size : 1 ≤ S) (le : loss ≤ R) (pos : 1 ≤ R) (hσ : 1 ≤ σ)
    (noticeable : 1 / 2 ^ σ ≤ η) (bounded : η ≤ 1) :
    ∃ γ : ℝ, 0 < γ ∧ γ < 1 ∧ ((S + loss : ℕ) + 1) / γ ^ 2 ≤ S / η ^ 2 * (48 * R ^ 3) ∧ 2 / 2 ^ (3 * σ) + loss * γ < η := by
  have η_pos : 0 < η := lt_of_lt_of_le (by positivity) noticeable
  obtain ⟨size, le, pos⟩ : (1 : ℝ) ≤ S ∧ (loss : ℝ) ≤ R ∧ (1 : ℝ) ≤ R := by exact_mod_cast And.intro size (And.intro le pos)
  refine ⟨η / (4 * R), by positivity, (div_lt_one (by positivity)).2 (by linarith), ?_, ?_⟩
  · push_cast
    calc _ ≤ 3 * S * R / (η / (4 * R)) ^ 2 := by gcongr; nlinarith only [size, le, pos]
      _ = _ := by field
  · calc _ ≤ 2 / 2 ^ (σ + 2) + R * (η / (4 * R)) := by gcongr; exacts [one_le_two, by omega]
      _ = 1 / 2 ^ σ / 2 + η / 4 := by field
      _ < η := by linarith

/-- **Theorem 12.1.** -/
theorem exponentially_hard_code : Statements.ExponentiallyHardCode := by
  intro F _ _ _ _ _ c c' _ less
  classical
  -- A hard code has a false symmetry, and the protocol is secure on every code that has one.
  obtain ⟨ℓ, α, pos, symmetric⟩ := eventually_falseSymmetry F (c := c) (c' := c' + (c - c') / 2) (by linarith)
  obtain ⟨P, k, loss, uniform, polynomial, protocol⟩ := exists_protocol F ℓ
  obtain ⟨C, loss_le⟩ := Input.polynomial_in_length polynomial
  have q_pos : 0 < Fintype.card F := Fintype.card_pos
  have negligible : ∀ᶠ n : ℕ in atTop, 48 * ((2 * n + 2 : ℝ) ^ C) ^ 3 ≤ 2 ^ ((c - c') / 2 * n) := by growth
  refine ⟨k + 1, P, uniform, ?_⟩
  filter_upwards [symmetric, negligible, eventually_messages_le q_pos k, eventually_bits_le q_pos k,
    eventually_parameters q_pos F ℓ pos] with n symmetric negligible few short ⟨d, window, parameters⟩ x l hl σ hσ
  rw [Finset.mem_Icc] at hl hσ
  specialize protocol (⟨n, x⟩, l, σ)
  rw [show Input.l (⟨n, x⟩, l, σ) = l from min_eq_left hl.2, show Input.σ (⟨n, x⟩, l, σ) = σ from min_eq_left hσ.2]
    at protocol
  obtain ⟨messages, sends, error, secure⟩ := protocol
  refine ⟨(Nat.cast_le.2 messages).trans few, sends.mono (short l hl.1 σ hσ.1), error, ?_⟩
  -- Against a cheap attack, the code has a false symmetry with a gap so small that the attack cannot work.
  rintro hard S η ⟨size, -, E, circuit, advantage⟩ noticeable
  by_contra! cheap
  obtain ⟨γ, γ_pos, γ_lt, cost, small⟩ := exists_gap size (loss_le n x l hl.2 σ hσ.2) (Nat.pow_pos (by omega)) hσ.1
    noticeable (advantage.trans (E.advantage_le _))
  obtain ⟨symmetry⟩ := symmetric x hard d _ γ window γ_pos γ_lt.le <| cost.trans <| by
    rw [add_mul, rpow_add two_pos]
    gcongr ?_ * ?_
    exact_mod_cast negligible
  exact (advantage.trans (secure E d S γ parameters γ_pos.le γ_lt symmetry circuit)).not_gt small

end AnyHardCode
