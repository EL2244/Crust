import MerklePuzzles.Cost.Growth
import MerklePuzzles.Definitions.Construction.Implements
import Shared.Probability.Basic

/-!
# A negligible sampling error does no harm

The protocol and the one-way function are analysed with exactly uniform field elements, which fair coins can only
approximate (the "sampling error" of Definition 9.3). The approximation changes every probability by a negligible
amount, and half of the exponent of the attacker's success pays for that.
-/

namespace MerklePuzzles
open Filter

/-- Two draws in a row from nearby distributions give nearby expectations. -/
theorem ex_ex_le_of_close {α β : Type} {ε δ : ℝ} {μ μ' : Law α} {ν ν' : α → Law β} (first : Close ε μ μ')
    (second : ∀ p, Close δ (ν p) (ν' p)) {φ : α → β → ℝ} (nonneg : ∀ p q, 0 ≤ φ p q) (le : ∀ p q, φ p q ≤ 1) :
    (μ'.ex fun p => (ν' p).ex (φ p)) ≤ (μ.ex fun p => (ν p).ex (φ p)) + (ε + δ) :=
  sub_le_iff_le_add'.1 (abs_sub_le_iff.1 ((first.bind_bind fun p => (second p).map (Prod.mk p)).abs_ex_sub_le
    (φ := fun z => φ z.1 z.2) (fun _ => nonneg ..) fun _ => le ..)).2

namespace Protocol
variable {First Secret Second : Type} (ideal real : Protocol First Secret Second) {ε δ : ℝ}
  (alice : Close ε ideal.alice real.alice) (bob : ∀ m, Close δ (ideal.bob m) (real.bob m))
include alice bob

theorem error_le_of_close (same : real.aliceBit = ideal.aliceBit) : real.error ≤ ideal.error + (ε + δ) := by
  unfold Protocol.error Law.pr
  rw [same]
  exact ex_ex_le_of_close alice (fun p => bob p.1) (fun _ _ => by split <;> norm_num) fun _ _ => by split <;> norm_num

theorem advantage_le_of_close (eve : First × Second → Law Bool) :
    real.advantage eve ≤ ideal.advantage eve + (ε + δ) := by
  rw [Protocol.advantage, Protocol.advantage, sub_add_eq_add_sub, sub_le_sub_iff_right]
  exact ex_ex_le_of_close alice (fun p => bob p.1) (φ := fun p q => (eve (p.1, q.1)).pr (· = q.2))
    (fun _ _ => Law.pr_nonneg ..) fun _ _ => Law.pr_le_one ..

end Protocol

/-- In terms of the parties' cost `M = n ^ μ`, some success `M ^ (-x')` is above `n ^ (-x)`, with room for a negligible
error. -/
theorem Negligible.exists_room [Scale] {μ x : ℝ} {ε : ℕ → ℝ} (small : Negligible ε) (μ_pos : 0 < μ) (pos : 0 < x) :
    ∃ x' > 0, ∀ᶠ N in atTop, (scale N : ℝ) ^ (-x) + ε N ≤ (scale N : ℝ) ^ (μ * -x') := by
  refine ⟨x / 2 / μ, by positivity, ?_⟩
  rw [show μ * -(x / 2 / μ) = -(x / 2) by field_simp]
  filter_upwards [small x, eventually_mul_rpow_le 2 (show -x < -(x / 2) by linarith)] with N small twice
  linarith

/-- An eavesdropper who breaks a protocol breaks all its implementations. -/
theorem BrokenAt.of_implements [Scale] {First Secret Second : ℕ → Type} [∀ N, Written (First N)]
    [∀ N, Written (Second N)] {real ideal : ∀ N, Protocol (First N) (Secret N) (Second N)} {S : ℕ → ℝ}
    (h : BrokenAt scale ideal S) (implements : Implements scale real ideal) : BrokenAt scale real S := by
  obtain ⟨eve, explicit, wins⟩ := h
  refine ⟨eve, explicit, fun C => ?_⟩
  filter_upwards [wins (C + 1), implements.alice (C + 1), implements.bob (C + 1),
    eventually_mul_rpow_le 3 (show -(C + 1) < -C by linarith)] with N wins alice bob absorbs
  linarith [(real N).advantage_le_of_close (ideal N) alice.symm (fun message => (bob message).symm) (eve N)]

end MerklePuzzles
