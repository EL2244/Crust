import TriangleKeys.Cost.Growth
import TriangleKeys.Definitions.Security
import Shared.Probability.Basic

/-!
# The protocol as it is run

`Works` lets the algorithms of the parties differ from the protocol by a negligible statistical distance, whereas
`Withstands` speaks of the protocol itself. Nothing is lost between the two.
-/

namespace TriangleKeys
open Filter

namespace Protocol
variable {Message Secret Answer : Type} {P Q : Protocol Message Secret Answer} {δ δ' : ℝ}
  (alice : Close δ Q.alice P.alice) (bob : ∀ message, Close δ' (Q.bob message) (P.bob message))
include alice bob

private theorem error_le_of_close (same : Q.aliceBit = P.aliceBit) : Q.error ≤ P.error + (δ + δ') := by
  rw [error, same]
  exact (alice.bind_bind fun a => (bob a.1).map fun b => (P.aliceBit (a.2, b.1), b.2)).pr_le fun bits => bits.1 ≠ bits.2

private theorem advantage_sub_le_of_close (eve : Message × Answer → Law F2) :
    |Q.advantage eve - P.advantage eve| ≤ δ + δ' := by
  have sessions : Close (δ + δ') Q.session P.session := alice.bind_bind fun a => (bob a.1).map _
  rw [advantage, advantage, sub_sub_sub_cancel_right]
  exact sessions.abs_ex_sub_le (fun _ => Law.pr_nonneg ..) fun _ => Law.pr_le_one ..

end Protocol

variable {Message Secret Answer : ℕ → Type} [∀ n, Written (Message n)] [∀ n, Written (Secret n)] [∀ n, Written (Answer n)]
  {m : Model} {P : ∀ n, Protocol (Message n) (Secret n) (Answer n)} {ν : ℝ}

/-- The algorithms of the parties are themselves a protocol `Q`, which the model carries out exactly. It has a
negligible error, and withstands whatever `P` withstands. -/
theorem Works.exact_protocol (h : Works m P ν) : ∃ Q : ∀ n, Protocol (Message n) (Secret n) (Answer n),
    (HasExponent m ν fun n (_ : Unit) => (Q n).alice) ∧ (HasExponent m ν fun n => (Q n).bob) ∧
    (HasExponent m ν fun n view => .pure ((Q n).aliceBit view)) ∧ (Negligible fun n => (Q n).error) ∧
    ∀ m' sizes σ, Withstands m' sizes P σ → Withstands m' sizes Q σ := by
  obtain ⟨alice, δ, aliceCost, aliceSmall, aliceClose⟩ := h.alice
  obtain ⟨bob, δ', bobCost, bobSmall, bobClose⟩ := h.bob
  have small := aliceSmall.add bobSmall
  let Q (n : ℕ) : Protocol (Message n) (Secret n) (Answer n) := ⟨alice n (), bob n, (P n).aliceBit⟩
  refine ⟨Q, aliceCost, bobCost, h.aliceBit, (h.error.add small).of_le ?_, ?_⟩
  · filter_upwards [aliceClose, bobClose] with n alice bob
    exact (abs_of_nonneg ((Q n).alice.ex_nonneg _ fun _ => Law.pr_nonneg ..)).trans_le
      (Protocol.error_le_of_close (Q := Q n) (alice ()) bob rfl)
  rintro m' sizes σ ⟨ξ, pos, secure⟩
  refine ⟨min ξ 1 / 2, by positivity, fun eve cost => ?_⟩
  have below : min ξ 1 / 2 < ξ ∧ min ξ 1 / 2 < 1 := lt_min_iff.1 (half_lt_self (by positivity))
  generalize min ξ 1 / 2 = ξ' at below
  have room : ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ (-ξ) + 1 / (n : ℝ) ^ 1 ≤ (n : ℝ) ^ (-ξ') := by
    obtain ⟨first, second⟩ := below
    clear * - first second
    growth
  have carries : ∀ᶠ n : ℕ in atTop,
      |(P n).advantage (eve n)| < (n : ℝ) ^ (-ξ) → |(Q n).advantage (eve n)| < (n : ℝ) ^ (-ξ') := by
    filter_upwards [aliceClose, bobClose, small.abs_le_inv_pow 1, room] with n alice bob small room secure
    linarith [Protocol.advantage_sub_le_of_close (Q := Q n) (alice ()) bob (eve n), le_abs_self (δ n + δ' n),
      abs_sub_abs_le_abs_sub ((Q n).advantage (eve n)) ((P n).advantage (eve n))]
  cases sizes
  exacts [Frequently.mp (secure eve cost) carries, Eventually.mp (secure eve cost) carries]

end TriangleKeys
