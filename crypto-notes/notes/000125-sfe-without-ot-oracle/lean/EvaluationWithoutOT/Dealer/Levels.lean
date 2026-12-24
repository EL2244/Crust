import EvaluationWithoutOT.Dealer.Oracle
import EvaluationWithoutOT.Sessions.Attackable
import Shared.LinearAlgebra.Growth

/-!
# One more level than the protocol can afford (Section 3.4)

A leak helps an attacker only if the protocol cannot see it. The prices of the levels rise in polynomial steps, so an
attacker can always pay for the next one, if there is a next one.
-/

namespace EvaluationWithoutOT.Dealer
open Shared

/-- A protocol of size `t` keeps to the levels up to `level κ`. At the cost `c`, an attacker can either try every key or
read one more level. -/
structure NextLevel (Δ : ℕ → Dealer) (allowed : Set (Query Request)) (t c : ℕ) (level : ℕ → ℕ) : Prop where
  afforded : allowed ∩ cheap (services Δ) t ⊆ requests fun κ => {r | min r.level (Δ κ).levels ≤ level κ}
  level_le : ∀ κ ≤ t, level κ ≤ (Δ κ).levels
  price_le : ∀ κ ≤ t, ∀ l ≤ level κ + 1, (Δ κ).base ^ l ≤ c
  spare : ∀ κ ≤ t, c ≤ (Δ κ).keys → level κ < (Δ κ).levels

/-- That cost is polynomial in the size of the protocol. -/
def OneMoreLevel (Δ : ℕ → Dealer) (allowed : Set (Query Request)) : Prop :=
  ∃ c, PolyBounded c ∧ ∀ t, ∃ level, NextLevel Δ allowed t (c t) level

variable {Δ : ℕ → Dealer}

private theorem pow_le_of_le_succ {a b l l' t : ℕ} (le : l' ≤ l + 1) (base : a ≤ b) (price : a ^ l ≤ t) :
    a ^ l' ≤ t * b + 1 := by
  rcases Nat.eq_zero_or_pos a with rfl | pos
  · cases l' <;> simp
  · exact (Nat.pow_le_pow_right pos le).trans ((Nat.mul_le_mul price base).trans (Nat.le_succ _))

/-- This is so if whoever can afford the top level can try every key. -/
theorem oneMoreLevel_of_short_keys (base : PolyBounded fun κ => (Δ κ).base) {b : ℕ → ℕ} (hb : PolyBounded b)
    (keys : ∀ κ, (Δ κ).keys ≤ b ((Δ κ).base ^ (Δ κ).levels + κ)) : OneMoreLevel Δ Set.univ := by
  obtain ⟨a, ha, a_mono, le_a⟩ := base.exists_monotone
  obtain ⟨b', hb', b_mono, le_b⟩ := hb.exists_monotone
  refine ⟨fun t => (t + 1) * a t + 1 + b' (t + 1 + t), by fun_prop, fun t => ?_⟩
  let level (κ : ℕ) := Nat.findGreatest ((Δ κ).base ^ · ≤ t + 1) (Δ κ).levels
  have price (κ) : (Δ κ).base ^ level κ ≤ t + 1 :=
    Nat.findGreatest_spec (P := ((Δ κ).base ^ · ≤ t + 1)) (Nat.zero_le (Δ κ).levels) (by simp)
  refine ⟨level, ?_, fun κ _ => Nat.findGreatest_le _,
    fun κ hκ l hl => (pow_le_of_le_succ hl ((le_a κ).trans (a_mono hκ)) (price κ)).trans (Nat.le_add_right ..),
    fun κ hκ many => (Nat.findGreatest_le _).lt_of_ne fun top : level κ = _ => ?_⟩
  · rintro _ ⟨-, paid⟩ H shown r rfl
    have paid : H.κ + (Δ H.κ).base ^ min r.level (Δ H.κ).levels ≤ t := paid
    exact Nat.le_findGreatest (P := ((Δ H.κ).base ^ · ≤ t + 1)) (Nat.min_le_right ..) (by omega)
  · -- The protocol can afford the top level, so there are few keys.
    have few := (keys κ).trans ((le_b _).trans (b_mono (Nat.add_le_add (top ▸ price κ) hκ)))
    beta_reduce at many
    omega

/-- It is also so, with keys of any length, if the protocol keeps to the lowest level. -/
theorem oneMoreLevel_of_lowest (base : PolyBounded fun κ => (Δ κ).base) (levels : ∀ κ, 0 < (Δ κ).levels) :
    OneMoreLevel Δ (requests fun _ => {r | r.level = 0}) := by
  obtain ⟨a, ha, a_mono, le_a⟩ := base.exists_monotone
  refine ⟨fun t => 1 * a t + 1, by fun_prop, fun t => ⟨fun _ => 0, ?_⟩⟩
  exact
    { afforded := fun q h H shown r e => (Nat.min_le_left ..).trans (Nat.le_of_eq (h.1 H shown r e))
      level_le := fun _ _ => Nat.zero_le _
      price_le := fun κ hκ l hl => pow_le_of_le_succ hl ((le_a κ).trans (a_mono hκ)) le_rfl
      spare := fun κ _ _ => levels κ }

end EvaluationWithoutOT.Dealer
