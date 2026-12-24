import OneWayActions.OneOracle.Strings
import OneWayActions.OneOracle.Circuits
import OneWayActions.Votes.Games

/-!
# In almost all worlds games stay hard

A given player of size `S` beats the value of a game for a fraction `2 ^ (-S⁴)` of the tables (`Votes/Games`), and there are
only `2 ^ O(S³)` circuits of that size. This is the last step of the paragraph "Games" in Section 6.2.
-/

noncomputable section
namespace OneWayActions
open Complexity Cryptography Classical Filter

/-- The game shows at most `S` encodings, and the player reads and writes at most `S` bits. -/
def Game.Fits {Ω E : Type} (g : Game Ω E) (S : ℕ) : Prop :=
  Fintype.card g.Slot ≤ S ∧ Nat.card g.Input ≤ S ∧ Nat.card g.Output ≤ S

theorem Game.Fits.mono {Ω E : Type} {g : Game Ω E} {S S' : ℕ} (h : g.Fits S) (le : S ≤ S') : g.Fits S' :=
  ⟨h.1.trans le, h.2.1.trans le, h.2.2.trans le⟩

namespace Hashing
variable {H : Hashing}

/-- With these services and the table `F`, some circuit of size `S` wins the game with probability at least `v + 1 / (8 S)`. -/
def CircuitExceeds (g : Game H.Position (List Bool)) (v : ℝ) (S : ℕ) (services : List H.Service)
    (F : Table H.Query) : Prop :=
  ∃ A, MapInSize (.oracle (onStrings services F) S) A S ∧ v + 1 / (8 * S) ≤ g.success (fun z => F (.encode z)) A

/-- The union bound over all circuits of size `S`. -/
theorem unlikely_circuitExceeds (predictable : H.Predictable) (services : List H.Service) :
    ∀ᶠ S : ℕ in atTop, ∀ (g : Game H.Position (List Bool)) (v : ℝ), g.Fits S → (∀ c i, H.length (g.shown c i) ≤ S) →
      g.ValueAtMost (H.voters (S ^ 50)) id v → Unlikely (CircuitExceeds g v S services) (1 / 2 ^ (2 * S)) := by
  have exponents : ∀ᶠ S : ℕ in atTop, 8 ≤ S ∧ 2 * S ^ 3 + 2 * S ≤ S ^ 4 := by growth
  filter_upwards [unlikely_win predictable, exponents] with S unlikely ⟨large, room⟩ g v ⟨slots, input, output⟩ short value
  refine (Unlikely.exists fun d : Circuits.Description g.Input g.Output S =>
    unlikely g v slots short value (fun x => (Circuits.eval d x).subst (behind services))
      fun x => (Circuits.costsAtMost_eval d x).subst (costsAtMost_behind services)).mono ?_ ?_
  · rintro F - ⟨A, circuit, wins⟩
    obtain ⟨d, rfl⟩ := Circuits.exists_description (by omega) circuit
    unfold onStrings at wins
    exact ⟨d, by simpa only [QueryAlg.run_subst] using wins⟩
  · rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    exact_mod_cast (Nat.mul_le_mul_right _ (Circuits.card_description_le large input output)).trans
      ((pow_add 2 _ _).ge.trans (Nat.pow_le_pow_right two_pos room))

/-- **Hardness.** In almost all worlds, for all large `n`, no circuit of size `S n` exceeds the value of any of
exponentially many games by `1 / (8 S n)`. -/
theorem eventually_hard (predictable : H.Predictable) {S : ℕ → ℕ} {v : ℕ → ℝ} {ι : ℕ → Type} [∀ n, Finite (ι n)]
    (game : ∀ n, ι n → Game H.Position (List Bool))
    (h : ∀ᶠ n in atTop, n ≤ S n ∧ Nat.card (ι n) ≤ 2 ^ S n ∧ ∀ i, (game n i).Fits (S n) ∧
      (∀ c k, H.length ((game n i).shown c k) ≤ S n) ∧ (game n i).ValueAtMost (H.voters (S n ^ 50)) id (v n)) :
    ∀ᶠ w in H.worlds, ∀ᶠ n in atTop, ¬∃ i, CircuitExceeds (game n i) (v n) (S n) w.services w.table := by
  suffices rare : ∀ services, ∀ᶠ n in atTop,
      Unlikely (fun F => ∃ i, CircuitExceeds (game n i) (v n) (S n) services F) (1 / 2 ^ n) from
    eventually_worlds fun services => borel_cantelli 1 (rare services)
  intro services
  have unbounded : Tendsto S atTop atTop := tendsto_atTop_mono' _ (h.mono fun _ => And.left) tendsto_id
  filter_upwards [h, unbounded.eventually (unlikely_circuitExceeds predictable services)] with n ⟨large, few, games⟩ unlikely
  refine (Unlikely.exists fun i => unlikely _ _ (games i).1 (games i).2.1 (games i).2.2).mono (fun _ _ => id) ?_
  rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul, two_mul, pow_add]
  exact_mod_cast Nat.mul_le_mul few (Nat.pow_le_pow_right two_pos large)

end Hashing
end OneWayActions
