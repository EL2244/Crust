import SpnFromLpn.Decoder.Hiding
import SpnFromLpn.Decoder.Sizes
import SpnFromLpn.Estimates

/-!
# A decoder hidden in the shuffles (Lemma 7.4)

The reduction copies the errors that it cannot see into a syndrome (`Syndrome`), and lets the deck decode that. The deck can
run any shallow computation (`Programs`), and random shuffles contain the program (`Windows`). Every segment has a decoder, a
segment with an error switches itself off, and the first clean one undoes the damage (`Segments`, `Correctors`). The input
that the attacker sees stays uniform because none of this loses information (`Hiding`).

We depart from the paper in a few details. One parameter `T` gives the number of segments, of shares and of digits. The
syndrome answers yes-or-no questions in place of carrying records, and the alarms are split into shares with the rest of it.
-/

namespace SpnFromLpn
open Complexity Decoder Filter

variable {Γ ρ : Type} [Group Γ] {τ : (ρ → F2) → Γ}

/-- The programs of a layout cancel fewer than `T` errors, if the windows are long enough to find them in. -/
theorem Decoder.Layout.cancels_noise [Fintype Γ] [Fintype ρ] {T Λ n W t : ℕ} (D : Layout τ T Λ n W) (hτ : IsCut τ)
    (more : t < T) (long : Fintype.card Γ * (T + T) ≤ W) (windows : T * Λ * (n * Fintype.card Γ) ≤ 2 ^ T) :
    ∃ plan : Law (Plan Γ ρ (Sample Γ ρ T Λ (n * W)) (T * Λ * (n * W))), CancelsNoise τ t plan :=
  have : NeZero T := ⟨by omega⟩
  have found := (pr_not_full_le long windows).trans (one_div_pow_le_one_div_pow_of_le one_le_two more.le)
  exists_plan hτ D.allChanges D.isAffine D.surjective found fun _ few =>
    { reaches := fun _ c => D.reaches_target c hτ (few.trans_lt more)
      hides := D.loses_nothing hτ (few.trans_lt more) }

/-- **Lemma 7.4, noise cancellation.** `t ^ c` positions, with at most as many extra samples, are enough to survive `t`
errors. -/
theorem noise_cancellation [Finite Γ] [Finite ρ] (hτ : IsCut τ) :
    ∃ c : ℕ, ∀ t, 2 ≤ t → ∃ (ι : Type) (_ : Fintype ι) (plan : Law (Plan Γ ρ ι (t ^ c))),
      Fintype.card ι ≤ (Nat.card ρ + 1) * t ^ c ∧ CancelsNoise τ t plan := by
  have := Fintype.ofFinite Γ
  have := Fintype.ofFinite ρ
  obtain ⟨a, b, programs⟩ := exists_layout hτ
  obtain ⟨T₀, large⟩ := eventually_atTop.1 <| programs.and <| (eventually_ge_atTop (2 * Fintype.card Γ)).and <|
    eventually_le_two_pow fun T => T * T ^ b * (T ^ a * Fintype.card Γ)
  refine ⟨(T₀ + 2) * (a + b + 3), fun t two => ?_⟩
  -- A fixed power `T` of `t` is large enough.
  have more : t < t ^ (T₀ + 2) := (pow_one t).ge.trans_lt (Nat.pow_lt_pow_right two (by omega))
  have enough : T₀ ≤ t ^ (T₀ + 2) := (Nat.le_add_right T₀ 2).trans (Nat.lt_pow_self two).le
  rw [pow_mul]
  generalize t ^ (T₀ + 2) = T at more enough
  obtain ⟨⟨⟨D⟩, short⟩, long, windows⟩ := large T enough
  obtain ⟨plan, cancels⟩ := D.cancels_noise hτ more (by linarith [Nat.mul_le_mul_right T long]) windows
  rw [show T ^ (a + b + 3) = T * T ^ b * (T ^ a * T ^ 2) by ring]
  refine ⟨_, _, plan, ?_, cancels⟩
  -- The syndrome takes fewer samples than there are positions.
  have pos : 0 < T := by omega
  rw [← Nat.card_eq_fintype_card, Nat.card_sum, add_mul, one_mul]
  refine Nat.add_le_add (le_of_eq (by simp only [Nat.card_prod, Nat.card_fin]; ring)) (short.trans ?_)
  exact (Nat.le_mul_of_pos_left _ pos).trans (Nat.le_mul_of_pos_right _ (by positivity))

end SpnFromLpn
