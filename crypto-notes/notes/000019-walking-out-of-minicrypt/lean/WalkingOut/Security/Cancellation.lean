import WalkingOut.Security.NoTrace
import WalkingOut.Runs.MajorityVote

/-!
# Every level but the top cancels (Sections 2.5 and 8.2)

This is the heart of the walk: a hybrid argument whose terms the parties sample. Write `Δ_ℓ` for half the difference
between `a = 1` and `a = 0` at level `ℓ`. Reading gives Bob a lead of `Δ_L`, in public. The stops and relays of step `j`
add `Δ_(j-1) - Δ_j`, which moves that lead one level up. What remains is `Δ_0`, which no small circuit can see.

Below, `L = k`, and `c : Choices k` consists of Alice's bit `c.a`, Bob's plan and the coin of Dummy. The run ends at
`c.level`. Bob's guess in an ideal run is `c.guess c.a`, and `signOf` turns it into the sign `σ`.
-/

noncomputable section
namespace WalkingOut.Security
variable {k : ℕ}

/-- The mean of any function of `(a, ℓ)`, taken with the sign of Bob's ideal guess, telescopes to its top level. -/
theorem weights_telescope (Ψ : Bool → ℕ → ℝ) :
    ((unif (Choices k)).ex fun c => signOf (c.guess c.a) * Ψ c.a c.level) = (Ψ true 0 - Ψ false 0) / (8 * (k + 1)) := by
  let Δ (ℓ : ℕ) : ℝ := (Ψ true ℓ - Ψ false ℓ) / 2
  -- What one strategy contributes, on average over Alice's bit and the coin of Dummy.
  let share (s : Strategy) : ℝ := (unif Bool).ex fun a => (unif Bool).ex fun coin =>
    signOf (s.guess (if s = .dummy then coin else a)) * Ψ a (s.level k a)
  have stop (j : ℕ) : share (.stop j) = (Ψ false j + Ψ true j) / 2 := by
    simp [share, ex_unif_bool, Strategy.guess, Strategy.level]
  have relay (j : ℕ) : share (.relay (j + 1)) = (-Ψ false j + -Ψ true (j + 1)) / 2 := by
    simp [share, ex_unif_bool, Strategy.guess, Strategy.level]
  have read : share .read = Δ k := by
    simp [share, ex_unif_bool, Strategy.guess, Strategy.level, Δ, sub_eq_neg_add]
  have dummy : share .dummy = 0 := by simp [share, ex_unif_bool, Strategy.guess]
  have step (j : ℕ) : share (.stop j) + share (.stop (j + 1)) + 2 * share (.relay (j + 1)) = Δ j - Δ (j + 1) := by
    simp only [stop, relay, Δ]
    ring
  calc ((unif (Choices k)).ex fun c => signOf (c.guess c.a) * Ψ c.a c.level)
    _ = (unif (BobPlan k)).ex fun plan => share plan.strategy := by
      simp only [ex_unif_pair]
      exact Law.ex_comm ..
    _ = (Δ k + ∑ j ∈ Finset.range k, (Δ j - Δ (j + 1))) / (4 * k + 3 + 1) := by
      rw [ex_plan, List.map_append, List.sum_append, sum_stopsAndRelays]
      simp [step, read, dummy]
    _ = (Ψ true 0 - Ψ false 0) / (8 * (k + 1)) := by
      rw [Finset.sum_range_sub', add_sub_cancel, div_div]
      ring

/-- **Lemma 8.3 (cancellation).** In an ideal run, Bob's guess is correlated with a function `ψ` of `(ω, a, ℓ)` only
through the values of `ψ` at level 0. This holds for every `ψ`, efficient or not, which is why nothing is assumed about
the stairs below the top. -/
theorem cancellation {Ω : Type} [Finite Ω] [Nonempty Ω] (ψ : Ω → Bool → ℕ → ℝ) :
    ((unif (Ω × Choices k)).ex fun x => signOf (x.2.guess x.2.a) * ψ x.1 x.2.a x.2.level) =
      (((unif Ω).ex fun ω => ψ ω true 0) - (unif Ω).ex fun ω => ψ ω false 0) / (8 * (k + 1)) := by
  rw [ex_unif_pair, ← Law.ex_sub, ← Law.ex_div_const]
  exact Law.ex_congr _ fun ω => weights_telescope (ψ ω)

end WalkingOut.Security
