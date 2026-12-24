import OneWayActions.Towers.ShortLists

/-!
# Two levels of a tower

Here are two estimates for the numbers in `Nested`, and the identity, which is nested above every level.
-/

noncomputable section
namespace OneWayActions.RandomHash

variable {Ω : Type} {h coarse fine : RandomHash Ω} {j g loss : ℕ} {θ : ℝ}

theorem Nested.mono (nested : coarse.Nested fine j g loss) {loss' : ℕ} (le : loss ≤ loss') :
    coarse.Nested fine j g loss' := by
  obtain ⟨sample, refines, fair, honest⟩ := nested
  exact ⟨sample, refines, fair.mono (by gcongr), fun θ pos large Φ => (honest θ pos large Φ).trans (by gcongr)⟩

/-- For the shares `θ` that a tower speaks of, collisions are rare enough for the Bonferroni bound. -/
theorem Separates.of_level (separates : h.Separates (1 / 2 ^ j)) (large : 10 ^ 4 ≤ θ ^ 2 * 2 ^ j) :
    h.Separates ((θ / 8) ^ 2 / 2) :=
  separates.mono ((div_le_iff₀ (by positivity)).2 (by linarith))

/-- The errors that come from Chebyshev's inequality are no larger than the probability allowed for a false winner. -/
theorem chebyshev_error_le (loss g : ℕ) (pos : 0 < θ) : (loss : ℝ) / 2 ^ (3 * g) / θ ^ 4 ≤ loss / (θ ^ 4 * 2 ^ g) := by
  rw [div_div, mul_comm]
  gcongr
  exacts [one_le_two, by omega]

/-- The hash that hides nothing, the paper's level `*`. -/
@[reducible] def identity (Ω : Type) : RandomHash Ω := ⟨Unit, Ω, .pure (), fun _ z => z⟩

theorem separates_identity {ε : ℝ} (nonneg : 0 ≤ ε) : (identity Ω).Separates ε :=
  fun _ _ ne => (Law.pr_eq_zero _ fun _ => ne).trans_le nonneg

/-- Whoever knows the positions can take the whole vote as the sample. -/
theorem noFalseWinner_identity (h : RandomHash Ω) (pos : 0 < θ) :
    h.NoFalseWinner (identity Ω) (fun _ => h.keys) θ (θ / 2) 0 :=
  fun _ => (Law.pr_eq_zero _ fun _ bad => bad fun u wins => ⟨u, rfl, (half_le_self pos.le).trans wins⟩).le

theorem nested_identity (h : RandomHash Ω) : h.Nested (identity Ω) j g loss :=
  Nested.mono (loss := 0) ⟨fun _ => h.keys, fun _ ω _ _ _ same => congrArg (h.hash ω) same, fun _ _ => by simp,
    fun θ pos _ => by simpa using h.noFalseWinner_identity pos⟩ (Nat.zero_le _)

end OneWayActions.RandomHash
