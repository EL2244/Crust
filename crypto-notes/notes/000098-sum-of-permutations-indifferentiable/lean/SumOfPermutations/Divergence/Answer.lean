import SumOfPermutations.Divergence.Inverse

/-! # The divergence of one answer (Lemma 12.1 and Proposition 12.4) -/

noncomputable section
namespace SumOfPermutations.Timed
open Real (exp log)
variable {Γ : Graph}

/-- The bound of Proposition 12.4. -/
def loss (s : Timed Γ) (P : Params Γ) : ℝ := 0.6 * (1.7 * √P.μ * s.view.ε + 1.1 * s.κ + 1.2 * P.δ) ^ 2

/-- A query that the table answers has the same answer in both worlds, and shows nothing about `F`. -/
theorem Early.old_divergence {s : Timed Γ} {P : Params Γ} (hs : s.Early P) {a : Ask Γ} {e : Entry Γ} (he : e ∈ s.view.table)
    (old : e.Answers a) : s.DivergesAtMost (.inr a) 0 := by
  intro payoff pos
  have still (z : Γ.Z) : s.view.rate (.inr a) z = 0 := by
    obtain x | y := a
    · rfl
    · simp [View.rate, hs.view.β_used (Table.mem_used.2 ⟨e, he, old⟩)]
  have real (π : Matching Γ) (hπ : π ∈ s.view.posterior.support) (τ : ℝ) :
      (s.after (.inr a) π τ).belief.ex (payoff · (π.reply (.inr a))) = s.belief.ex (payoff · (.inr e)) := by
    obtain ⟨rfl, same⟩ := hs.view.after_old (hs.view.mem_support.1 hπ) he old
    simp only [after, same, still, mul_zero, add_zero]
    rfl
  have ideal (F : Γ.X → Γ.Z) : s.view.table.idealMean F (payoff F) (.inr a) = payoff F (.inr e) := by
    have unique (e' : Entry Γ) : e' ∈ s.view.table ∧ e'.Answers a ↔ e' = e :=
      ⟨fun h => hs.view.table e' h.1 e he a h.2 old, fun h => h ▸ ⟨he, old⟩⟩
    simp [Table.idealMean, Table.chance, unique]
  rw [Law.ex_congr_support _ fun π hπ => Law.ex_congr _ fun τ => congrArg log (real π hπ τ), Law.ex_const, Law.ex_const,
    sub_zero, Real.exp_log (Law.ex_pos _ fun F => pos F _), s.belief.ex_congr ideal]

/-- **Proposition 12.4,** in the form of Donsker and Varadhan: `KL(real ‖ ideal) ≤ k` means that
`E_real ln u - k ≤ ln E_ideal u` for all positive `u`. The payoff may depend on `F`, so this includes Lemma 12.1. -/
theorem Early.answer_divergence {s : Timed Γ} {P : Params Γ} (hs : s.Early P) (good : s.Good P) (c : Query Γ)
    (payoff : (Γ.X → Γ.Z) → Answer Γ → ℝ) (pos : ∀ F r, 0 < payoff F r) :
    exp ((s.view.posterior.ex fun π => Γ.clock.ex fun τ => log ((s.after c π τ).belief.ex (payoff · (π.reply c)))) - s.loss P)
      ≤ s.belief.ex fun F => s.view.table.idealMean F (payoff F) c := by
  suffices h : s.DivergesAtMost c (s.loss P) from h payoff pos
  have forward : 0.6 * s.κ ^ 2 + 0.6 * (2.2 * s.view.ε + 1.1 * P.δ) ^ 2 ≤ s.loss P := by
    have ε : 0 ≤ s.view.ε := rms_nonneg _ _
    have κ : 0 ≤ s.κ := Real.sqrt_nonneg _
    have δ := P.δ_pos
    have μ : 1.3 ≤ √P.μ := Real.le_sqrt_of_sq_le (le_trans (by norm_num) (Nat.cast_le.2 P.μ_ge))
    have larger := pow_le_pow_left₀ (a := 2.2 * s.view.ε + 1.1 * P.δ + s.κ) (b := 1.7 * √P.μ * s.view.ε + 1.1 * s.κ + 1.2 * P.δ)
      (by linarith) (by linarith [mul_le_mul_of_nonneg_right μ ε]) 2
    rw [loss]
    linarith [mul_nonneg ε κ, mul_nonneg δ.le κ]
  obtain x | a := c
  · exact (hs.construction_divergence good x).mono (le_trans (le_add_of_nonneg_right (by positivity)) forward)
  by_cases old : ∃ e ∈ s.view.table, e.Answers a
  · obtain ⟨e, he, old⟩ := old
    exact (hs.old_divergence he old).mono (le_trans (by positivity) forward)
  obtain x | y := a
  · exact (hs.forward_divergence good (mt Table.mem_inputs.1 old)).mono forward
  · exact hs.inverse_divergence good (mt Table.mem_used.1 old)

end SumOfPermutations.Timed
