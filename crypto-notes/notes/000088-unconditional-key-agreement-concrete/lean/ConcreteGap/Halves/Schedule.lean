import ConcreteGap.Halves.Plan

/-!
# The final intervals

Once the coloring is known, the later stage of each pair extends its interval backwards for as long as it can afford to. Either
it swallows the interval of the earlier stage, or it has spent its whole allowance; and then the earlier stage can afford what
is left, because the two can afford their intervals together.
-/

namespace ConcreteGap

/-- Moving a boundary back from `b` towards `a`, while `P` holds, until `Q` holds too. -/
theorem exists_boundary {P Q : ℕ → Prop} {a b : ℕ} (hab : a ≤ b) (first : P b) (last : Q a)
    (step : ∀ τ, a ≤ τ → τ < b → P τ ∨ Q (τ + 1)) : ∃ τ, a ≤ τ ∧ τ ≤ b ∧ P τ ∧ Q τ := by
  induction b, hab using Nat.le_induction with
  | base => exact ⟨a, le_rfl, le_rfl, first, last⟩
  | succ b hab ih =>
    rcases step b hab b.lt_succ_self with further | done
    · obtain ⟨τ, above, below, both⟩ := ih further fun τ above below => step τ above (by omega)
      exact ⟨τ, above, by omega, both⟩
    · exact ⟨b + 1, by omega, le_rfl, first, done⟩

/-- **Every turn leaves enough hidden,** for some coloring of the boxes and some intervals that cover the circuit. The `i`-th
interval from the end runs from `T (i + 1)` to `T i`. -/
theorem BoxGraph.Fits.exists_schedule {V E : Type} [Fintype V] {G : BoxGraph V E} {C : Criterion} {q : ℝ} (fits : G.Fits C q)
    (cuts : RandomCuts C.c (C.Λ * q)) (last : ℕ) :
    ∃ (color : V → Bool) (T : ℕ → ℕ), Antitone T ∧ T 0 = last ∧ T C.K = 0 ∧
      ∀ i < C.K, G.revealed (C.δ (C.K - 1 - i)) color (i % 2 = 0) (T (i + 1)) (T i) (T (i - 1)) ≤ C.allowance q i := by
  have valid := fits.tidy.valid
  obtain ⟨T, stop, plan⟩ := fits.exists_plan last
  obtain ⟨R⟩ := valid.nonempty_randomColoring cuts
  obtain ⟨color, suits⟩ := R.exists_suits fits.holds.1 fits.pos fits.tidy plan.antitone
    (by linarith [fits.gates, fits.large]) fits.inputs (by linarith [fits.large])
  have hδ (i) (hi : i < C.K) : (C.δ (C.K - 1 - i) : ℝ) ≤ 1 := by
    obtain ⟨-, -, -, -, δmax_le, -, -, fractions, -⟩ := fits.holds.1
    exact_mod_cast ((fractions _ (by omega)).2.1.trans δmax_le).trans (by norm_num)
  -- The boundary within each pair. The other boundaries stay where they are.
  have boundary (i) : ∃ τ, T (i + 1) ≤ τ ∧ τ ≤ T i ∧ (¬(i < C.K ∧ i % 2 = 1) → τ = T i) ∧ (i < C.K → i % 2 = 1 →
      G.revealed (C.δ (C.K - 1 - (i - 1))) color true τ (T (i - 1)) (T (i - 1 - 1)) ≤ C.allowance q (i - 1) ∧
        G.revealed (C.δ (C.K - 1 - i)) color false (T (i + 1)) τ (T (i - 1)) ≤ C.allowance q i) := by
    have le := plan.antitone (Nat.le_add_right i 1)
    by_cases inner : i < C.K ∧ i % 2 = 1
    case neg => exact ⟨T i, le, le_rfl, fun _ => rfl, fun hi odd => absurd ⟨hi, odd⟩ inner⟩
    obtain ⟨hi, odd⟩ := id inner
    have later := fits.later_le plan (i := i - 1) (by omega) (suits _ (by omega)) (by omega)
    rw [Nat.sub_add_cancel (by omega)] at later
    refine (exists_boundary (P := fun τ => G.revealed _ color true τ _ _ ≤ C.allowance q (i - 1))
      (Q := fun τ => G.revealed (C.δ (C.K - 1 - i)) color false (T (i + 1)) τ (T (i - 1)) ≤ C.allowance q i) le later ?_
      fun τ above below => or_iff_not_imp_left.2 fun spent => ?_).imp
      fun τ ⟨above, below, both⟩ => ⟨above, below, (absurd inner ·), fun _ _ => both⟩
    · have shortened := G.revealed_add_le (hδ i hi) color false (T (i + 1)) le (le_refl (T (i - 1)))
      have idle := fits.idle_le plan hi (suits i hi) odd
      unfold revealed at shortened idle ⊢
      linarith only [shortened, idle]
    · have together := fits.pair_le plan hi (suits i hi) odd (τ := τ + 1) ⟨by omega, below⟩
      have box : G.work color true τ ≤ G.work color true (τ + 1) + (21 : ℕ) :=
        valid.after_le_succ (fun v => by have := valid.shape v; split_ifs <;> omega) τ
      rw [Nat.cast_ofNat] at box
      unfold revealed at together spent ⊢
      linarith only [together, box, not_le.1 spent]
  choose T' above below stays affordable using boundary
  refine ⟨color, T', antitone_nat_of_succ_le fun i => (below _).trans (above i), (stays 0 (by omega)).trans stop,
    (stays _ (by omega)).trans plan.start, fun i hi => ?_⟩
  by_cases even : i % 2 = 0
  · have planned : G.revealed (C.δ (C.K - 1 - i)) color true (T' (i + 1)) (T i) (T (i - 1)) ≤ C.allowance q i := by
      by_cases paired : i + 1 < C.K
      · exact (affordable (i + 1) paired (by omega)).1
      · exact stays (i + 1) (by omega) ▸ fits.later_le plan hi (suits i hi) even
    rw [decide_eq_true even, stays i (by omega)]
    linarith only [planned, G.revealed_add_le (hδ i hi) color true (T' (i + 1)) (le_refl (T i)) (below (i - 1))]
  · rw [decide_eq_false even, stays (i + 1) (by omega), stays (i - 1) (by omega)]
    exact (affordable i hi (by omega)).2

end ConcreteGap
