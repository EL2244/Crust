import ShortCollisions.Selection.Levels

/-!
# Adding up the levels

The selection lemma holds for every oracle whose table hides its holes. The sample executions are fixed by averaging.
-/

noncomputable section
namespace ShortCollisions
open Real Fintype

variable {Ω Q R V X : Type} [Finite Ω] [Nonempty Ω] [Fintype R] [Nonempty R] [Fintype V] [Nonempty V] [Fintype X]
  {M : Model Ω Q R V} {S T : ℕ} {L : ℝ}

theorem SelectionRange.one_le {n N : ℕ} (range : SelectionRange n N S T L) : 1 ≤ L := by
  have : (3 : ℝ) ≤ N := by exact_mod_cast (by linarith [range.sparse, Nat.mul_pos range.advice_pos range.time_pos] : 3 ≤ N)
  exact exp_le_exp.1 (by linarith [exp_one_lt_three, range.vertices])

/-- **The selection lemma, for any oracle that hides its holes.** -/
theorem Selection.Table.Hides.hardToSelect {tb : Selection.Table M X} (hides : tb.Hides T L)
    (range : SelectionRange (card X) (card V) S T L) : M.HardToSelect S T L := by
  intro ι H _ _ targets small offline μ s dense sel hint
  have hL := range.one_le
  obtain ⟨hS, hT, sparse, vertices, entries⟩ := range
  have hS' : (1 : ℝ) ≤ S := Nat.one_le_cast.2 hS
  have below {n : ℕ} (h : n ≤ card V) : n ≤ exp L := (Nat.cast_le.2 h).trans vertices
  have setting : Setting tb ι (Fin S × Fin T ⊕ Fin S × Fin T) T L :=
    ⟨hides, targets, hT, hL, by nlinarith, by simp only [card_sum, card_prod, card_fin]; omega, vertices, entries⟩
  -- Fix sample tuples for which an entry is rarely late.
  obtain ⟨ys, best⟩ := ((unif (ι → R)).iid (Fin S)).exists_le_ex fun ys => μ.pr fun F => tb.Late (sel (hint F)) T L ys F
  have late : (μ.pr fun F => tb.Late (sel (hint F)) T L ys F) * card ι ≤ 1 :=
    (mul_le_mul (best.trans ((Law.ex_comm _ _ _).le.trans (Law.ex_le_const _ fun F =>
        pr_late_le tb (sel (hint F)) entries (by exact_mod_cast below (n := S + 1) (by nlinarith)) F)))
      (below (by nlinarith)) (Nat.cast_nonneg _) (exp_pos _).le).trans (by rw [← exp_add]; simp)
  refine ⟨fun τ => .ofRuns M (fun ρ => sel τ (ys ρ)) T, ?_⟩
  -- There are about `L` levels, and the compression lemma bounds each.
  let levels := Nat.log 2 (2 * S + 1) + 1
  have few_levels : (levels : ℝ) ≤ 3 * L := by
    have := below ((Nat.pow_log_le_self 2 (x := 2 * S + 1) (by omega)).trans (by nlinarith))
    rw [← log_le_iff_le_exp (by positivity)] at this
    simp only [levels]
    push_cast at this ⊢
    rw [log_pow] at this
    linarith [mul_le_mul_of_nonneg_left half_lt_log_two.le (Nat.cast_nonneg (α := ℝ) (Nat.log 2 (2 * S + 1)))]
  have hs : 0 ≤ s := by simpa using dense (fun _ => 1) fun _ => zero_le_one
  have length : 0 ≤ μ.ex fun F => count (hint F) := Law.ex_nonneg _ _ fun _ => count_nonneg _
  have level {j} (hj : j ∈ Finset.range levels) := ex_level_le setting hS sparse small dense sel (fun τ => extended (sel τ) ys offline)
    hint (n := 2 ^ j) (by positivity)
    ((Nat.pow_le_of_le_log (y := 2 * S + 1) (by omega) (Nat.le_of_lt_succ (Finset.mem_range.1 hj))).trans (by omega))
  generalize (μ.ex fun F => count (hint F)) = h at *
  -- If an entry is late, use the trivial bound.
  calc _ ≤ μ.ex fun F => ∑ j ∈ Finset.range levels,
          tb.favour (extended (sel (hint F)) ys offline) (sel (hint F)) T (stage · < 2 ^ j) (8 * L / (2 ^ j : ℕ)) F +
            2 * S * T * (ind (tb.Late (sel (hint F)) T L ys F) * card ι) := Law.ex_mono _ fun F => by
        by_cases isLate : tb.Late (sel (hint F)) T L ys F
        · refine le_add_of_nonneg_of_le (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
            mul_nonneg (ind_nonneg _) (mul_nonneg (ind_nonneg _) (M.preference_nonneg _ _ _ _))) ?_
          refine (Finset.sum_le_sum fun _ _ => (ind_mul_le _ (M.preference_nonneg _ _ _ _)).trans (M.preference_le _ _ _ _)).trans ?_
          simp only [ind_of isLate, Finset.sum_const, Finset.card_univ, card_sum, card_prod, card_fin, nsmul_eq_mul]
          push_cast; linarith
        · rw [ind_of_not isLate, zero_mul, mul_zero, add_zero]
          exact sum_le_levels tb _ hL offline isLate
    _ ≤ levels * (2 ^ 48 * L ^ 2 * T * (6 * S + card ι + 2 * (s + L * h + 4))) + 2 * S * T := by
        rw [Law.ex_add, Law.ex_sum, Law.ex_const_mul, Law.ex_mul_const, ex_ind]
        exact add_le_add ((Finset.sum_le_sum fun j => level).trans (by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]))
          (mul_le_of_le_one_right (by positivity) late)
    _ ≤ _ := by
        have hD : (0 : ℝ) ≤ card ι := Nat.cast_nonneg _
        have h₁ : 6 * S + card ι + 2 * (s + L * h + 4) ≤ 14 * (S + s + L * h + L * card ι) := by nlinarith
        have h₂ : S ≤ S + s + L * h + L * card ι := by nlinarith
        generalize S + s + L * h + L * card ι = total at *
        have h₃ : 0 ≤ T * total := mul_nonneg (Nat.cast_nonneg _) (by linarith)
        calc _ ≤ 3 * L * (2 ^ 48 * L ^ 2 * T * (14 * total)) + 2 * total * T := by gcongr
          _ ≤ _ := by
            linarith [mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hL (show 3 ≤ 4 by norm_num)) h₃,
              mul_le_mul_of_nonneg_right (one_le_pow₀ hL (n := 4)) h₃]

end ShortCollisions
