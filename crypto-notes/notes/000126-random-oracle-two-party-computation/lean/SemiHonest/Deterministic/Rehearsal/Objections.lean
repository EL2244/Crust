import SemiHonest.Deterministic.Rehearsal.Setting
import SemiHonest.Deterministic.Rehearsal.DecisionLists
import SemiHonest.Background.Threshold

/-!
# The rehearsal

The parties toss public coins to make up a run on random inputs, and a threshold. They go through its messages, and the sender
of each objects if its score is above the threshold. The rehearsal is called off before it would rule out too many inputs.
So it never cuts off much, and it seldom separates adjacent cells (Lemma 8.13).
-/

noncomputable section
namespace SemiHonest.Deterministic.Setting
open Finset DecisionList

variable {Z V M X Y O : Type} (s : Setting Z V M X Y O) {e e' : X × Y}

/-- A nearly uniform threshold between `1 / 4` and `1 / 2`. -/
def threshold : Law ℝ := (exists_threshold (1 / 4) (w := 1 / 4) (by norm_num) s.ζ_pos).choose

theorem threshold_bounds {θ : ℝ} (h : θ ∈ s.threshold.support) : 1 / 4 ≤ θ ∧ θ ≤ 1 / 2 :=
  ((exists_threshold (1 / 4) (w := 1 / 4) (by norm_num) s.ζ_pos).choose_spec.1 θ h).imp id fun _ => by linarith

theorem threshold_between (u v : ℝ) : (s.threshold.pr fun θ => ¬(u ≤ θ ↔ v ≤ θ)) ≤ 4 * |u - v| + s.ζ :=
  ((exists_threshold (1 / 4) (w := 1 / 4) (by norm_num) s.ζ_pos).choose_spec.2 u v).trans_eq (by ring)

/-- The public coins of one rehearsal: a run and a threshold. -/
def coins : Law (Run Z V M × ℝ) := s.random.prod s.threshold

variable [Finite V]

/-- The rehearsal `Γ` for given coins. -/
def rehearsal (w : Run Z V M × ℝ) : DecisionList X Y := fun t e => s.ruledOut (t + 1) w.1 ≤ 1 / 16 ∧ w.2 < s.D t e w.1

theorem rehearsal_congr (w : Run Z V M × ℝ) {t : ℕ} (same : SameInput (speaker t) e e') :
    s.rehearsal w t e ↔ s.rehearsal w t e' := by
  simp only [rehearsal, D, s.runs_congr same]

/-- The probability that somebody objects when the real inputs are `e`. -/
def objectionRate (e : X × Y) : ℝ := s.coins.pr fun w => Stops s.R (s.rehearsal w) e

/-- **Lemma 8.13.** The strips of one rehearsal cover at most a quarter of the weight. -/
theorem pr_stops_le {w : Run Z V M × ℝ} (hw : w ∈ s.coins.support) (R : ℕ) : s.ρ.pr (Stops R (s.rehearsal w)) ≤ 1 / 4 := by
  have low := (s.threshold_bounds (Law.mem_support_prod.1 hw).2).1
  suffices s.ρ.pr (Stops R (s.rehearsal w)) ≤ 1 / 4 ∧ s.ρ.pr (Stops R (s.rehearsal w)) ≤ 4 * s.ruledOut R w.1 from this.1
  induction R with
  | zero => rw [s.ρ.pr_eq_zero (by simp [Stops])]; norm_num [ruledOut]
  | succ t ih =>
    by_cases on : s.ruledOut (t + 1) w.1 ≤ 1 / 16
    · have strip : s.ρ.pr (s.rehearsal w t) ≤ 4 * s.meanD t w.1 := by
        rw [meanD, ← Law.ex_const_mul]
        exact s.ρ.pr_le_ex (fun e => by linarith [(s.test_D t e).nonneg w.1]) fun e he => by linarith [he.2]
      have union := s.ρ.pr_le_add (E := Stops (t + 1) (s.rehearsal w)) fun _ => stops_succ.1
      have sum : s.ruledOut (t + 1) w.1 = s.ruledOut t w.1 + s.meanD t w.1 := sum_range_succ _ _
      constructor <;> linarith [ih.2]
    · have same := s.ρ.pr_mono (E := Stops (t + 1) (s.rehearsal w)) fun _ h => (stops_succ.1 h).resolve_right (on ·.1)
      constructor <;> linarith [ih.1, ih.2, s.ruledOut_mono (t.le_add_right 1) w.1]

/-- **Lemma 8.13.** A rehearsal seldom separates adjacent cells. As long as the receiver has not objected the run is plausible
for it, and then the sender's two inputs have nearly the same score. -/
theorem pr_separates_le {i : Bool} (adjacent : Adjacent s.dom s.f i e e') :
    (s.coins.pr fun w => (s.rehearsal w).Separates s.R e e') ≤ s.R * (29 * s.ζ) := by
  let splits (t : ℕ) (w : Run Z V M × ℝ) := ¬(s.rehearsal w t e ↔ s.rehearsal w t e') ∧ ∀ j < t, ¬s.rehearsal w j e
  suffices round : ∀ t ∈ range s.R, s.coins.pr (splits t) ≤ 29 * s.ζ by
    have := s.coins.pr_exists_mem_le_card_mul _ round
    rw [card_range] at this
    exact le_trans (Law.pr_mono _ fun w ⟨t, lt, differ, first⟩ => ⟨t, mem_range.2 lt, differ, fun j h => (first j h).1⟩) this
  intro t lt
  have pos := s.ζ_pos
  obtain rfl | rfl := i.eq_or_eq_not (speaker t)
  · rw [Law.pr_eq_zero _ fun w h => h.1 (s.rehearsal_congr w adjacent.input)]
    linarith
  obtain ⟨A, plausible⟩ := s.exists_plausible (mem_range.1 lt) adjacent
  have each (ω) : (s.threshold.pr fun θ => splits t (ω, θ)) ≤
      4 * (A ω * |s.D t e ω - s.D t e' ω|) + s.ζ + if A ω = 0 ∧ ∀ j < t, s.D j e ω ≤ 1 / 2 then 1 else 0 := by
    rcases plausible.zero_or_one ω with zero | one
    · simp only [zero, zero_mul, true_and]
      split_ifs with low
      · linarith [s.threshold.pr_le_one fun θ => splits t (ω, θ)]
      refine (Law.pr_eq_zero_iff.2 fun θ hθ ⟨differ, first⟩ => low fun j lt => ?_).trans_le (by linarith)
      have on : s.ruledOut (t + 1) ω ≤ 1 / 16 := by_contra fun off => differ (iff_of_false (off ·.1) (off ·.1))
      exact (not_lt.1 fun high => first j lt ⟨(s.ruledOut_mono (by omega) ω).trans on, high⟩).trans (s.threshold_bounds hθ).2
    · rw [ite_eq_right (by simp [one]), one, one_mul, add_zero]
      exact (Law.pr_mono _ fun θ h same => h.1 (and_congr .rfl (lt_iff_lt_of_le_iff_le same))).trans (s.threshold_between _ _)
  refine (s.random.ex_mono each).trans ?_
  rw [Law.ex_add, Law.ex_add, Law.ex_const_mul, Law.ex_const, ← Law.pr_eq]
  linarith [plausible.agree_D, plausible.rarely_fails]

end SemiHonest.Deterministic.Setting
