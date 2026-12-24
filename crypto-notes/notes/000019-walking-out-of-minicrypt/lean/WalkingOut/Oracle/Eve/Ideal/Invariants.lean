import WalkingOut.Oracle.Eve.Ideal.Experiment
import WalkingOut.Oracle.Eve.Ideal.Runs

/-!
# Along the ideal experiment (Section 10.5)

Three things hold at every step, whatever the randomness is. Eve's advice stays in the table. Each party has seen at
most two labels for each query. And all that has happened depends only on the places of the tapes that the notes
mention.
-/

noncomputable section
namespace WalkingOut.Oracle.Ideal
open Cryptography Finset Forest
variable {W : Forest} {Cn M : Type} {T : Attack W Cn M} {s : View W Cn M} {r : Result W M} {e j n : ℕ} {S : Bool}
  {v : Cn × W.Config} {ω ω' : Bool → Cn × W.Config}

theorem atMost_probe (θ : ℕ) (item : Option (Item W)) : (probe M θ item).AtMost 2 := by
  rcases item with _ | _ | _ <;> simp [probe]

theorem within_probe (θ : ℕ) (item : Option (Item W)) : (probe M θ item).Within (CutOff θ) := by
  rcases item with _ | _ | _ <;> simp [probe, CutOff]

theorem sum_cost (n q : ℕ) : ∑ j ∈ range (q + 1), cost n j = n + 2 * q := by
  simp +arith [sum_range_succ', cost]

@[simp] theorem Table.publish_U (b : Table W) (r : Result W M) : (b.publish r).U = b.U := by cases r <;> rfl

@[simp] theorem Table.publish_Z (b : Table W) (r : Result W M) : (b.publish r).Z = b.Z := by cases r <;> rfl

namespace Attack

/-! ## The steps -/

/-- Induction along the experiment. -/
theorem along_steps (T : Attack W Cn M) {P : ℕ → ℕ → Prop} (start : P 0 0)
    (epoch : ∀ e, P e (T.probes e + 1) → P (e + 1) 0) (step : ∀ e j, P e j → P e (j + 1)) (e j : ℕ) : P e j := by
  induction e generalizing j with
  | zero => exact j.rec start (step 0)
  | succ e ih => exact j.rec (epoch e (ih _)) (step (e + 1))

/-- The number of queries before step `j` of epoch `e`. -/
def spent (T : Attack W Cn M) (n e j : ℕ) : ℕ := ∑ i ∈ range e, (n + 2 * T.probes i) + ∑ i ∈ range j, cost n i

theorem spent_step : T.spent n e (j + 1) = T.spent n e j + cost n j := by simp [spent, sum_range_succ, add_assoc]

theorem spent_epoch : T.spent n (e + 1) 0 = T.spent n e (T.probes e + 1) := by
  rw [spent, spent, sum_cost, sum_range_succ, sum_range_zero, add_zero]

theorem spent_le (epoch : e < T.count) (step : j ≤ T.probes e) : T.spent n e j + cost n j ≤ T.totalQueries n :=
  calc T.spent n e j + cost n j
    _ ≤ T.spent n (e + 1) 0 := by rw [← spent_step, spent_epoch, spent, spent]; gcongr
    _ ≤ T.totalQueries n := sum_le_sum_of_subset (range_mono epoch)

/-- The union bound over all the steps, for an event that has probability `p e` for each query of epoch `e`. -/
theorem pr_some_step_le {Ω : Type} {μ : Law Ω} {bad : ℕ → ℕ → Ω → Prop} {p : ℕ → ℝ}
    (each : ∀ e < T.count, ∀ j ≤ T.probes e, μ.pr (bad e j) ≤ cost n j * p e) :
    (μ.pr fun ω => ∃ e < T.count, ∃ j ≤ T.probes e, bad e j ω) ≤ ∑ e ∈ range T.count, (n + 2 * T.probes e) * p e :=
  calc _ = μ.pr fun ω => ∃ e ∈ range T.count, ∃ j ∈ range (T.probes e + 1), bad e j ω := by
        simp only [mem_range, Nat.lt_succ_iff]
    _ ≤ ∑ e ∈ range T.count, ∑ j ∈ range (T.probes e + 1), cost n j * p e :=
        (μ.pr_exists_mem_le ..).trans <| sum_le_sum fun e epoch => (μ.pr_exists_mem_le ..).trans <|
          sum_le_sum fun j step => each e (mem_range.1 epoch) j (mem_range_succ_iff.1 step)
    _ = _ := by simp [← sum_mul, ← Nat.cast_sum, sum_cost]

variable [Finite Cn] [Nonempty Cn]

theorem atMost_algorithm (few : T.AtMost n) (coins : Cn) : (T.algorithm s e j coins).AtMost (cost n j) := by
  cases j
  exacts [(few ..).map _, atMost_probe ..]

@[simp] theorem notes_speaker : (T.observe s e j r).notes (T.speaker e) v = (T.idealStep s e j v).2 := ite_eq_left rfl

@[simp] theorem notes_idle (idle : S ≠ T.speaker e) : (T.observe s e j r).notes S v = s.notes S v := ite_eq_right idle

/-! ## The advice stays -/

@[simp] theorem view_U : (T.view ω e j).table.U = T.U := by
  induction e, j using T.along_steps with
  | start => rw [view_start]; rfl
  | epoch e ih => rwa [view_epoch]
  | step e j ih => simpa [view_step, observe]

@[simp] theorem view_Z : (T.view ω e j).table.Z = T.start.table.Z := by
  induction e, j using T.along_steps with
  | start => rw [view_start]
  | epoch e ih => rwa [view_epoch]
  | step e j ih => simpa [view_step, observe]

/-! ## Few labels are seen -/

theorem card_seen_view_le (few : T.AtMost n) (ω : Bool → Cn × W.Config) (e j : ℕ) (S : Bool) :
    #((T.view ω e j).notes S (ω S)).seen ≤ 2 * T.spent n e j := by
  induction e, j using T.along_steps with
  | start => simp [view_start, start]
  | epoch e ih => rwa [view_epoch, spent_epoch]
  | step e j ih =>
    rw [view_step, spent_step]
    obtain rfl | idle := eq_or_ne S (T.speaker e)
    · rw [notes_speaker]
      exact (card_seen_idealRun (atMost_algorithm few _)).trans (by omega)
    · rw [notes_idle idle]
      omega

theorem card_seen_le (T : Attack W Cn M) (few : T.AtMost n) (ω : Bool → Cn × W.Config) (S : Bool) :
    #(T.finalNotes ω S).seen ≤ 2 * T.totalQueries n := card_seen_view_le few ω T.count 0 S

/-! ## The rest of the tapes has not been looked at -/

/-- Other tapes with the same values at the places that were read give the same view and the same notes. -/
theorem view_congr (coins : ∀ S, (ω' S).1 = (ω S).1)
    (tapes : ∀ S place, Reads ((T.view ω e j).notes S (ω S)) place → (ω' S).2 place = (ω S).2 place) :
    T.view ω' e j = T.view ω e j ∧ ∀ S, (T.view ω e j).notes S (ω' S) = (T.view ω e j).notes S (ω S) := by
  induction e, j using T.along_steps with
  | start => simp [view_start, start]
  | epoch e ih =>
    simp only [view_epoch] at tapes ⊢
    exact ih tapes
  | step e j ih =>
    simp only [view_step] at tapes ⊢
    generalize T.view ω e j = s at tapes ih
    obtain ⟨same_view, same_notes⟩ := ih fun S place read => tapes S place <| by
      obtain rfl | idle := eq_or_ne S (T.speaker e)
      · rw [notes_speaker]
        exact reads_idealRun read
      · rwa [notes_idle idle]
    have same_step : T.idealStep s e j (ω' (T.speaker e)) = T.idealStep s e j (ω (T.speaker e)) := by
      rw [idealStep, coins, same_notes]
      exact idealRun_congr fun place read => tapes _ place (by rwa [notes_speaker])
    refine ⟨by rw [same_view, next, same_step], fun S => ?_⟩
    obtain rfl | idle := eq_or_ne S (T.speaker e) <;> simp [*]

theorem finalNotes_congr (T : Attack W Cn M) {y : W.Config}
    (tapes : ∀ S place, Reads (T.finalNotes ω S) place → y place = (ω S).2 place) (S : Bool) :
    T.finalNotes (fun S => ((ω S).1, y)) S = T.finalNotes ω S := by
  obtain ⟨same_view, same_notes⟩ := view_congr (ω := ω) (ω' := fun S => ((ω S).1, y)) (fun _ => rfl) tapes
  rw [finalNotes, finalView, same_view]
  exact same_notes S

end Attack
end WalkingOut.Oracle.Ideal
