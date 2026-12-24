import Extraction.WorkFactor
/-! From a level for the repeated finder to the work factor that the ledger theorem asks of it. -/
open Finset BigOperators Classical MeasureTheory Filter
namespace TapeTheorems.MainLine
variable {S : Sys} (M : MainLine S)

/-- The time of a finder that makes f runs of time T, on infinite tapes. -/
noncomputable def steps (T : ℕ) (f : M.Run → M.Tapes → ℝ) (ω : M.Point) : ℕ :=
  T * max 1 ⌊(liminf (fun n => ENNReal.ofReal (f (ω none) (M.cut n ω))) atTop).toReal⌋₊
theorem work_of_level (A : M.Run → M.Tapes → Prop) (f : M.Run → M.Tapes → ℝ) (f1 : ∀ H tp, 1 ≤ f H tp) (fin : M.MeanU f ≠ ⊤)
    (T L : ℕ) (T1 : 1 ≤ T) (level : (Law.uniform (Fin (L + 1))).E (fun n =>
      1 - (1 - succ M.PP (· ∈ M.Ev A) (M.steps T f) (L + 1) (L - n)) *
        (1 - succ M.PP (· ∈ M.Ev A) (M.steps T f) (L + 1) n)) ≤ 1 / 2) :
    M.PP.real (M.Ev A) ≤ T * (M.MeanU f).toReal / ((L + 1) / √2) := by
  have f0 : ∀ H tp, 0 ≤ f H tp := fun H tp => zero_le_one.trans (f1 H tp)
  have ml : Measurable fun ω : M.Point => liminf (fun n => ENNReal.ofReal (f (ω none) (M.cut n ω))) atTop :=
    Measurable.liminf fun n => (M.lint n f0).1
  have mA : Measurable fun ω : M.Point => ω ∈ M.Ev A := by
    simp only [Ev, Set.mem_setOf_eq, eventually_atTop]
    refine Measurable.exists fun N => Measurable.forall fun n => measurable_const.imp ?_
    exact (Measurable.of_discrete (f := fun x : M.Run × (M.Fork → Fin n → M.Run) =>
      A x.1 fun s => List.ofFn (x.2 s))).comp (M.proj_meas n)
  have mt : Measurable (M.steps T f) :=
    (Measurable.of_discrete (f := fun k : ℕ => T * max 1 k)).comp (Nat.measurable_floor.comp ml.ennreal_toReal)
  refine (le_div_iff₀ (by positivity)).mpr ((level_general M.PP _ _ mA mt
    (fun _ => Nat.mul_pos T1 (lt_max_of_lt_left one_pos)) _ (by positivity) ?_).2 L level)
  rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_toReal fin, ENNReal.ofReal_natCast, MeanU, ← lintegral_const_mul _ ml]
  refine lintegral_mono fun ω => ?_
  simp only [steps, Nat.cast_mul]
  refine mul_le_mul_right ?_ _
  rcases max_cases 1 ⌊(liminf (fun n => ENNReal.ofReal (f (ω none) (M.cut n ω))) atTop).toReal⌋₊ with h | h <;> rw [h.1]
  · exact Nat.cast_one.trans_le (le_liminf_of_le (h := .of_forall fun n => ENNReal.one_le_ofReal.mpr (f1 _ _)))
  · rw [← ENNReal.ofReal_natCast]
    exact (ENNReal.ofReal_le_ofReal (Nat.floor_le ENNReal.toReal_nonneg)).trans ENNReal.ofReal_toReal_le
end TapeTheorems.MainLine
