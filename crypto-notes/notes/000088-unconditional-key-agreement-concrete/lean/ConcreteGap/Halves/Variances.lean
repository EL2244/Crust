import ConcreteGap.Halves.Revealed
import ConcreteGap.Halves.BoxShapes

/-!
# The variances

We add up the contributions of the boxes: for the difference between the halves, for the part of one stage that depends on
its interval, and for that of a pair of stages.
-/

noncomputable section
namespace ConcreteGap.BoxGraph
open Finset Classical

variable {V E : Type} [Fintype V] (G : BoxGraph V E)

/-- A graph of boxes in which at most `s` inputs are redundant, and few links are lacking. -/
structure Tidy (s : ℝ) : Prop where
  valid : G.Valid
  redundant : G.after G.redundancy 0 ≤ s
  lacking : G.after G.defect 0 ≤ s / 2

/-- The variance for one stage, with the interval from `a` to `b`. The next interval ends at `d`. -/
def stageSpread (s : ℝ) (a b d : ℕ) : ℝ :=
  1.875 * G.after G.inDegree b + 0.445 * (G.after G.gates a - G.after G.gates b + (G.after G.bulk a - G.after G.bulk b)) +
    8.3 * G.unread d + 3 * s

/-- The variance for this stage together with the next. -/
def pairSpread (s : ℝ) (a b d : ℕ) : ℝ :=
  1.575 * G.after G.inDegree b + 2 * G.after G.inDegree d + 0.445 * (G.after G.gates a - G.after G.gates b) +
    1.08 * (G.after G.bulk a - G.after G.bulk d) + 8.3 * G.unread d + 3 * s

theorem sum_flow (τ : ℕ) : ∑ v, G.flow τ v = 0 := by simpa using G.sum_flow_mul τ fun _ => 1

variable {G} {s : ℝ}

section OneBox
omit [Fintype V]

theorem isLate_le_one (τ : ℕ) (v : V) : G.isLate τ v ≤ 1 := by grind [isLate]

theorem isLate_anti {σ τ : ℕ} (h : σ ≤ τ) (v : V) : G.isLate τ v ≤ G.isLate σ v := by grind [isLate]

theorem flow_eq (τ : ℕ) (v : V) : G.flow τ v = G.outTo (G.late τ) v - G.isLate τ v * G.inDegree v := by
  simp [flow, inTo_late, isLate]

theorem maxMisfits_eq (τ : ℕ) (v : V) :
    BoxShape.misfits (G.inDegree v) (G.isLate τ v) (G.outTo (G.late τ) v) = G.maxMisfits τ v := by
  simp [maxMisfits, BoxShape.misfits, inTo_late, isLate]

theorem bulk_eq (v : V) : BoxShape.bulk (G.inDegree v) (G.inputs v) = G.bulk v := rfl

/-- Every box has one of the listed shapes. -/
theorem Valid.shape (valid : G.Valid) (v : V) : G.inDegree v ≤ 2 ∧ G.outDegree v ≤ 3 - G.inDegree v ∧ G.inputs v ≤ 20 ∧
    (G.inputs v + G.inDegree v = 0 → G.outDegree v = 0) ∧ G.inputs v + G.inDegree v - 1 = G.gates v ∧
      BoxShape.defect (G.inDegree v) (G.outDegree v) (G.inputs v) = G.defect v := by
  have := valid.isBox v
  unfold IsBox BoxShape.defect defect at *
  split_ifs <;> omega

theorem Valid.le_outTo (valid : G.Valid) (τ : ℕ) (v : V) : G.isLate τ v * G.outDegree v ≤ G.outTo (G.late τ) v := by
  by_cases h : τ ≤ G.time v <;> simp [isLate, h, valid.outTo_late]

theorem Valid.lateWeight_eq (valid : G.Valid) (a b d : ℕ) (v : V) :
    BoxShape.weight (G.inDegree v) (G.inputs v) (G.isLate a v) (G.isLate b v) (G.isLate d v) (G.outTo (G.late b) v) =
      G.lateWeight a b d v := by
  rw [BoxShape.weight, (valid.shape v).2.2.2.2.1, bulk_eq, lateWeight, flow_eq]
  push_cast
  rfl

theorem Valid.gates_sq_le (valid : G.Valid) (v : V) : (G.gates v : ℝ) ^ 2 ≤ G.gates v + G.bulk v := by
  obtain ⟨hi, -, ha, -, gates, -⟩ := valid.shape v
  have := BoxShape.gates_sq_le _ hi _ ha
  rw [gates, bulk_eq] at this
  exact_mod_cast this

end OneBox

/-- The variance of the difference between the hidden bits of the halves. -/
theorem Tidy.imbalance_variance_le (tidy : G.Tidy s) {ρ : ℝ} (hρ : 1 / 2 ≤ ρ ∧ ρ ≤ 1) :
    ∑ v, (ρ * G.inputs v - G.flow 0 v / 2) ^ 2 ≤ G.after G.gates 0 / 2 + 5 / 2 * G.after G.inputs 0 + 31 * s := by
  -- The left side is convex in `ρ`, so we check the two ends.
  have table : ∀ i ≤ 2, ∀ o ≤ 3 - i, ∀ a ≤ 20, (a + i = 0 → o = 0) → ∀ ρ ∈ [(1 / 2 : ℚ), 1],
      (ρ * (a : ℕ) - ((o : ℕ) - (i : ℕ)) / 2) ^ 2 ≤
        ((a + i - 1 : ℕ) - a) / 2 + BoxShape.bulk i a + 22 * BoxShape.defect i o a + (o - i) / 4 := by decide +kernel
  have each (v) : (ρ * G.inputs v - G.flow 0 v / 2) ^ 2 ≤
      G.gates v / 2 + 5 / 2 * G.inputs v + 20 * G.redundancy v + 22 * G.defect v + G.flow 0 v / 4 := by
    obtain ⟨hi, ho, ha, empty, gates, defect⟩ := tidy.valid.shape v
    have ends := table _ hi _ ho _ ha empty
    simp only [List.forall_mem_cons, gates, defect, bulk_eq, bulk, ← Rat.cast_le (K := ℝ)] at ends
    push_cast at ends
    rw [tidy.valid.flow_zero]
    linarith [mul_le_mul_of_nonneg_left ends.1 (sub_nonneg.2 hρ.2), mul_le_mul_of_nonneg_left ends.2.1 (sub_nonneg.2 hρ.1),
      mul_nonneg (mul_nonneg (sub_nonneg.2 hρ.1) (sub_nonneg.2 hρ.2)) (sq_nonneg (G.inputs v : ℝ))]
  have total := sum_le_sum fun v (_ : v ∈ univ) => each v
  simp only [sum_add_distrib, ← mul_sum, ← sum_div, ← G.after_zero, G.sum_flow] at total
  linarith [tidy.redundant, tidy.lacking]

/-- The variance of the difference between their inputs. -/
theorem Tidy.inputs_variance_le (tidy : G.Tidy s) : ∑ v, (G.inputs v : ℝ) ^ 2 ≤ 4 * G.after G.inputs 0 + 31 * s := by
  have table : ∀ a ≤ 20, ∀ c ≤ 4, a ^ 2 ≤ 4 * a + 31 * (a - c) := by decide +kernel
  have each (v) : (G.inputs v : ℝ) ^ 2 ≤ 4 * G.inputs v + 31 * G.redundancy v := by
    exact_mod_cast table _ (tidy.valid.shape v).2.2.1 (G.capacity v) (by grind [capacity])
  have total := sum_le_sum fun v (_ : v ∈ univ) => each v
  simp only [sum_add_distrib, ← mul_sum, ← G.after_zero] at total
  linarith [tidy.redundant]

/-- The variance for one stage. -/
theorem Tidy.stage_variance_le (tidy : G.Tidy s) {a b d : ℕ} (hab : a ≤ b) (hbd : b ≤ d) :
    (∑ v, ((G.maxMisfits b v : ℝ) ^ 2 + (G.maxMisfits b v + 2 * |G.lateWeight a b d v|) ^ 2)) / 4 ≤ G.stageSpread s a b d := by
  have each (v) : ((G.maxMisfits b v : ℝ) ^ 2 + (G.maxMisfits b v + 2 * |G.lateWeight a b d v|) ^ 2) / 4 ≤
      2.5 * G.flow b v + 1.875 * (G.isLate b v * G.inDegree v) +
        0.445 * (G.isLate a v * G.gates v - G.isLate b v * G.gates v + (G.isLate a v * G.bulk v - G.isLate b v * G.bulk v)) +
        8.3 * (G.isLate d v * G.inputs v + 0.07 * (G.isLate d v * G.bulk v)) + 6 * G.defect v := by
    obtain ⟨hi, ho, ha, empty, gates, defect⟩ := tidy.valid.shape v
    have table := BoxShape.variance_stage_le _ hi _ ho _ (G.isLate_le_one a v) _ (isLate_anti hab v) _ (isLate_anti hbd v)
      _ (G.outTo_le _ v) (tidy.valid.le_outTo b v) _ ha empty
    rw [gates, defect, bulk_eq, maxMisfits_eq, BoxShape.variance, ← Rat.cast_le (K := ℝ)] at table
    push_cast [tidy.valid.lateWeight_eq] at table
    linarith [G.flow_eq b v]
  rw [sum_div]
  refine (sum_le_sum fun v _ => each v).trans ?_
  simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_isLate_mul, sum_flow, ← G.after_zero, stageSpread, unread]
  linarith [tidy.lacking]

/-- The variance for a pair of stages. -/
theorem Tidy.pair_variance_le (tidy : G.Tidy s) {a b d e : ℕ} (hab : a ≤ b) (hbd : b ≤ d) (hde : d ≤ e) :
    (∑ v, ((15 / 16 * G.maxMisfits d v + G.maxMisfits b v : ℝ) ^ 2 + (15 / 16 * G.maxMisfits d v + G.maxMisfits b v +
      2 * |15 / 16 * G.lateWeight b d e v - G.lateWeight a b d v|) ^ 2)) / 4 ≤ G.pairSpread s a b d := by
  have each (v) : ((15 / 16 * G.maxMisfits d v + G.maxMisfits b v : ℝ) ^ 2 + (15 / 16 * G.maxMisfits d v + G.maxMisfits b v +
      2 * |15 / 16 * G.lateWeight b d e v - G.lateWeight a b d v|) ^ 2) / 4 ≤
      2.67 * G.flow d v + 2.5 * G.flow b v + 2 * (G.isLate d v * G.inDegree v) + 1.575 * (G.isLate b v * G.inDegree v) +
        0.445 * (G.isLate a v * G.gates v - G.isLate b v * G.gates v) +
        1.08 * (G.isLate a v * G.bulk v - G.isLate d v * G.bulk v) +
        8.3 * (G.isLate d v * G.inputs v + 0.07 * (G.isLate d v * G.bulk v)) + 6 * G.defect v := by
    obtain ⟨hi, ho, ha, empty, gates, defect⟩ := tidy.valid.shape v
    have fewer : G.outTo (G.late d) v ≤ G.outTo (G.late b) v :=
      card_le_card (monotone_filter_right _ fun _ _ h => ⟨h.1, hbd.trans h.2⟩)
    have table := BoxShape.variance_pair_le _ hi _ ho _ (G.isLate_le_one a v) _ (isLate_anti hab v) _ (isLate_anti hbd v)
      _ (isLate_anti hde v) _ (G.outTo_le _ v) (tidy.valid.le_outTo b v) _ fewer (tidy.valid.le_outTo d v) _ ha empty
    rw [gates, defect, bulk_eq, maxMisfits_eq, maxMisfits_eq, BoxShape.variance, ← Rat.cast_le (K := ℝ)] at table
    push_cast [tidy.valid.lateWeight_eq] at table
    linarith [G.flow_eq b v, G.flow_eq d v]
  rw [sum_div]
  refine (sum_le_sum fun v _ => each v).trans ?_
  simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_isLate_mul, sum_flow, ← G.after_zero, pairSpread, unread]
  linarith [tidy.lacking]

end ConcreteGap.BoxGraph
