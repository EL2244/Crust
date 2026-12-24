import SatTimeSpace.Statements
import SatTimeSpace.Models.SimulatedByRAM
/-!
# The RAM with logarithmic cost

Its programs are those of the RAM, and it charges more for them, so the lower bound carries over. It
does not charge much more: time T and space s become time O(T s) and space s².
-/
namespace SatTimeSpace
open Function

namespace RAM
variable {P : List Instruction} {x : List Bool} {C : Config} {s t : ℕ}

/-! ## The two measures of space -/

theorem finite_support (P : List Instruction) (x : List Bool) (t : ℕ) :
    (support (run P x 0 t).reg).Finite := by
  induction t with
  | zero => simp [run, Config.initial]
  | succ t ih =>
    rw [run]
    generalize run P x 0 t = C at *
    have put (dst v) : (support (C.put dst v).reg).Finite := by
      rw [Config.put, support_update_eq_ite]
      split
      exacts [ih.subset fun _ mem => mem.1, ih.insert _]
    rcases P[C.pc]? with _ | i
    · exact ih
    · cases i
      case halt | jumpIfZero => exact ih
      all_goals exact put _ _

theorem Config.finsum_size (finite : (support C.reg).Finite) :
    ∑ᶠ r, (C.reg r).size = ∑ r ∈ finite.toFinset, (C.reg r).size :=
  finsum_eq_sum_of_support_subset _ fun r => by simp [Nat.size_eq_zero]

/-- Every nonzero register holds at least one of the bits, and none holds more than all. -/
theorem Config.inSpace_of_bits (finite : (support C.reg).Finite) (few : ∑ᶠ r, (C.reg r).size ≤ s) :
    C.InSpace s := by
  rw [finsum_size finite] at few
  refine ⟨?_, fun r => ?_⟩
  · rw [finite.encard_eq_coe_toFinset_card, Nat.cast_le, Finset.card_eq_sum_ones]
    exact few.trans' <| Finset.sum_le_sum fun r mem =>
      Nat.size_pos.2 (Nat.pos_of_ne_zero (finite.mem_toFinset.1 mem))
  · by_cases zero : C.reg r = 0
    · simp [zero]
    · exact Nat.size_le.1 <| few.trans' <|
        Finset.single_le_sum (f := fun r => (C.reg r).size) (by simp) (finite.mem_toFinset.2 zero)

theorem Config.InSpace.bits_le (h : C.InSpace s) : ∑ᶠ r, (C.reg r).size ≤ s * s := by
  obtain ⟨finite, few⟩ := Set.encard_le_coe_iff_finite_ncard_le.1 h.1
  rw [Set.ncard_eq_toFinset_card _ finite] at few
  rw [finsum_size finite]
  exact (Finset.sum_le_card_nsmul _ _ s fun r _ => Nat.size_le.2 (h.2 r)).trans
    (Nat.mul_le_mul_right s few)

/-! ## The cost of a step -/

/-- There are at most three operands. An address is the content of a register, or a number of `k` bits
in the program. -/
theorem logCost_le {k : ℕ} (named : ∀ a ∈ P.flatMap Instruction.operands, a.code.2.size ≤ k)
    (old : (run P x 0 t).InSpace s) (new : (run P x 0 (t + 1)).InSpace s) :
    logCost P x t ≤ 1 + 3 * (k + 3 * s) := by
  refine Nat.add_le_add_left ?_ 1
  cases found : P[(run P x 0 t).pc]? with
  | none => exact Nat.zero_le _
  | some i =>
    refine (List.sum_le_length_nsmul _ (k + 3 * s) ?_).trans
      (Nat.mul_le_mul_right _ (by cases i <;> simp [Instruction.operands]))
    simp only [List.forall_mem_map]
    intro a mem
    have address : ((run P x 0 t).addr a).size ≤ k + s := by
      cases a with
      | direct r =>
        exact le_add_right (named _ (List.mem_flatMap_of_mem (List.mem_of_getElem? found) mem))
      | indirect r => exact le_add_left (Nat.size_le.2 (old.2 r))
    have := Nat.size_le.2 (old.2 ((run P x 0 t).addr a))
    have := Nat.size_le.2 (new.2 ((run P x 0 t).addr a))
    omega

end RAM

/-! ## The two models -/

namespace logCostRAM
open RAM

theorem simulatedByRAM : logCostRAM.SimulatedByRAM := by
  refine .of_answers fun (P : List Instruction) => ⟨P, ?_⟩
  rintro x b T s ⟨steps, halts, cost, space⟩
  have fewer : steps ≤ T := le_trans
    (by simpa using (Finset.range steps).card_nsmul_le_sum (logCost P x) 1 fun _ _ => le_self_add) cost
  exact answers_mono ⟨halts, fun t ht => Config.inSpace_of_bits (finite_support P x t) (space t ht)⟩
    fewer le_rfl

/-- The model is not too weak: it does whatever the RAM does, at the price of a factor O(s). -/
theorem answers_of_ram (P : List Instruction) : ∃ κ, ∀ x b T s,
    RAM.Answers P x b T s → logCostRAM.Answers P x b (T * (9 * s + κ)) (s * s) := by
  obtain ⟨k, named⟩ := ((P.flatMap Instruction.operands).finite_toSet.image (·.code.2.size)).bddAbove
  refine ⟨3 * k + 1, fun x b T s ⟨halts, space⟩ => ⟨T, halts, ?_, fun t ht => (space t ht).bits_le⟩⟩
  refine (Finset.sum_le_card_nsmul _ _ (9 * s + (3 * k + 1)) fun t mem => ?_).trans (by simp)
  rw [Finset.mem_range] at mem
  have := logCost_le (fun a mem => named ⟨a, mem, rfl⟩) (space t mem.le) (space (t + 1) mem)
  omega

end logCostRAM

theorem log_cost_is_comparable : LogCostIsComparable :=
  ⟨logCostRAM.simulatedByRAM, logCostRAM.answers_of_ram⟩

end SatTimeSpace
