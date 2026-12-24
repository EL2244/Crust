import MappingClasses.Closed.Periodic.Order
import MappingClasses.Closed.Words.Homotopy

/-!
# Recognizing a periodic class

This is the first step in the proof of Theorem 4.1(a). The order of a periodic class is small (Fact 8.1(b)), so we test
all small powers for triviality (Lemma 8.5(a)).
-/

noncomputable section

namespace MappingClasses

open Complexity Equiv

theorem Triangulation.ClosedPeriodic.isLeast_closedOrder {T : Triangulation} {f : Perm Cusp} (h : T.ClosedPeriodic f) :
    IsLeast {n | 0 < n ∧ T.act f ^ n ∈ T.pi} (T.closedOrder f) :=
  isLeast_orderMod h

theorem Triangulation.ClosedPeriodic.hasPeriod {T : Triangulation} {f : Perm Cusp} (h : T.ClosedPeriodic f)
    (hf : IsLift T T f) : Lines.HasPeriod T f (T.closedOrder f) :=
  ⟨hf, h.isLeast_closedOrder.1.1, h.isLeast_closedOrder.1.2⟩

/-- One can find the order of a class of a closed surface. The answer `0` stands for an infinite order. -/
theorem canFind_closedOrder : CanFind (fun ((T, f) : Triangulation × Lift) => T.IsClosed ∧ IsLift T T f.1)
    fun (T, f) (q : ℕ) => (0 < q ↔ T.ClosedPeriodic f.1) ∧ (T.ClosedPeriodic f.1 → q = T.closedOrder f.1) := by
  refine ⟨fun (T, f) =>
      ((List.range (7 * T.size + 1)).find? fun n => 0 < n && canFind_mem_pi.run (T, T.power f n)).getD 0,
    by polytime, fun (T, f) ⟨closed, lift⟩ => ?_⟩
  have test (n : ℕ) : (0 < n && canFind_mem_pi.run (T, T.power f n)) ↔ 0 < n ∧ T.act f.1 ^ n ∈ T.pi := by
    have := canFind_mem_pi.spec (T, f ^ n) ⟨closed, lift.pow n⟩
    simp_all [lift.power_eq, Triangulation.act_pow lift]
  dsimp only
  cases h : List.find? _ (List.range _) with
  | none =>
    have : ¬ T.ClosedPeriodic f.1 := fun periodic => List.find?_eq_none.1 h _
      (List.mem_range.2 (Nat.lt_succ_of_le (periodic.closedOrder_le lift))) ((test _).2 periodic.isLeast_closedOrder.1)
    simp [this]
  | some n =>
    obtain ⟨found, -, first⟩ := List.find?_range_eq_some.1 h
    have found := (test n).1 found
    refine ⟨iff_of_true found.1 ⟨n, found⟩, fun periodic =>
      le_antisymm (not_lt.1 fun lt => ?_) (periodic.isLeast_closedOrder.2 found)⟩
    simpa [(test _).2 periodic.isLeast_closedOrder.1] using first _ lt

/-- One can decide whether a class of a closed surface is periodic. -/
theorem canFind_closedPeriodic : CanFind (fun ((T, f) : Triangulation × Lift) => T.IsClosed ∧ IsLift T T f.1)
    fun (T, f) (b : Bool) => b ↔ T.ClosedPeriodic f.1 :=
  ⟨fun a => 0 < canFind_closedOrder.run a, by polytime, fun a h =>
    decide_eq_true_iff.trans (canFind_closedOrder.spec a h).1⟩

end MappingClasses
