import MappingClasses.Closed.Periodic.Cut.Count
import MappingClasses.Closed.Periodic.Cut.System
import MappingClasses.Closed.Periodic.Periodicity
import MappingClasses.Closed.Pieces.Dissect
import MappingClasses.Periodic.Algorithm

/-!
# The invariants of a reducible periodic class

This is the first case of Proposition 8.15, in which some curve crosses none of its images. We draw its orbit
(`Cut/System`), cut along it, restrict each power of the class to the pieces, and count their centres by Lemma 7.4. A
curve that is reversed has two more centres on it, and there are no others (`Cut/Count`).
-/

noncomputable section

namespace MappingClasses

open Complexity Equiv Triangulation Lines

/-- The number of centres of a periodic class that has been cut into pieces: those of the pieces that stay in place, and
two for each curve whose sides are exchanged. -/
private def centresOf (D : Dissection) : ℕ :=
  (∑ i, if D.next i = i then ((canFind_invariants.run (D.piece i, D.map i)).2.getD 1 ⟨0⟩).val else 0) +
    ∑ x, if x < D.opp x ∧ D.act x = D.opp x then 2 else 0

/-- Entry `1` of the invariants counts the centres of the class. Only the identity lacks this entry, and it has none. -/
private theorem getD_invariants {T : Triangulation} {g : Perm Cusp} (periodic : T.IsPeriodic g) :
    (T.invariants g).2.getD 1 0 = T.centres g 1 := by
  by_cases long : 1 < T.order g
  · simp [invariants, long]
  have one : T.order g = 1 := by have := periodic.order_pos; omega
  have none : T.rotationLifts g 1 = ∅ := Set.eq_empty_of_forall_notMem fun ψ ⟨same, n, r⟩ => r.ne_one <|
    T.eq_one_of_pow_eq_one (by simpa [one] using mul_mem same periodic.pow_order_mem)
      (Nat.zero_lt_of_lt r.two_le) r.pow_eq_one
  simp [invariants, one, centres_eq_ncard, none]

/-- Given a periodic class, its order, and a curve that crosses none of its images, one can find the invariants. -/
theorem canFind_closedInvariants_of_reduces : CanFind
    (fun ((T, f, q, a) : Triangulation × Lift × ℕ × Chord) => T.IsClosed ∧ IsLift T T f.1 ∧ T.ClosedPeriodic f.1 ∧
      q = T.closedOrder f.1 ∧ T.IsArc a ∧ T.Reduces f.1 (T.point a))
    fun (T, f, _, _) (I : ℕ × List (Binary ℕ)) => I = Prod.map id (List.map Binary.mk) (T.closedInvariants f.1) := by
  refine ⟨fun (T, f, q, a) => (T.size, (List.range q).map fun j =>
    ⟨centresOf (canFind_closedDissects.run (T, T.power f j, a, canFind_orbitSystem.run (T, f, q, a)))⟩),
    by polytime, ?_⟩
  rintro ⟨T, f, q, a⟩ ⟨closed, hf, periodic, order, ha, reduces⟩
  have period : HasPeriod T f.1 q := order ▸ periodic.hasPeriod hf
  obtain ⟨system, beside, lines⟩ := canFind_orbitSystem.spec (T, f, q, a) ⟨closed, period, ha, reduces⟩
  simp only [closedInvariants, ← order, hf.power_eq, Prod.map_apply, List.map_map]
  generalize canFind_orbitSystem.run _ = L at system beside lines
  refine congrArg _ (List.map_congr_left fun j _ => congrArg Binary.mk ?_)
  have invariant (x) : T.act (f.1 ^ j) x ∈ T.axis '' T.curves L ↔ x ∈ T.axis '' T.curves L := by
    rw [lines, act_pow hf, apply_mem_lines (pow_mem_extended j)]
  have power : HasPeriod T (f.1 ^ j) q :=
    ⟨hf.pow j, period.pos, by rw [act_pow hf, pow_right_comm]; exact pow_mem period.mem j⟩
  obtain ⟨dissects, -⟩ := canFind_closedDissects.spec (T, f ^ j, a, L) ⟨closed, hf.pow j, ha, system, beside, invariant⟩
  generalize canFind_closedDissects.run _ = D at dissects
  rw [show T.closedCentres f.1 j = T.closedCentres (f ^ j).1 1 by simp [closedCentres, rotations, act_pow hf],
    dissects.closedCentres_eq power invariant, centresOf]
  refine congrArg (· + _) (Finset.sum_congr rfl fun i _ => ite_congr rfl (fun fixed => ?_) fun _ => rfl)
  have periodic := dissects.isPeriodic power fixed
  have found : canFind_invariants.run _ = _ :=
    canFind_invariants.spec (D.piece i, D.map i) ⟨by simpa only [fixed] using dissects.valid.isLift i, periodic⟩
  simp [found, ← getD_invariants periodic]

end MappingClasses
