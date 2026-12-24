import MappingClasses.Periodic.Counting.Centres
import MappingClasses.Periodic.Invariance
import MappingClasses.Periodic.Realization
import MappingClasses.Cover.Turns
import MappingClasses.Leaf.Turning

/-!
# Computing Nielsen's invariants (Lemma 7.4)

By (6.2) a periodic class has small order, so the order is found by trying the powers. The paper then cuts the surface
until the class permutes polygons. We do not cut at all. The centres of each power are counted by a Lefschetz formula
(`Counting/Centres`), and the angle at a puncture is found from a high power, as in Lemma 7.5.
-/

noncomputable section

namespace MappingClasses

open Complexity Equiv Triangulation

open Classical in
/-- The least positive number with the property `p`, if there is one up to `N`. -/
private def firstPositive (p : ℕ → Prop) (N : ℕ) : ℕ := (List.range N).findIdx (fun i => p (i + 1)) + 1

private theorem firstPositive_eq {p : ℕ → Prop} {n N : ℕ} (h : IsLeast {n | 0 < n ∧ p n} n) (le : n ≤ N) :
    firstPositive p N = n := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h.1.1.ne'
  refine congrArg Nat.succ ((List.findIdx_eq (by simpa using le)).2 ⟨by simpa using h.1.2, fun j lt => ?_⟩)
  simpa using fun holds => (h.2 ⟨j.succ_pos, holds⟩).not_gt (Nat.succ_lt_succ lt)

/-- One can decide in polynomial time whether a class is periodic. -/
theorem canFind_isPeriodic : CanFind (fun ((T, g) : Triangulation × Lift) => IsLift T T g.1)
    fun (T, g) (b : Bool) => b ↔ T.IsPeriodic g.1 := by
  classical
  refine ⟨fun (T, g) => ∃ n < T.size + 1, 0 < n ∧ (T.power g n).1 ∈ T.deck, by polytime, fun (T, g) hg => ?_⟩
  simp only [decide_eq_true_eq, hg.power_eq]
  exact ⟨fun ⟨n, _, h⟩ => ⟨n, h⟩, fun h => ⟨_, Nat.lt_succ_of_le (h.order_le hg), h.isLeast_order.1⟩⟩

/-- The order of a periodic class can be computed. -/
theorem canFind_order : CanFind (fun ((T, g) : Triangulation × Lift) => IsLift T T g.1 ∧ T.IsPeriodic g.1)
    fun (T, g) (n : ℕ) => n = T.order g.1 := by
  refine ⟨fun (T, g) => firstPositive (fun n => (T.power g n).1 ∈ T.deck) T.size, by polytime, fun (T, g) ⟨hg, h⟩ => ?_⟩
  simp only [hg.power_eq]
  exact firstPositive_eq h.isLeast_order (h.order_le hg)

open Classical in
/-- The number of centres of a periodic class, as it is computed. -/
private def countCentres (T : Triangulation) (h : Lift) : ℕ :=
  if h.1 ∈ T.deck then 0
  else (Lefschetz.lefschetzSum T h (canFind_order.run (T, h)) (6 * canFind_order.run (T, h) - 1)).toNat / 2

private theorem countCentres_eq {T : Triangulation} {g : Lift} (hg : IsLift T T g.1) (periodic : T.IsPeriodic g.1)
    (j : ℕ) : countCentres T (g ^ j) = T.centres g.1 j := by
  have power : T.IsPeriodic (g.1 ^ j) := periodic.imp fun n h => ⟨h.1, pow_right_comm g.1 n j ▸ pow_mem h.2 j⟩
  have order : canFind_order.run (T, g ^ j) = T.order (g.1 ^ j) := canFind_order.spec (T, g ^ j) ⟨hg.pow j, power⟩
  unfold countCentres
  split_ifs with trivial
  · exact (centres_eq_zero trivial).symm
  have := power.order_pos
  rw [order, Lefschetz.lefschetzSum_eq (h := g ^ j) (hg.pow j) (by omega) power.pow_order_mem trivial,
    Subgroup.coe_pow, ← Lefschetz.centres_eq_fixedPoints (hg.pow j) power trivial]
  omega

/-- **Lemma 7.4.** The invariants of a periodic class can be computed in polynomial time. -/
theorem canFind_invariants : CanFind (fun ((T, g) : Triangulation × Lift) => IsLift T T g.1 ∧ T.IsPeriodic g.1)
    fun (T, g) (I : ℕ × List (Binary ℕ)) => I = Prod.map id (List.map Binary.mk) (T.invariants g.1) := by
  refine ⟨fun (T, g) => (T.size, (List.range (canFind_order.run (T, g))).map fun j => ⟨countCentres T (T.power g j)⟩),
    by unfold countCentres; polytime, fun (T, g) ⟨hg, h⟩ => ?_⟩
  have order : canFind_order.run (T, g) = T.order g.1 := canFind_order.spec (T, g) ⟨hg, h⟩
  simp [order, hg.power_eq, countCentres_eq hg h, invariants]

/-- **Lemma 7.4, continued.** So can the rotation type of a puncture, even if the class is not periodic. -/
theorem canFind_rotationType : CanFind (fun ((T, g, _) : Triangulation × Lift × Cusp) => IsLift T T g.1)
    fun (T, g, x) (t : ℕ × Binary ℚ) => (t.1, t.2.val) = T.rotationType g.1 x := by
  refine ⟨fun (T, g, x) =>
    let j := firstPositive (fun n => T.puncture ((T.power g n).1 x) = T.puncture x) T.size
    let θ := canFind_turning.run (T, T.carryCusp ((T.power g j).1 x) x * T.power g j, x)
    (j, ⟨θ.val - ⌊θ.val⌋⟩), by polytime, fun (T, g, x) hg => ?_⟩
  classical
  obtain ⟨n, pos, le, back⟩ := hg.exists_pow_fixes x
  have ex : ∃ n, 0 < n ∧ T.puncture ((g.1 ^ n) x) = T.puncture x := ⟨n, pos, puncture_eq_iff.2 back⟩
  have least : IsLeast {n | 0 < n ∧ T.puncture ((g.1 ^ n) x) = T.puncture x} (Nat.find ex) := Nat.isLeast_find ex
  simp only [hg.power_eq, Subgroup.coe_pow, firstPositive_eq least ((least.2 ⟨pos, puncture_eq_iff.2 back⟩).trans le)]
  generalize Nat.find ex = j at least
  have hδ := T.carryCusp_mem ((g.1 ^ j) x) x
  have lift := (hg.pow j).deck_mul hδ
  have turns := canFind_turning.spec (T, T.carryCusp ((g.1 ^ j) x) x * g ^ j, x) ⟨lift, carryCusp_apply least.1.2⟩
  generalize canFind_turning.run _ = θ at turns
  refine (HasRotationType.rotationType_eq ⟨least, Int.fract_nonneg θ.val, Int.fract_lt_one θ.val, _,
    mul_mem (zpow_mem (T.loop_mem x) (-⌊θ.val⌋)) hδ, ?_⟩ hg).symm
  simpa only [mul_assoc, Int.fract, Int.cast_neg, sub_eq_add_neg, Subgroup.coe_mul, Subgroup.coe_pow] using
    Turns.loop_mul turns lift (-⌊θ.val⌋)

end MappingClasses
