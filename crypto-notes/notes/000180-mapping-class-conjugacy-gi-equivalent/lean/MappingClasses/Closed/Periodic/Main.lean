import MappingClasses.Closed.Periodic.Periodicity
import MappingClasses.Closed.Periodic.Classification
import MappingClasses.Closed.Periodic.SameCentre
import MappingClasses.Closed.Periodic.Reducible
import MappingClasses.Closed.Periodic.FewCrossings
import MappingClasses.Closed.Periodic.Rotations

/-!
# Computing the invariants, and deciding conjugacy

This is Proposition 8.15, and the periodic case of Section 8.5. We find a curve that crosses each of its images at most
three times (`FewCrossings`), and walk along the borders of the regions between its images (`Rotations`). If that
reveals a curve that crosses none of its images, we cut along its orbit (`Reducible`). Otherwise the walks yield a
rotation about every centre. Where the paper recognizes a triangle group, we just count the different centres in this
list (`SameCentre`). By Nielsen's classification, the invariants decide conjugacy (`Classification`).
-/

noncomputable section

namespace MappingClasses

open Complexity Equiv Triangulation
open scoped Classical

namespace Lines

variable {T : Triangulation} [T.IsClosed] {f : Perm Cusp} {q j : ℕ}

/-- The number of different centres of the rotations in a list. It is the number of different rows in the table that
says which two have the same centre. -/
def countCentres (L : List T.mod) : ℕ :=
  (L.map fun φ => L.map fun ψ => canFind_sameCentre.run (T, liftOf φ, liftOf ψ)).toFinset.card

/-- The count is right if the list has a rotation about every centre. -/
theorem countCentres_eq {L : List T.mod} (sound : ∀ φ ∈ L, φ.1 ∈ T.rotations f j)
    (complete : ∀ ψ ∈ T.rotations f j, ∃ φ ∈ L, φ.1 ∈ T.centre ψ) : countCentres L = T.closedCentres f j := by
  let mark (C : Set (Perm T.Circle)) : List Bool := L.map fun ψ => decide (C = T.centre ψ.1)
  have marks (φ : T.mod) (hφ : φ ∈ L) :
      (L.map fun ψ => canFind_sameCentre.run (T, liftOf φ, liftOf ψ)) = mark (T.centre φ.1) :=
    List.map_congr_left fun ψ hψ => Bool.eq_iff_iff.2 <| by
      simpa [centre_eq_centre_iff] using canFind_sameCentre.spec (T, liftOf φ, liftOf ψ)
        ⟨‹_›, isLift_liftOf φ, isLift_liftOf ψ,
          by simpa [mul_assoc] using mul_mem (sound ψ hψ).1 (inv_mem (sound φ hφ).1),
          by simpa using (sound φ hφ).2, by simpa using (sound ψ hψ).2⟩
  have centres : T.centre '' T.rotations f j = (fun φ : T.mod => T.centre φ.1) '' {φ | φ ∈ L} := le_antisymm
    (Set.image_subset_iff.2 fun ψ h => (complete ψ h).imp fun _ k => ⟨k.1, (centre_eq_centre_iff.2 k.2).symm⟩)
    (Set.image_subset_iff.2 fun φ h => ⟨_, sound φ h, rfl⟩)
  rw [countCentres, List.map_congr_left marks, closedCentres, centres, ← Set.ncard_coe_finset,
    ← Set.InjOn.ncard_image (f := mark)]
  · congr 1; ext; simp
  · rintro _ ⟨φ, -, rfl⟩ _ ⟨ψ, hψ, rfl⟩ same
    simpa using List.map_inj_left.1 same ψ hψ

/-- The algorithm of Proposition 8.15, for a class `f` of order `q` and the curve `ℓ` of Lemma 8.14. -/
def findInvariants (T : Triangulation) [T.IsClosed] (f : Lift) (q : ℕ) (ℓ : T.Circle) : ℕ × List (Binary ℕ) :=
  let P := (List.range q).map (classOf T f ^ ·)
  match reducers P q ℓ with
  | x :: _ => canFind_closedInvariants_of_reduces.run (T, f, q, arcOf x)
  | [] => (T.size, P.map fun g => ⟨countCentres ((rotationList P q ℓ).filter fun ψ => (ψ * g⁻¹).1 ∈ T.pi)⟩)

/-- The algorithm is correct. -/
theorem findInvariants_eq {f : Lift} (period : HasPeriod T f.1 q)
    (order : q = T.closedOrder f.1) {ℓ : T.Circle} (few : ∀ g ∈ T.extended f.1, ℓ.CrossesAtMost (g ℓ) 3) :
    findInvariants T f q ℓ = Prod.map id (List.map Binary.mk) (T.closedInvariants f.1) := by
  have pow (j : ℕ) : (classOf T f ^ j).1 = T.act f.1 ^ j := by simp [coe_classOf period.isLift]
  unfold findInvariants
  extract_lets P
  have R : Represents (T.extended f.1) P := ⟨List.forall_mem_map.2 fun j _ => pow j ▸ pow_mem_extended j, fun g hg =>
    let ⟨j, lt, h⟩ := period.exists_eq_mul_pow hg
    ⟨_, List.mem_map_of_mem (List.mem_range.2 lt), (pow j).symm ▸ h⟩⟩
  split
  next x _ found =>
    exact canFind_closedInvariants_of_reduces.spec (T, f, q, arcOf x) ⟨‹_›, period.isLift, ⟨q, period.pos, period.mem⟩,
      order, isArc_arcOf x, by simpa using of_mem_reducers (q := q) (ℓ := ℓ) (x := x) R (by simp [found])⟩
  next none =>
    rw [closedInvariants, ← order, Prod.map_apply, id, List.map_map, List.map_map]
    refine congrArg _ (List.map_congr_left fun j _ => ?_)
    rw [Function.comp_apply, Function.comp_apply]
    refine congrArg Binary.mk (countCentres_eq (fun φ h => ?_) fun ψ ⟨mem, n, rotation⟩ => ?_)
    · rw [List.mem_filter, decide_eq_true_eq, Subgroup.coe_mul, Subgroup.coe_inv, pow] at h
      exact ⟨h.2, of_mem_rotationList period R h.1⟩
    -- Every rotation over `f ^ j` has a conjugate in the list, and that conjugate lies over `f ^ j` too.
    have hψ : ψ ∈ T.extended f.1 := by simpa using mul_mem (pi_le_extended (f := f.1) mem) (pow_mem_extended j)
    obtain ⟨φ, listed, p, hp, eq⟩ := exists_mem_rotationList period R few none hψ rotation
    refine ⟨φ, List.mem_filter.2 ⟨listed, decide_eq_true ?_⟩, p⁻¹, inv_mem hp, by simpa using eq⟩
    rw [Subgroup.coe_mul, Subgroup.coe_inv, pow, ← eq]
    simpa [mul_assoc] using mul_mem (mul_mem (inv_mem hp) (conj_mem_pi (period.le_mod hψ) hp)) mem

/-- It runs in polynomial time, and so does the search for the curve, which starts from an edge. -/
theorem ptime_findInvariants {A : Type} {e : A → Tree} {T : A → Triangulation} [∀ a, (T a).IsClosed] {f : A → Lift}
    {q : A → ℕ} (hT : PTime e T) (hf : PTime e f) (hq : PTime e q) (pos : ∀ a, 0 < q a) : PTime e fun a =>
      findInvariants (T a) (f a) (q a) (shortCurve (classOf (T a) (f a)) (q a) (pointOf (T a) (⊤, 0))) := by
  have := ptime_shortCurve (x := fun a => pointOf (T a) (⊤, 0)) hT (ptime_classOf hT hf) hq (by polytime) pos
  unfold findInvariants countCentres; polytime

end Lines

open Lines in
/-- **Proposition 8.15.** The Nielsen invariants of a periodic class of a closed surface can be computed in polynomial
time. -/
theorem canFind_closedInvariants :
    CanFind (fun ((T, f) : Triangulation × Lift) => T.IsClosed ∧ IsLift T T f.1 ∧ T.ClosedPeriodic f.1)
      fun (T, f) (I : ℕ × List (Binary ℕ)) => I = Prod.map id (List.map Binary.mk) (T.closedInvariants f.1) := by
  let A := {a : Triangulation × Lift // a.1.IsClosed ∧ IsLift a.1 a.1 a.2.1 ∧ a.1.ClosedPeriodic a.2.1}
  have (a : A) : a.1.1.IsClosed := a.2.1
  have order (a : A) : canFind_closedOrder.run a.1 = a.1.1.closedOrder a.1.2.1 :=
    (canFind_closedOrder.spec a.1 ⟨a.2.1, a.2.2.1⟩).2 a.2.2.2
  have period (a : A) : HasPeriod a.1.1 a.1.2.1 (canFind_closedOrder.run a.1) := order a ▸ a.2.2.2.hasPeriod a.2.2.1
  exact .of_ptime (ptime_findInvariants (T := fun a : A => a.1.1) (f := fun a => a.1.2)
      (by polytime) (by polytime) (by polytime) fun a => (period a).pos)
    fun a : A => findInvariants_eq (period a) (order a) ((period a).crossesAtMost_shortCurve _)

/-- **Theorem 1.1(c)** for a periodic class of a closed surface. One can decide in polynomial time whether it is
conjugate to a given class. -/
theorem canFind_closedConjugates_of_periodic : CanFind
    (fun ((T, f, T', f') : Triangulation × Lift × Triangulation × Lift) =>
      T.IsClosed ∧ T'.IsClosed ∧ IsLift T T f.1 ∧ IsLift T' T' f'.1 ∧ T.ClosedPeriodic f.1)
    fun (T, f, T', f') (b : Bool) => b ↔ ∃ ψ, ClosedConjugates T T' ψ f.1 f'.1 := by
  refine ⟨fun (T, f, T', f') => canFind_closedPeriodic.run (T', f') &&
    decide (canFind_closedInvariants.run (T, f) = canFind_closedInvariants.run (T', f')), by polytime, ?_⟩
  rintro ⟨T, f, T', f'⟩ ⟨closed, closed', lift, lift', periodic⟩
  have test := canFind_closedPeriodic.spec (T', f') ⟨closed', lift'⟩
  dsimp only at test ⊢
  rw [exists_closedConjugates_iff_of_periodic lift lift' periodic, Bool.and_eq_true, test, decide_eq_true_eq]
  refine and_congr_right fun periodic' => ?_
  rw [canFind_closedInvariants.spec (T, f) ⟨closed, lift, periodic⟩,
    canFind_closedInvariants.spec (T', f') ⟨closed', lift', periodic'⟩]
  simp only [Prod.ext_iff, Prod.map_fst, Prod.map_snd, id, List.map_inj_right fun _ _ => Binary.mk.inj]

end MappingClasses
