import MappingClasses.Gluing.Recognize
import MappingClasses.Hardness.Homology

/-!
# The multitwist is a product of Dehn twists

We defined the multitwist by its effect on the generators. Suppose that every sphere has a tube, and that no tube joins
a sphere to itself. Then each neck and each hole is crossed exactly once by the loop through some tube, and in a
suitable basis our formula for the twist about it changes that generator alone. By `Gluing/Recognize`, the neck or hole
is then a simple curve, and the formula is a Dehn twist about it.
-/

noncomputable section

namespace MappingClasses.Hardness

open Sum
open Equiv (Perm)
open FreeGroup (of)

variable {V E : Type} {W : List ((E ⊕ E) × Bool)} (M : Marking W)

/-- The Dehn twist about the loop `c`, in the direction that drags its far side along `c`. -/
def twistAlong (c : Loops E) : Perm Cusp := M.T.twist (M.iso c).1 ^ handedness (M.iso c).1

/-- Sliding the holes inside the loop `c` along `c` changes one generator only, in a suitable basis. -/
private theorem exists_basis {Inside : E ⊕ E → Prop} [DecidablePred Inside] {c : Loops E} {ψ : Loops E →* Loops E}
    (eq : ψ = slide fun h => if Inside h then c else 1) {e : E} (once : ¬ (Inside (inl e) ↔ Inside (inr e))) :
    ∃ t, ψ t = c * t ∧ ∀ h, of h ∈ Subgroup.closure (insert t {w | ψ w = w}) := by
  have image (h : E ⊕ E) := eq ▸ slide_of (fun h => if Inside h then c else 1) h
  obtain ⟨t, moved⟩ : ∃ t, ψ t = c * t := by
    by_cases inside : Inside (inr e)
    · exact ⟨of (inr e), by simp [image, inside, show ¬ Inside (inl e) by tauto]⟩
    · exact ⟨(of (inr e))⁻¹, by simp [image, inside, show Inside (inl e) by tauto]⟩
  refine ⟨t, moved, fun h => ?_⟩
  let K := Subgroup.closure (insert t {w | ψ w = w})
  let u (h : E ⊕ E) : Loops E := if Inside h then t else 1
  have path (h : E ⊕ E) : u h ∈ K := ite_mem.2 ⟨fun _ => Subgroup.subset_closure (.inl rfl), fun _ => K.one_mem⟩
  have : (u h)⁻¹ * of h * u (h.elim inl inl) ∈ K := Subgroup.subset_closure <| .inr <| by
    by_cases near : Inside h <;> by_cases far : Inside (h.elim inl inl) <;> simp [u, image, near, far, moved, mul_assoc]
  rwa [K.mul_mem_cancel_right (path _), K.mul_mem_cancel_left (K.inv_mem (path _))] at this

variable [DecidableEq V] [DecidableEq E] [Fintype E] {sphere : E ⊕ E → V} {holes : List (E ⊕ E)} {spheres : List V}
  (nodup : holes.Nodup) (all : ∀ h, h ∈ holes) (onto : Function.Surjective sphere)
  (apart : ∀ e, sphere (inl e) ≠ sphere (inr e)) (hW : IsBoundaryWord W) (spells : .mk W = rim sphere holes spheres)
include nodup all onto apart hW spells

/-- Each neck and each hole is a curve, and the Dehn twist about it acts as the multitwist with the one exponent `1`. -/
theorem induces_twistAlong (k : V ⊕ E ⊕ E) : M.T.IsCurve (M.iso (curve sphere holes k)).1 ∧
    M.Induces (twistAlong M (curve sphere holes k)) (multitwist sphere holes (Pi.single k 1)) := by
  have boundary : multitwist sphere holes (Pi.single k 1) (.mk W) = .mk W := by rw [spells, multitwist_rim]
  obtain ⟨φ, induces⟩ := M.exists_induces boundary
  have eq : multitwist sphere holes (Pi.single k 1) =
      slide fun h => if inl (sphere h) = k ∨ inr h = k then curve sphere holes k else 1 :=
    congrArg slide (funext fun h => by cases k <;> simp +contextual [Pi.single_apply, curve])
  have fixed : multitwist sphere holes (Pi.single k 1) (curve sphere holes k) = curve sphere holes k := by
    cases k <;> simp [curve, multitwist_neck, multitwist_hole]
  -- Some tube `e` has exactly one of its holes inside the curve.
  let count (e : E) : Loops E →* Multiplicative ℤ := FreeGroup.lift fun h => .ofAdd (if h = inl e then 1 else 0)
  obtain ⟨e, once, unit⟩ : ∃ e,
      ¬ (inl (sphere (inl e)) = k ∨ inr (inl e) = k ↔ inl (sphere (inr e)) = k ∨ inr (inr e) = k) ∧
      (count e (curve sphere holes k)).toAdd.natAbs = 1 := by
    obtain v | e | e := k
    · obtain ⟨e, mem⟩ : ∃ e, sphere (inl e) = v ∨ sphere (inr e) = v := by simpa [exists_or] using onto v
      have value : (count e (neck sphere holes v)).toAdd =
          (if sphere (inl e) = v then 1 else 0) + if sphere (inr e) = v then -1 else 0 := by
        rw [toAdd_neck sphere nodup all, onNeck, Fintype.sum_sum_type, Finset.sum_eq_single e, Finset.sum_eq_single e]
        all_goals simp +contextual [count, onHole]
      exact ⟨e, by have := apart e; rw [curve, elim_inl, value]; grind⟩
    all_goals exact ⟨e, by simp [curve, hole, count]⟩
  obtain ⟨t, moved, generates⟩ := exists_basis eq once
  have h := induces.transvects hW boundary fixed moved generates _ unit
  exact ⟨h.isCurve, by rwa [twistAlong, ← h.eq_twist]⟩

/-- A product of these twists acts as the multitwist with the same exponents. -/
theorem induces_prod_twistAlong (d : V ⊕ E ⊕ E → ℕ) {L : List (V ⊕ E ⊕ E)} (nodup' : L.Nodup) (all' : ∀ k, k ∈ L) :
    M.Induces (L.map fun k => twistAlong M (curve sphere holes k) ^ d k).prod (multitwist sphere holes d) := by
  classical
  have power (k : V ⊕ E ⊕ E) (n : ℕ) :
      M.Induces (twistAlong M (curve sphere holes k) ^ n) (multitwist sphere holes (Pi.single k n)) := by
    induction n with
    | zero => simpa [multitwist_zero] using Marking.Induces.one
    | succ n ih =>
      rw [pow_succ, Pi.single_add, multitwist_add]
      exact ih.mul (induces_twistAlong M nodup all onto apart hW spells k).2
  suffices M.Induces (L.map fun k => twistAlong M (curve sphere holes k) ^ d k).prod
    (multitwist sphere holes fun k => if k ∈ L then d k else 0) by simpa only [all', ite_true]
  clear all'
  induction L with
  | nil => simpa [← Pi.zero_def, multitwist_zero] using Marking.Induces.one
  | cons k L ih =>
    have split : (fun k' => if k' ∈ k :: L then d k' else 0) =
        (Pi.single k (d k) : _ → ℕ) + fun k' => if k' ∈ L then d k' else 0 :=
      funext fun k' => by simp only [Pi.add_apply, Pi.single_apply]; grind
    rw [split, multitwist_add]
    exact (power k _).mul (ih nodup'.of_cons)

end MappingClasses.Hardness
