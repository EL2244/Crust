import AESIndependence.Blocks.GeneratingLinear
import Shared.Algebra.Groups.Alternating

/-!
# Which maps are even

A permutation that neither reads nor changes one of the bits does the same thing twice, and so it is even.
-/

noncomputable section
namespace AESIndependence
open Equiv Module

/-- A homomorphism keeps even permutations even, because a 3-cycle has odd order. -/
theorem map_alternatingGroup_le {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (φ : Perm α →* Perm β) : (alternatingGroup α).map φ ≤ alternatingGroup β := by
  rw [Subgroup.map_le_iff_le_comap, ← Perm.closure_three_cycles_eq_alternating, Subgroup.closure_le]
  intro σ (cycle : σ.IsThreeCycle)
  have cube : Perm.sign (φ σ) ^ 3 = 1 := by rw [← map_pow, ← map_pow, ← cycle.orderOf, pow_orderOf_eq_one]; simp
  rwa [pow_succ, Int.units_sq, one_mul] at cube

variable {V X : Type} [AddCommGroup V] [Module (ZMod 2) V] [Fintype V] [DecidableEq V] [AddCommGroup X]

/-- `g` leaves the bit `φ` as it is, and commutes with adding `w`, which flips that bit. -/
theorem even_of_unused_bit {g : Perm V} {φ : Dual (ZMod 2) V} {w : V} (hw : φ w = 1) (keeps : ∀ v, φ (g v) = φ v)
    (commutes : ∀ v, g (v + w) = g v + w) : g ∈ alternatingGroup V := by
  have keeps' (v : V) : φ (g.symm v) = φ v := by rw [← keeps, apply_symm_apply]
  let half : Perm V :=
    { toFun v := if φ v = 0 then g v else v
      invFun v := if φ v = 0 then g.symm v else v
      left_inv v := by by_cases h : φ v = 0 <;> simp [h, keeps]
      right_inv v := by by_cases h : φ v = 0 <;> simp [h, keeps'] }
  have half_apply (v : V) : half v = if φ v = 0 then g v else v := rfl
  have square : g = half * addKey w * (half * addKey w) := Equiv.ext fun v => by
    rcases Binary.bit_cases (φ v) with h | h <;>
      simp [half_apply, h, hw, keeps, commutes, Binary.add_cancel, ZModModule.add_self]
  rw [Perm.mem_alternatingGroup, square, map_mul, Int.units_mul_self]

/-- Adding `u` according to a function that does not depend on a second direction `w` is even. -/
theorem even_of_flips {g : Perm V} {f : V → ZMod 2} {u w : V} (e : ∀ v, g v = v + f v • u) (hw : w ≠ 0) (ne : w ≠ u)
    (ignores : ∀ v, f (v + w) = f v) : g ∈ alternatingGroup V := by
  obtain ⟨φ, one, zero⟩ := Binary.exists_form hw ne
  exact even_of_unused_bit one (by simp [e, zero]) fun v => by rw [e, e, ignores, add_right_comm]

omit [Module (ZMod 2) V] in
private theorem exists_third (large : 4 ≤ Fintype.card V) (u : V) : ∃ w, w ≠ 0 ∧ w ≠ u := by
  obtain ⟨w, -, hw⟩ := Finset.exists_mem_notMem_of_card_lt_card (s := {0, u}) (t := .univ)
    (Finset.card_le_two.trans_lt (by rw [Finset.card_univ]; omega))
  exact ⟨w, by simpa using hw⟩

theorem translations_le_alternatingGroup (large : 4 ≤ Fintype.card V) : translations V ≤ alternatingGroup V := by
  rintro _ ⟨u, rfl⟩
  obtain ⟨w, hw, ne⟩ := exists_third large u
  exact even_of_flips (f := fun _ => 1) (by simp) hw ne fun _ => rfl

theorem affineGroup_le_alternatingGroup (large : 8 ≤ Fintype.card V) : affineGroup V ≤ alternatingGroup V := by
  refine sup_le (translations_le_alternatingGroup (by omega)) (linearGroup_le_of_transvections fun u φ h => ?_)
  by_cases zero : ∀ v, φ v = 0
  · exact Flips.zero.congr fun v => (zero v).symm
  obtain ⟨z, hz⟩ := not_forall.1 zero
  obtain ⟨ψ, w, hw, vanishes⟩ := Binary.exists_form_vanishing ![u, z] (by omega)
  have ψu : ψ u = 0 := vanishes 0
  have ψz : ψ z = 0 := vanishes 1
  have ψw : ψ (w - φ w • z) = 1 := by simp [hw, ψz]
  obtain ⟨g, -, e⟩ := flips_linearGroup h
  refine ⟨g, even_of_flips (w := w - φ w • z) e (fun h => by simp [h] at ψw) (fun h => by simp [h, ψu] at ψw) ?_, e⟩
  simp [(Binary.bit_cases _).resolve_left hz]

theorem shears_le_alternatingGroup [Fintype X] (large : 4 ≤ Fintype.card X) (x : Block V X) (𝓕 : AddSubgroup (V → X)) :
    shears x 𝓕 ≤ alternatingGroup V := by
  classical
  rintro g ⟨f, -, ignores, e⟩
  -- Add the values of `f` one at a time.
  let only (s : Finset X) := shear x (fun v => if f v ∈ s then f v else 0) fun v a => by simp only [ignores v]
  have value (s : Finset X) (v : V) : only s v = v + x.incl (if f v ∈ s then f v else 0) := rfl
  clear_value only
  suffices ∀ s, only s ∈ alternatingGroup V from (Equiv.ext (by simp [value, e]) : only .univ = g) ▸ this _
  intro s
  induction s using Finset.induction_on with
  | empty => exact (Equiv.ext (by simp [value]) : 1 = only ∅) ▸ one_mem _
  | insert a s ha ih =>
    obtain ⟨b, hb, ne⟩ := exists_third large a
    rw [show only (insert a s) = only s * only {a} from Equiv.ext fun v => by
      by_cases h : f v = a <;> simp [value, ignores v, h, ha]]
    refine mul_mem ih (even_of_flips (f := fun v => if f v = a then 1 else 0) (u := x.incl a) (w := x.incl b)
      (fun v => ?_) (by simpa using hb) (x.incl_injective.ne ne) fun v => by simp only [ignores v])
    by_cases h : f v = a <;> simp [value, h]

end AESIndependence
