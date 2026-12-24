import Mathlib
import Foundations.Bits.Affine

/-! XORs of wires of a layered circuit (the constant 1, the input bits, the gates), represented by coefficient
vectors. -/

noncomputable section

namespace Pke

variable {X Y G G' κ : Type} [Bits X] [Bits Y] [Fintype G] [Fintype G']

/-- Evaluation of an XOR whose terms are the constant 1, input bits and gates. -/
noncomputable def xorVal {X G : Type} [Bits X] [Fintype G] (c : Option (Idx X) ⊕ G → F2) (val : G → X → F2) (x : X) :
    F2 := affForm (fun i => c (.inl i)) (bits x) + ∑ g, c (.inr g) * val g x

/-- The value carried by a single wire. -/
def wireVal {X G : Type} [Bits X] (val : G → X → F2) (x : X) : Option (Idx X) ⊕ G → F2 :=
  Sum.elim (·.elim 1 (bits x)) (val · x)

/-- Substitution: each wire `w` is replaced by the XOR `M w`. -/
def substXor {W W' : Type} [Fintype W] (M : W → W' → F2) (c : W → F2) : W' → F2 := ∑ w, c w • M w

open Classical in
/-- Renaming of the gates in an XOR. -/
noncomputable def pushXor {I G G' : Type} [Fintype I] [Fintype G] (ι : G → G') : (I ⊕ G → F2) → I ⊕ G' → F2 :=
  substXor fun w => Pi.single (w.elim .inl fun g => .inr (ι g)) 1

open Classical in
/-- The XORs giving the bits of a value, together with one more for the constant 1. -/
noncomputable def withOne {I J G : Type} (out : J → Option I ⊕ G → F2) (o : Option J) : Option I ⊕ G → F2 :=
  o.elim (Pi.single (.inl none) 1) out

variable {val : G → X → F2} {x : X}

theorem xorVal_eq_sum (c : Option (Idx X) ⊕ G → F2) : xorVal c val x = ∑ w, c w * wireVal val x w := by
  simp only [xorVal, affForm, Fintype.sum_sum_type, wireVal, Sum.elim_inl, Sum.elim_inr]

theorem xorVal_single {_ : DecidableEq (Option (Idx X) ⊕ G)} (w : Option (Idx X) ⊕ G) (r : F2) :
    xorVal (Pi.single w r) val x = r * wireVal val x w := by
  rw [xorVal_eq_sum, Fintype.sum_eq_single w fun w' ne => by rw [Pi.single_eq_of_ne ne, zero_mul], Pi.single_eq_same]

theorem xorVal_add (c c' : Option (Idx X) ⊕ G → F2) : xorVal (c + c') val x = xorVal c val x + xorVal c' val x := by
  simp only [xorVal_eq_sum, Pi.add_apply, add_mul, Finset.sum_add_distrib]

theorem xorVal_substXor [Fintype κ] (M : κ → Option (Idx X) ⊕ G → F2) (c : κ → F2) :
    xorVal (substXor M c) val x = ∑ k, c k * xorVal (M k) val x := by
  simp only [xorVal_eq_sum, substXor, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul, Finset.mul_sum,
    mul_assoc]
  exact Finset.sum_comm

/-- Substituting XORs whose values are those of the wires of a second circuit. -/
theorem xorVal_substXor_of_eq {M : Option (Idx Y) ⊕ G' → Option (Idx X) ⊕ G → F2} {val' : G' → Y → F2} {y : Y}
    (h : ∀ w, xorVal (M w) val x = wireVal val' y w) (c : Option (Idx Y) ⊕ G' → F2) :
    xorVal (substXor M c) val x = xorVal c val' y := by
  simp only [xorVal_substXor, h, ← xorVal_eq_sum]

theorem xorVal_pushXor {ι : G' → G} {val' : G' → X → F2} (h : ∀ g, val (ι g) = val' g) (c : Option (Idx X) ⊕ G' → F2) :
    xorVal (pushXor ι c) val x = xorVal c val' x :=
  xorVal_substXor_of_eq (fun w => by cases w <;> simp [xorVal_single, wireVal, h]) c

theorem xorVal_withOne {out : Idx Y → Option (Idx X) ⊕ G → F2} {y : Y} (h : ∀ j, bit j y = xorVal (out j) val x)
    (o : Option (Idx Y)) : xorVal (withOne out o) val x = o.elim 1 (bit · y) := by
  cases o with
  | none => exact (xorVal_single ..).trans (one_mul _)
  | some j => exact (h j).symm

theorem exists_of_substXor_ne_zero {W W' : Type} [Fintype W] {M : W → W' → F2} {c : W → F2} {w' : W'}
    (h : substXor M c w' ≠ 0) : ∃ w, c w ≠ 0 ∧ M w w' ≠ 0 := by
  rw [substXor, Finset.sum_apply] at h
  obtain ⟨w, -, hw⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  exact ⟨w, left_ne_zero_of_mul hw, right_ne_zero_of_mul hw⟩

theorem exists_of_pushXor_ne_zero {I : Type} [Fintype I] {G' : Type} {ι : G → G'} {c : I ⊕ G → F2} {g' : G'}
    (h : pushXor ι c (.inr g') ≠ 0) : ∃ g, c (.inr g) ≠ 0 ∧ g' = ι g := by
  obtain ⟨i | g, hc, hw⟩ := exists_of_substXor_ne_zero h
  · simp at hw
  · exact ⟨g, hc, by simpa [Pi.single_apply] using hw⟩

/-- If a set contains the inputs and all gates occurring in an XOR, then its affine span contains the XOR. -/
theorem xorVal_mem_affSpan {S : Set (X → F2)} (hS : inputs X ⊆ S) {c : Option (Idx X) ⊕ G → F2}
    (h : ∀ g, c (.inr g) ≠ 0 → val g ∈ S) : xorVal c val ∈ affSpan S := by
  have : xorVal c val = ∑ w, c w • fun x => wireVal val x w := funext fun x => by simp [xorVal_eq_sum]
  refine this ▸ Submodule.sum_mem _ fun w _ => ?_
  by_cases zero : c w = 0
  · simp [zero]
  refine Submodule.smul_mem _ _ ?_
  obtain (_ | i) | g := w
  exacts [const_mem_affSpan 1, subset_affSpan (hS (bit_mem_inputs i)), subset_affSpan (h g zero)]

end Pke
