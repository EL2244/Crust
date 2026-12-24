import QuantumLubyRackoff.FourRounds.PartialEntries
import QuantumLubyRackoff.Xor
import Shared.LinearAlgebra.VectorNorm

/-! # The shift-invariant component (Definition 12.1)

Row `v` of a database consists of its entries whose plaintext has the right half `v`. Changing f₁(v) shifts all left halves
in this row by the same word. Interference in the real world survives the average over f₁ only in the component of the ideal
state that is invariant under the shifts of a row with one or two entries. Here we define the projectors that remove it. -/

noncomputable section
namespace QuantumLubyRackoff.Four
open Matrix Finset Function Shared.Quantum
open Database (size)
variable {G : Type} [AddCommGroup G]

/-! ## Rows and shifts -/

/-- Shifts each row `v` by `f v`. For `f = f₁`, this passes from the plaintexts (ℓ, r) to the coordinates (a, r). -/
def relabel (f : G → G) (I : Table G) : Table G := fun x => I (x.1 + f x.2, x.2)

theorem relabel_relabel (f g : G → G) (I : Table G) : relabel f (relabel g I) = relabel (f + g) I :=
  funext fun x => by simp [relabel, add_assoc]

theorem relabel_involutive [Module (ZMod 2) G] (f : G → G) : Involutive (relabel f) :=
  fun I => funext fun x => by simp [relabel]

theorem relabel_update [Module (ZMod 2) G] [DecidableEq G] (f : G → G) (I : Table G) (ℓ r : G) (y : Cell G) :
    relabel f (update I (ℓ, r) y) = update (relabel f I) (ℓ + f r, r) y :=
  (update_comp_equiv I (leftRound f) (ℓ, r) y).trans (by rw [← ZModModule.sub_eq_add, sub_eq_add_neg]; rfl)

/-- Shifts row `v` by `w`. -/
abbrev shift [DecidableEq G] (v w : G) : Table G → Table G := relabel (Pi.single v w)

variable [Fintype G]

def rowSize (v : G) (I : Table G) : ℕ := #{ℓ | (I (ℓ, v)).isSome}

/-- Row `v` has one or two entries. -/
abbrev Short (v : G) (I : Table G) : Prop := rowSize v I = 1 ∨ rowSize v I = 2

@[simp] theorem rowSize_relabel (v : G) (f : G → G) (I : Table G) : rowSize v (relabel f I) = rowSize v I :=
  card_equiv (Equiv.addRight (f v)) fun _ => by simp only [mem_filter, mem_univ]; rfl

@[simp] theorem size_relabel (f : G → G) (I : Table G) : size (relabel f I) = size I :=
  card_equiv (leftRound f) fun _ => by simp only [mem_filter, mem_univ]; rfl

variable [DecidableEq G] {r v : G} {t : ℕ} {ψ : Ket (Table G)}

/-! ## The projectors Z_v -/

/-- Z_v averages over the shifts of row `v` if that row is short, and is zero otherwise. -/
def shiftAverage (v : G) : Op (Table G) :=
  of fun I I' => if Short v I then (Fintype.card G : ℂ)⁻¹ * ∑ w, ket (shift v w I) I' else 0

theorem shiftAverage_mulVec (v : G) (ψ : Ket (Table G)) (I : Table G) :
    (shiftAverage v *ᵥ ψ) I = if Short v I then (Fintype.card G : ℂ)⁻¹ * ∑ w, ψ (shift v w I) else 0 := by
  simp only [shiftAverage, mulVec, dotProduct, of_apply]
  split_ifs
  · simp only [mul_assoc, ← mul_sum, sum_mul]
    rw [sum_comm]
    simp [ket_apply]
  · simp

theorem isStarProjection_shiftAverage [Module (ZMod 2) G] (v : G) : IsStarProjection (shiftAverage v) where
  isSelfAdjoint := by
    have entry (I I' : Table G) :
        shiftAverage v I I' = (Fintype.card G : ℂ)⁻¹ * #{w | Short v I ∧ I' = shift v w I} := by
      by_cases short : Short v I <;> simp [shiftAverage, ket_apply, short]
    have symm {w : G} {I I' : Table G} (h : Short v I ∧ I' = shift v w I) : Short v I' ∧ I = shift v w I' :=
      h.2 ▸ ⟨by simpa [Short] using h.1, (relabel_involutive _ I).symm⟩
    ext I I'
    rw [Matrix.star_apply, entry, entry, filter_congr fun _ _ => ⟨symm, symm⟩]
    simp
  isIdempotentElem := ext_iff_mulVec.2 fun ψ => funext fun I => by
    have again (w : G) : ∑ w', ψ (shift v w' (shift v w I)) = ∑ w', ψ (shift v w' I) :=
      Fintype.sum_equiv (Equiv.addRight w) _ _ fun w' => by simp [shift, relabel_relabel, Pi.single_add]
    simp only [← mulVec_mulVec, shiftAverage_mulVec, Short, rowSize_relabel, again]
    split_ifs <;> simp

theorem commute_shiftAverage (v v' : G) : Commute (shiftAverage v) (shiftAverage v') :=
  ext_iff_mulVec.2 fun ψ => funext fun I => by
    have swap : ∑ w, ∑ w', ψ (shift v' w' (shift v w I)) = ∑ w', ∑ w, ψ (shift v w (shift v' w' I)) := by
      rw [sum_comm]
      simp only [shift, relabel_relabel, add_comm]
    simp only [← mulVec_mulVec, shiftAverage_mulVec, Short, rowSize_relabel]
    split_ifs <;> simp [← mul_sum, swap]

theorem ignores_shiftAverage [Module (ZMod 2) G] {x : G × G} (h : v ≠ x.2) : Ignores x (shiftAverage v) := fun U =>
  ext_iff_mulVec.2 fun ψ => funext fun I => by
    obtain ⟨ℓ, r⟩ := x
    have cell (w : G) : shift v w I (ℓ, r) = I (ℓ, r) := by simp [relabel, h.symm]
    have moved (w : G) (y : Cell G) : shift v w (update I (ℓ, r) y) = update (shift v w I) (ℓ, r) y := by
      simp [relabel_update, h.symm]
    have row (y : Cell G) : rowSize v (update I (ℓ, r) y) = rowSize v I := by simp [rowSize, show v ≠ r from h]
    simp only [← mulVec_mulVec, shiftAverage_mulVec, onCell_mulVec, Short, cell, moved, row]
    split_ifs <;> simp only [mulVec, dotProduct, mul_sum, mul_zero, sum_const_zero]
    rw [sum_comm]
    simp only [mul_left_comm]

/-- `ψ` has no shift-invariant component, except perhaps for row `r`. The paper writes Y^(r) ψ = ψ. -/
def ShiftFree (r : G) (ψ : Ket (Table G)) : Prop := ∀ v ≠ r, ∀ I, Short v I → ∑ w, ψ (shift v w I) = 0

theorem shiftFree_iff : ShiftFree r ψ ↔ ∀ v ≠ r, shiftAverage v *ᵥ ψ = 0 := by
  simp [ShiftFree, funext_iff, shiftAverage_mulVec]

theorem ShiftFree.onCell [Module (ZMod 2) G] (h : ShiftFree r ψ) (ℓ : G) (U : Op (Cell G)) :
    ShiftFree r (onCell (ℓ, r) U *ᵥ ψ) :=
  shiftFree_iff.2 fun v ne => by
    rw [mulVec_mulVec, (ignores_shiftAverage ne U).eq, ← mulVec_mulVec, shiftFree_iff.1 h v ne, mulVec_zero]

/-! ## The projectors Y and Y^(r) -/

theorem factors_commute (s : Set G) : s.Pairwise (Commute on fun v => 1 - shiftAverage v) := fun v _ v' _ _ =>
  (Commute.one_left _).sub_left ((Commute.one_right _).sub_right (commute_shiftAverage v v'))

/-- The product of the 1 − Z_v over the rows `v ∈ s`. So Y is `deshift univ` and Y^(r) is `deshift (univ.erase r)`. -/
def deshift (s : Finset G) : Op (Table G) := s.noncommProd (fun v => 1 - shiftAverage v) (factors_commute _)

/-- Y = Y^(r) (1 − Z_r). -/
theorem deshift_univ (r : G) (ψ : Ket (Table G)) :
    deshift univ *ᵥ ψ = deshift (univ.erase r) *ᵥ (ψ - shiftAverage r *ᵥ ψ) := by
  rw [deshift, ← noncommProd_erase_mul _ (mem_univ r), ← mulVec_mulVec, sub_mulVec, one_mulVec, deshift]

/-- The product keeps every property of vectors that its factors keep. -/
theorem deshift_keeps (p : Ket (Table G) → Prop) (s : Finset G) (h : p ψ)
    (step : ∀ v φ, p φ → p ((1 - shiftAverage v) *ᵥ φ)) : p (deshift s *ᵥ ψ) :=
  s.noncommProd_induction _ _ (fun T : Op (Table G) => ∀ φ, p φ → p (T *ᵥ φ))
    (fun S T hS hT φ h => mulVec_mulVec φ S T ▸ hS _ (hT φ h)) (by simp) (fun v _ => step v) ψ h

theorem deshift_mulVec_empty (s : Finset G) : deshift s *ᵥ ket Database.empty = ket Database.empty := by
  have zero (v : G) : shiftAverage v *ᵥ ket Database.empty = 0 := funext fun I => by
    rw [shiftAverage_mulVec, Pi.zero_apply, ite_eq_right_iff]
    refine fun short => mul_eq_zero_of_right _ (sum_eq_zero fun w _ => ket_of_ne fun same => ?_)
    rw [Short, ← rowSize_relabel v (Pi.single v w), show relabel _ I = _ from same] at short
    simp [rowSize, Database.empty] at short
  exact deshift_keeps (· = ket Database.empty) s rfl fun v φ h => by rw [h, sub_mulVec, one_mulVec, zero, sub_zero]

theorem SizeLE.deshift (h : SizeLE t ψ) (s : Finset G) : SizeLE t (deshift s *ᵥ ψ) :=
  deshift_keeps _ s h fun v φ small I => not_imp_comm.1 fun large => by
    have zero (J : Table G) (same : size J = size I) := not_imp_comm.1 (small J) (same ▸ large)
    rw [sub_mulVec, one_mulVec, Pi.sub_apply, shiftAverage_mulVec]
    simp [zero]

variable [Module (ZMod 2) G]

theorem norm₂_deshift_le (s : Finset G) (ψ : Ket (Table G)) : ‖deshift s *ᵥ ψ‖₂ ≤ ‖ψ‖₂ :=
  deshift_keeps (fun φ => ‖φ‖₂ ≤ ‖ψ‖₂) s le_rfl fun v φ => ((isStarProjection_shiftAverage v).one_sub.l2Norm_mulVec_le φ).trans

theorem ignores_deshift (x : G × G) : Ignores x (deshift (univ.erase x.2)) := fun U =>
  .symm <| noncommProd_commute _ _ _ _ fun _ hv =>
    (Commute.one_right _).sub_right (ignores_shiftAverage (ne_of_mem_erase hv) U).symm

theorem shiftFree_deshift (r : G) (ψ : Ket (Table G)) : ShiftFree r (deshift (univ.erase r) *ᵥ ψ) :=
  shiftFree_iff.2 fun v ne => by
    rw [deshift, ← mul_noncommProd_erase _ (mem_erase.2 ⟨ne, mem_univ v⟩), mulVec_mulVec, ← mul_assoc,
      (isStarProjection_shiftAverage v).mul_one_sub_self, zero_mul, zero_mulVec]

end QuantumLubyRackoff.Four
