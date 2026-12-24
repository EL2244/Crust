import PlantedXor.Factoring.Words
import PlantedXor.Lookup.Lines

/-!
# A sum of lookups as one product (the identity behind Lemma 12.2)

By (3.2), a lookup is a short sum of terms `S⁻¹ X f̃ X S`, in which only the shift `X` is secret. We put the terms of all the
lookups side by side in block-diagonal matrices, together with one more block for a public summand. The whole sum is then
a product of three public matrices and two shifts.
-/

noncomputable section
namespace PlantedXor.Factoring
open Complexity Finset Matrix
open scoped Kronecker

variable {T L Z A G : Type} [AddCommGroup G]

/-- The paper's `X̂`, as a permutation: in block `t`, points are shifted by the address `π t`. -/
def shift (π : T → G) (x : T × A × G × G) : T × A × G × G := (x.1, x.2.1, π x.1 + x.2.2.1, x.2.2.2)

/-- The address for a block. There is a block for each lookup and each scalar, and `none` for the public summand. -/
def blockAddress (π : L → G) (t : Option (L × Z)) : G := t.elim 0 fun t => π t.1

variable [Fintype G] [DecidableEq G] [DecidableEq A] [DecidableEq L] [DecidableEq Z] (scale : Z → G × G → G × G)
  (extension : G → G × G → F2)

/-- The scaling for a block. -/
def blockScale (t : Option (L × Z)) (v : G × G) : G × G := t.elim v fun t => scale t.2 v

/-- The scalings of all blocks, one above the other. -/
def spread (L : Type) : Matrix (Option (L × Z) × A × G × G) (A × G × G) F2 :=
  of fun x y => if x.2 = (y.1, blockScale scale x.1 y.2) then 1 else 0

/-- The extended table `f̃` in each block of a lookup, and the public summand in the last block. -/
def tables (L Z : Type) [DecidableEq L] [DecidableEq Z] (summand : Matrix (A × G × G) (A × G × G) F2)
    (f : G → Matrix A A F2) : Matrix (Option (L × Z) × A × G × G) (Option (L × Z) × A × G × G) F2 :=
  of fun x y => if x.1 = y.1 then
    x.1.elim (summand x.2 y.2) fun _ => if x.2.2 = y.2.2 then ∑ k, extension k x.2.2 * f k x.2.1 y.2.1 else 0 else 0

variable {scale extension} [Fintype A] [Fintype L] [Fintype Z]

/-- A product of this shape is a sum over the blocks. -/
theorem spread_shift_apply (N : Matrix (Option (L × Z) × A × G × G) (Option (L × Z) × A × G × G) F2)
    (π : Option (L × Z) → G) (y y' : A × G × G) :
    ((spread (A := A) scale L)ᵀ * (N * (spread (A := A) scale L).submatrix (shift fun t => -π t) id).submatrix (shift π) id)
        y y' =
      ∑ t, ∑ t', N (shift π (t, y.1, blockScale scale t y.2)) (shift π (t', y'.1, blockScale scale t' y'.2)) := by
  have back (t : Option (L × Z)) (x : A × G × G) : spread scale L (shift (fun t => -π t) (t, x)) y' =
      if x = (shift π (t, y'.1, blockScale scale t y'.2)).2 then 1 else 0 := by
    simp [spread, shift, Prod.ext_iff, neg_add_eq_iff_eq_add]
  simp only [Matrix.mul_apply, submatrix_apply, transpose_apply, id, Fintype.sum_prod_type (α₁ := Option (L × Z)), back]
  simp only [spread, of_apply, mul_boole, boole_mul, Fintype.sum_ite_eq']
  rfl

/-- **A public matrix plus a sum of lookups is a product in which only two shifts are secret.** -/
theorem sum_lookups_eq (h : SelfCorrects scale extension) (summand : Matrix (A × G × G) (A × G × G) F2)
    (f : G → Matrix A A F2) (π : L → G) :
    summand + (∑ i, f (π i)) ⊗ₖ (1 : Matrix (G × G) (G × G) F2) =
      (spread (A := A) scale L)ᵀ * (tables extension L Z summand f *
        (spread (A := A) scale L).submatrix (shift fun t => -blockAddress π t) id).submatrix
          (shift (blockAddress π)) id := by
  ext ⟨x, v⟩ ⟨x', v'⟩
  have apart {t t'} (ne : t' ≠ t) (y y') : tables extension L Z summand f (shift (blockAddress π) (t, y))
      (shift (blockAddress π) (t', y')) = 0 := ite_eq_right ne.symm
  rw [spread_shift_apply]
  refine Eq.trans ?_ (sum_congr rfl fun t _ => Fintype.sum_eq_single t fun t' ne => apart ne _ _).symm
  rw [Fintype.sum_option, Fintype.sum_prod_type, Matrix.add_apply, kronecker_apply, Matrix.sum_apply, Finset.sum_mul]
  refine congrArg₂ (· + ·) (by simp [tables, shift, blockAddress, blockScale]) (sum_congr rfl fun i _ => ?_)
  have point (w : G × G) : (π i + w.1, w.2) = (π i, 0) + w := Prod.ext rfl (zero_add _).symm
  simp only [tables, shift, blockAddress, blockScale, of_apply, ite_true, Option.elim, point, add_right_inj,
    (h.injective _).eq_iff, Matrix.one_apply]
  by_cases same : v = v'
  · simp only [ite_eq_left same]
    rw [sum_comm]
    simp [← Finset.sum_mul, h.sum_line]
  · simp [same]

end PlantedXor.Factoring
