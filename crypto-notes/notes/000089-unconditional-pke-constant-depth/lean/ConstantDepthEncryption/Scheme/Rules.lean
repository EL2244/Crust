import Shared.Algebra.Polynomial.Lagrange
import Shared.Probability.Basic

/-!
# Admissible polynomials (Section 6.2)

Each level of the key tree has a rule that says which polynomials are admissible there and what their values are. In Shamir's
sharing the value of `g` is `g(0)`. The scheme mixes two other rules, but only the proof that no shallow circuit can test the
root depends on what they are.
-/

noncomputable section

namespace ConstantDepthEncryption

open Polynomial Finset

/-- The admissible polynomials of a level, and their values. -/
structure Rule (F : Type) [Field F] where
  /-- The admissible polynomials are those of degree below `length`. -/
  length : ℕ
  /-- The value of a polynomial. -/
  val : F[X] → F
  /-- An admissible polynomial, multiples of which move the value at will. So all values are attained equally often. -/
  unit : F[X]
  unit_admissible : unit ∈ degreeLT F length
  val_add : ∀ g a, val (g + a • unit) = val g + a

namespace Rule

variable {F : Type} [Field F] (r : Rule F)

/-- A *mask* is an admissible polynomial of value 0. Masks serve as the free coordinates of a polynomial of any given value. -/
@[ext] structure Mask where
  poly : F[X]
  admissible : poly ∈ degreeLT F r.length
  val_eq : r.val poly = 0

/-- The admissible polynomial with the value `a` and the mask `τ`. -/
def poly (a : F) (τ : r.Mask) : F[X] := τ.poly + a • r.unit

/-- The mask of an admissible polynomial. -/
def maskOf (g : F[X]) (admissible : g ∈ degreeLT F r.length) : r.Mask :=
  ⟨g + -r.val g • r.unit, add_mem admissible (Submodule.smul_mem _ _ r.unit_admissible), by rw [r.val_add, add_neg_cancel]⟩

instance : Nonempty r.Mask := ⟨r.maskOf 0 (zero_mem _)⟩

instance [Fintype F] : Finite r.Mask :=
  Finite.of_injective (fun τ : r.Mask => (⟨τ.poly, τ.admissible⟩ : degreeLT F r.length)) fun _ _ eq =>
    Mask.ext (congrArg Subtype.val eq)

theorem card_mask_le [Fintype F] : Nat.card r.Mask ≤ Fintype.card F ^ r.length := by
  rw [← card_degreeLT, ← Nat.card_eq_fintype_card]
  exact Nat.card_le_card_of_injective (fun τ : r.Mask => ⟨τ.poly, τ.admissible⟩) fun _ _ eq => Mask.ext (congrArg Subtype.val eq)

theorem length_pos : 0 < r.length := by
  refine Nat.pos_of_ne_zero fun zero => ?_
  have : r.unit = 0 := Polynomial.ext fun k => mem_degreeLT_iff_coeff.1 r.unit_admissible k (by omega)
  simpa [this] using r.val_add 0 1

/-! ## For each value, the masks run through the admissible polynomials of that value -/

theorem poly_admissible (a : F) (τ : r.Mask) : r.poly a τ ∈ degreeLT F r.length :=
  add_mem τ.admissible (Submodule.smul_mem _ _ r.unit_admissible)

@[simp] theorem val_poly (a : F) (τ : r.Mask) : r.val (r.poly a τ) = a := by rw [poly, r.val_add, τ.val_eq, zero_add]

theorem poly_maskOf (g : F[X]) (admissible : g ∈ degreeLT F r.length) : r.poly (r.val g) (r.maskOf g admissible) = g := by
  simp [poly, maskOf]

theorem poly_inj {a a' : F} {τ τ' : r.Mask} : r.poly a τ = r.poly a' τ' ↔ a = a' ∧ τ = τ' := by
  refine ⟨fun eq => ?_, fun ⟨ha, hτ⟩ => by rw [ha, hτ]⟩
  obtain rfl : a = a' := by simpa using congrArg r.val eq
  exact ⟨rfl, Mask.ext (add_right_cancel eq)⟩

/-- **Interpolation.** Any `length` evaluations determine an admissible polynomial, and with it its value. -/
theorem eq_of_agree {a a' : F} {τ τ' : r.Mask} {S : Finset F} (many : r.length ≤ #S)
    (agree : ∀ x ∈ S, (r.poly a τ).eval x = (r.poly a' τ').eval x) : a = a' ∧ τ = τ' :=
  r.poly_inj.1 (eq_of_degrees_lt_of_eval_finset_eq S (mem_degreeLT.1 (degreeLT_mono many (r.poly_admissible a τ)))
    (mem_degreeLT.1 (degreeLT_mono many (r.poly_admissible a' τ'))) agree)

end Rule

end ConstantDepthEncryption
