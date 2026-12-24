import NumberPartitioning.Definitions.Relations
import Shared.Cryptography.Spaces

/-! # Elementary facts about bounded coefficients -/

noncomputable section
namespace NumberPartitioning
open Complexity Cryptography Finset

namespace Coeff
variable {K : ℕ}

theorem abs_val_le (x : Coeff K) : |x.val| ≤ K := abs_le.2 x.bounded

instance : DecidableEq (Coeff K) := fun _ _ => decidable_of_iff _ Coeff.ext_iff.symm
instance : Zero (Coeff K) := ⟨⟨0, by omega⟩⟩
instance : Inhabited (Coeff K) := ⟨0⟩
instance : Neg (Coeff K) := ⟨fun x => ⟨-x.val, by have := x.bounded; omega⟩⟩

@[simp] theorem val_zero : (0 : Coeff K).val = 0 := rfl
@[simp] theorem val_neg (x : Coeff K) : (-x).val = -x.val := rfl

/-- The integer `z` as a coefficient, or 0 if it is too large. -/
def ofInt (K : ℕ) (z : ℤ) : Coeff K := if h : -K ≤ z ∧ z ≤ K then ⟨z, h⟩ else 0

theorem val_ofInt {z : ℤ} (h : |z| ≤ K) : (ofInt K z).val = z := by rw [ofInt, dite_eq_left (abs_le.1 h)]

@[simp] theorem ofInt_val (x : Coeff K) : ofInt K x.val = x := Coeff.ext (val_ofInt x.abs_val_le)

/-- The number that a circuit writes for a coefficient. -/
def equivFin (K : ℕ) : Coeff K ≃ Fin (2 * K + 1) where
  toFun x := ⟨(x.val + K).toNat, by have := x.bounded; omega⟩
  invFun n := ⟨n.val - K, by omega⟩
  left_inv x := Coeff.ext (by have := x.bounded; dsimp only; omega)
  right_inv n := Fin.ext (by dsimp only; omega)

instance : Fintype (Coeff K) := .ofEquiv _ (equivFin K).symm

instance : Faithful (Coeff K) := ⟨(Faithful.inj (α := Fin (2 * K + 1))).comp (equivFin K).injective⟩

@[simp] theorem card_eq : Fintype.card (Coeff K) = 2 * K + 1 := (Fintype.card_congr (equivFin K)).trans (Fintype.card_fin _)

theorem len_eq : len (Coeff K) = Nat.clog 2 (2 * K + 1) := len_fin

theorem len_le (K : ℕ) : len (Coeff K) ≤ K + 1 := by
  have : K < 2 ^ K := Nat.lt_two_pow_self
  rw [len_eq, Nat.clog_le_iff_le_pow one_lt_two]
  omega

end Coeff

/-- A signed sum of `M` integers up to `b` is at most `M b`. -/
theorem natAbs_sum_signs_le {ι : Type} [Fintype ι] (x : ι → Coeff 1) {y : ι → ℤ} {b : ℕ} (small : ∀ i, (y i).natAbs ≤ b) :
    (∑ i, (x i).val * y i).natAbs ≤ Fintype.card ι * b := by
  refine (Int.natAbs_sum_le _ _).trans (sum_le_card_nsmul univ _ b fun i _ => ?_)
  rw [Int.natAbs_mul]
  exact mul_le_of_le_one_of_le (by have := (x i).bounded; omega) (small i)

end NumberPartitioning
