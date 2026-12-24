import Shared.Complexity.DataMovement.BigO
import Shared.Complexity.PolyTime.Calculus.Strings

/-! # Comparing two binary numbers with a linear number of gates -/

noncomputable section
namespace Complexity

theorem num_div_two_pow_mod_two {k : ℕ} (x : Fin k → F2) (i : Fin k) : num x / 2 ^ i.val % 2 = (x i).val := by
  rw [← Nat.toNat_testBit, ← congrFun (bin_num x) i, bin, binDigit]
  cases (num x).testBit i <;> rfl

theorem num_finAppend {d k : ℕ} (x : Fin d → F2) (y : Fin k → F2) : num (Fin.append x y) = num x + 2 ^ d * num y := by
  simp [num, Fin.sum_univ_add, Finset.mul_sum, pow_add, mul_left_comm]

variable {α : Type} {e : α → Tree} {k : α → ℕ}

/-- Go through the digits from the lowest to the highest. The last one that differs decides. -/
theorem UCircO.num_lt (hk : PTime e k) :
    UCircO e (fun a (x : (Fin (k a) → F2) × (Fin (k a) → F2)) => decide (num x.1 < num x.2)) k := by
  have digit : UCircO (ext e fun a => Fin (k a)) _ fun _ => 0 :=
    (UCircO.fixed fun y : F2 × F2 × Bool => if y.1 = y.2.1 then y.2.2 else decide (y.2.1 = 1)).inputs
      (fun (p : Σ a, Fin (k a)) (x : ((Fin (k p.1) → F2) × (Fin (k p.1) → F2)) × Bool) => (x.1.1 p.2, x.1.2 p.2, x.2)) (by ptime)
  refine ((UCircO.iterate hk (.const _)
    (fun a i (x : (Fin (k a) → F2) × (Fin (k a) → F2)) => decide (num x.1 % 2 ^ i < num x.2 % 2 ^ i)) (fun _ => 0)
    (by simp only [pow_zero, Nat.mod_one]; ptime) digit fun a i x => ?_).congr fun a x => ?_).mono (by simp)
  · have := Nat.mod_lt (num x.1) (Nat.two_pow_pos i)
    have := Nat.mod_lt (num x.2) (Nat.two_pow_pos i)
    have val_one : (1 : F2).val = 1 := rfl
    simp only [Nat.mod_pow_succ, num_div_two_pow_mod_two]
    rcases F2.eq_zero_or_one (x.1 i) with h | h <;> rcases F2.eq_zero_or_one (x.2 i) with h' | h' <;>
      simp [h, h', val_one] <;> omega
  · simp only [Nat.mod_eq_of_lt (Complexity.num_lt _)]

theorem UCircO.word_eq (hk : PTime e k) :
    UCircO e (fun a (x : (Fin (k a) → F2) × (Fin (k a) → F2)) => decide (x.1 = x.2)) k := by
  have greater := (UCircO.num_lt hk).inputs (fun a (x : (Fin (k a) → F2) × (Fin (k a) → F2)) => (x.2, x.1)) (by ptime)
  refine ((UCircO.fixed fun y : Bool × Bool => !y.1 && !y.2).comp ((UCircO.num_lt hk).prodMk greater)).congr fun a x => ?_
  have := num_injective.eq_iff (a := x.1) (b := x.2)
  grind

/-- `sort` puts items with distinct keys in the order of their keys. -/
def IsSorter {n k : ℕ} {Y : Type} (sort : (Fin n → (Fin k → F2) × Y) → Fin n → (Fin k → F2) × Y) : Prop :=
  ∀ x, (Function.Injective fun i => (x i).1) →
    ∃ π : Equiv.Perm (Fin n), (∀ i, sort x i = x (π i)) ∧ Monotone fun i => num (x (π i)).1

end Complexity
