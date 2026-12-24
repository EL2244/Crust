import Shared.Complexity.WordRAM.Fast.Rules

/-! # Integers, and case distinctions over a fixed finite type -/

noncomputable section

namespace Complexity.WordRAM

instance : Scalar ℤ := ⟨fun z => 2 * z.toNat + (2 * (-z).toNat - 1), fun _ _ h => by dsimp only at h; omega⟩

variable {α : Type} [Stored α] {β γ : α → Type} [∀ a, Stored (β a)] [∀ a, Stored (γ a)] {T m n : α → ℕ} {x y : α → ℤ}

theorem toNat_int (z : ℤ) : Scalar.toNat z = 2 * z.toNat + (2 * (-z).toNat - 1) := rfl

theorem Fast.difference (hm : Fast T m) (hn : Fast T n) : Fast T fun a => (m a - n a : ℤ) :=
  (((Fast.const 2).mulNat (hm.subNat hn)).addNat (((Fast.const 2).mulNat (hn.subNat hm)).subNat (.const 1))).ofToNat
    fun _ => by simp only [toNat_int, toNat_nat]; omega

@[fast_rule] theorem Fast.intCast (hn : Fast T n) : Fast T fun a => (n a : ℤ) := (hn.difference (.const 0)).congr fun _ => by omega
@[fast_rule] theorem Fast.natAbs (hx : Fast T x) : Fast T fun a => (x a).natAbs :=
  ((hx.toNat.addNat (.const 1)).divNat (.const 2)).congr fun _ => by rw [toNat_int]; omega
@[fast_rule] theorem Fast.intToNat (hx : Fast T x) : Fast T fun a => (x a).toNat :=
  (Fast.ite (.eq (hx.toNat.modNat (.const 2)) (.const 0)) hx.natAbs (.const 0)).congr fun _ => by
    simp only [toNat_int]; split_ifs <;> omega
@[fast_rule] theorem Fast.negInt (hx : Fast T x) : Fast T fun a => -x a :=
  ((hx.natAbs.subNat hx.intToNat).difference hx.intToNat).congr fun _ => by omega
@[fast_rule] theorem Fast.addInt (hx : Fast T x) (hy : Fast T y) : Fast T fun a => x a + y a :=
  ((hx.intToNat.addNat hy.intToNat).difference (hx.negInt.intToNat.addNat hy.negInt.intToNat)).congr fun _ => by omega
@[fast_rule] theorem Fast.subInt (hx : Fast T x) (hy : Fast T y) : Fast T fun a => x a - y a := hx.addInt hy.negInt
@[fast_rule] theorem Fast.mulInt (hx : Fast T x) (hy : Fast T y) : Fast T fun a => x a * y a := by
  have scale {n : α → ℕ} (hn : Fast T n) : Fast T fun a => x a * n a :=
    ((hx.intToNat.mulNat hn).difference (hx.negInt.intToNat.mulNat hn)).congr fun _ => by
      rw [Nat.cast_mul, Nat.cast_mul, ← sub_mul, Int.toNat_sub_toNat_neg]
  exact ((scale hy.intToNat).subInt (scale hy.negInt.intToNat)).congr fun _ => by rw [← mul_sub, Int.toNat_sub_toNat_neg]
@[fast_rule] theorem FastDec.leInt (hx : Fast T x) (hy : Fast T y) : FastDec T fun a => x a ≤ y a :=
  (FastDec.eq (hx.subInt hy).intToNat (.const 0)).congr fun _ => by omega
@[fast_rule] theorem FastDec.ltInt (hx : Fast T x) (hy : Fast T y) : FastDec T fun a => x a < y a :=
  (FastDec.leInt hy hx).not.congr fun _ => by omega

/-- A case distinction over a fixed finite type. -/
theorem Fast.cases {X : Type} [Fintype X] (v : α → X) (f : ∀ a, X → β a) (test : ∀ u, FastDec T fun a => v a = u)
    (h : ∀ u, Fast T fun a => f a u) : Fast T fun a => f a (v a) := by
  classical
  have part (l : List X) : Fast T fun a => if v a ∈ l then Option.some (f a (v a)) else .none := by
    induction l with
    | nil => exact Fast.none.congr fun _ => by simp
    | cons u l ih => exact (Fast.ite (test u) (h u).some ih).congr fun a => by by_cases eq : v a = u <;> simp [eq]
  exact .of_some ((part Finset.univ.toList).congr fun _ => by simp)

/-- An array of a fixed length. -/
theorem Fast.lamConst {k : ℕ} {f : ∀ a, Fin k → β a} (h : ∀ i, Fast T fun a => f a i) : Fast T f := by
  induction k with
  | zero => exact .emptyArray
  | succ k ih =>
    exact ((Fast.const k).snoc (ih (f := fun a i => f a i.castSucc) fun _ => h _) (h (Fin.last k))).congr
      fun a => (Fin.snoc_init_self (f a)).symm

theorem FastDec.forallConst {k : ℕ} {p : α → Fin k → Prop} (h : ∀ i, FastDec T fun a => p a i) : FastDec T fun a => ∀ i, p a i := by
  induction k with
  | zero => exact (FastDec.const True).congr fun _ => by simp
  | succ k ih => exact ((h 0).and (ih (p := fun a i => p a i.succ) fun _ => h _)).congr fun _ => Fin.forall_fin_succ

end Complexity.WordRAM
