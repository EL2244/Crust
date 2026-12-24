import NumberPartitioning.Background.Arithmetic

/-! # Comparing integers

A circuit holds an integer as its residue modulo a number `q` that is more than twice as large. The integer is then the
representative of least absolute value, `ZMod.valMinAbs`. -/

noncomputable section
namespace NumberPartitioning
open Complexity Cryptography
variable {X : Type} [Bits X] {m q s : ℕ} [NeZero q] {f : X → ZMod q}

theorem valMinAbs_intCast {z : ℤ} (small : 2 * z.natAbs < q) : (z : ZMod q).valMinAbs = z :=
  (ZMod.valMinAbs_spec _ z).2 ⟨rfl, by omega, by omega⟩

theorem hasTest_le_val (c : ℕ) (hq : q ≤ 2 ^ m) (hf : HasCirc f s) :
    HasTest (fun x => c ≤ (f x).val) (s + opCost m + 2 * m + 1) := by
  by_cases trivial : c = 0 ∨ q < c
  · exact ((HasTest.const (c := c = 0)).mono (Nat.zero_le _)).congr fun x => by have := (f x).val_lt; omega
  have quotient := hasCirc_rescale (a := 1) (b := 0) (d := c) hq hq Nat.one_le_two_pow (Nat.zero_le _) (by omega) hf
  refine ((HasTest.eq quotient (hasCirc_wiring (.const 0))).not.mono (by have := len_zmod_le hq; omega)).congr fun x => ?_
  rw [← ZMod.val_eq_zero, ZMod.val_natCast, mul_one, add_zero,
    Nat.mod_eq_of_lt ((Nat.div_le_self _ _).trans_lt (f x).val_lt), Nat.div_eq_zero_iff]
  omega

/-- Adding about `q / 2` turns a comparison of integers into one of natural numbers. -/
theorem hasTest_le_valMinAbs {c : ℤ} (hq : q ≤ 2 ^ m) (hf : HasCirc f s) :
    HasTest (fun x => c ≤ (f x).valMinAbs) (s + opCost m + opCost m + 2 * m + 1) := by
  obtain ⟨half, eq⟩ : ∃ half, half = (q - 1) / 2 := ⟨_, rfl⟩
  refine (hasTest_le_val (c + half).toNat hq (hasCirc_add hq hf (hasCirc_wiring (.const (half : ZMod q))))).congr fun x => ?_
  obtain ⟨lower, upper⟩ := (f x).valMinAbs_mem_Ioc
  have value := ZMod.val_intCast (n := q) ((f x).valMinAbs + half)
  rw [Int.emod_eq_of_lt (by omega) (by omega), Int.cast_add, Int.cast_natCast, ZMod.coe_valMinAbs] at value
  omega

end NumberPartitioning
