import Forms.Keccak
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.ZMod.Basic

/-! KECCAK-p[1600, n] on states over the field of two elements, where `s (y, z) x` is `A[x, y, z]`. -/
namespace Words.Field
open Standards Standards.Fips202 Agree.Keccak

abbrev State := ZMod 5 × ZMod 64 → ZMod 5 → ZMod 2

/-- An element of the field as a bit. -/
def bit (a : ZMod 2) : Bool := a = 1

theorem bit_add : ∀ a b, bit (a + b) = (bit a ^^ bit b) := by decide
theorem bit_mul : ∀ a b, bit (a * b) = (bit a && bit b) := by decide
theorem bit_ite : ∀ b : Bool, bit (if b then 1 else 0) = b := by decide
theorem bit_zero : bit 0 = false := rfl
theorem bit_one : bit 1 = true := rfl

def cube (s : State) : Cube := fun x y z => bit (s (y, z) x)

theorem round_eq {s t b o : State} {off : ZMod 5 → ZMod 5 → ZMod 64} {i : ℕ} (hi : i < 24)
    (hoff : ∀ x < 5, ∀ y < 5, off (x : ℕ) (y : ℕ) = (offsets.getD (x + 5 * y) 0 : ℕ))
    (ht : ∀ y z x, t (y, z) x = s (y, z) x + (∑ y, s (y, z) (x - 1) + ∑ y, s (y, z - 1) (x + 1)))
    (hb : ∀ y z x, b (y, z) x = t (x, z - off (x + 3 * y) x) (x + 3 * y))
    (ho : ∀ y z x, o (y, z) x = b (y, z) x + (b (y, z) (x + 1) + 1) * b (y, z) (x + 2) +
      if (constants.getD i 0).testBit (64 * (5 * y.val + x.val) + z.val) then 1 else 0) :
    arr (cube o) = Rnd (arr (cube s)) i := by
  have c5 (n : ℕ) : ((n % 5 : ℕ) : ZMod 5) = n := ZMod.natCast_mod n 5
  have c64 (z : ℕ) {r : ℕ} (h : r < 64) : (((z + 64 - r) % 64 : ℕ) : ZMod 64) = z - r := by
    rw [ZMod.natCast_mod, Nat.cast_sub (by omega), Nat.cast_add, ZMod.natCast_self, add_zero]
  have e1 : arr (theta (cube s)) = arr (cube t) := arr_congr fun x _ y _ z _ => by
    have sum (f : ZMod 5 → ZMod 2) : ∑ y, f y = f 0 + f 1 + f 2 + f 3 + f 4 := Fin.sum_univ_five f
    have four : ((x + 4 : ℕ) : ZMod 5) = x - 1 := by rw [Nat.cast_add, sub_eq_add_neg]; rfl
    simp only [theta, parity, cube, ht, sum, bit_add, c5, c64 z (show 1 < 64 by omega), four]
    push_cast; rfl
  have e2 : arr (pi (rho (cube t))) = arr (cube b) := arr_congr fun x hx y _ z _ => by
    have := hoff ((x + 3 * y) % 5) (by omega) x hx
    simp only [pi, rho, cube, hb, c64 z (offsets_lt _ (show (x + 3 * y) % 5 + 5 * x < 25 by omega)), ← this, c5]
    push_cast; rfl
  rw [Rnd, ← theta_eq, e1, ← rho_eq, ← pi_eq, e2, ← chi_eq, ← iota_eq _ hi]
  refine arr_congr fun x hx y hy z hz => ?_
  have lt : ∀ i < 24, constants.getD i 0 < 2 ^ 64 := by decide
  have e : (constants.getD i 0).testBit (64 * (5 * y + x) + z) =
      (decide (x = 0 ∧ y = 0) && (constants.getD i 0).testBit z) := by
    by_cases h : x = 0 ∧ y = 0
    · simp [h]
    · rw [Nat.testBit_lt_two_pow ((lt i hi).trans_le (Nat.pow_le_pow_right (by decide) (by omega)))]; simp [h]
  simp only [iota, chi, cube, ho, bit_add, bit_mul, bit_ite, bit_one, c5, ZMod.val_cast_of_lt hx, ZMod.val_cast_of_lt hy,
    ZMod.val_cast_of_lt hz, e, Bool.xor_true]
  push_cast
  split <;> simp [*]

/-- The state after `n` rounds. -/
def keccakP (n : ℕ) (s : State) : State :=
  let S := KECCAK_p 1600 n (.ofFn fun i => bit (s ((i / 320 : ℕ), (i % 64 : ℕ)) (i / 64 % 5 : ℕ)))
  fun r x => if S.toList.getD (64 * (5 * r.1.val + x.val) + r.2.val) false then 1 else 0

/-- How a form on such states is shown equal to `keccakP`. -/
theorem eq_keccakP {n s t} (h : string (cube t) = KECCAK_p 1600 n (string (cube s))) : t = keccakP n s := by
  have v : (.ofFn fun i => bit (s ((i / 320 : ℕ), (i % 64 : ℕ)) (i / 64 % 5 : ℕ))) = string (cube s) := rfl
  rw [keccakP, v, ← h]
  funext ⟨y, z⟩ x
  have := y.val_lt; have := z.val_lt; have := x.val_lt
  have e : ∀ a : ZMod 2, a = if bit a then 1 else 0 := by decide
  refine (e _).trans (congrArg (fun b : Bool => if b then (1 : ZMod 2) else 0) ?_)
  dsimp only
  rw [← List.getElem_eq_getD (h := by simp; omega), Vector.getElem_toList, getElem_string, cube,
    show (64 * (5 * y.val + x.val) + z.val) / 64 % 5 = x.val by omega,
    show (64 * (5 * y.val + x.val) + z.val) / 320 = y.val by omega,
    show (64 * (5 * y.val + x.val) + z.val) % 64 = z.val by omega]
  simp only [ZMod.natCast_zmod_val]

end Words.Field
