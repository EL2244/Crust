import SailX86.Vec
/-! # Sail's count of the set bits -/
noncomputable section
namespace SailX86
open Sail Sail.ConcurrencyInterfaceV1 _root_.X86 _root_.X86.Functions Register Isa Isa.Core Isa.X86 Isa.X86.Dec

variable {T : Setup}
set_option maxHeartbeats 2000000
set_option maxRecDepth 20000
/-- in each of n blocks of 2 w bits, the sum of the halves -/
def popStep (w : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, x => x % 2 ^ w + x / 2 ^ w % 2 ^ w + 2 ^ (2 * w) * popStep w n (x / 2 ^ (2 * w))
def popMask (w : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => (2 ^ w - 1) + 2 ^ (2 * w) * popMask w n
/-- the sum of n digits of w bits -/
def digitSum (w : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, x => x % 2 ^ w + digitSum w n (x / 2 ^ w)
theorem pop_pow (w : Nat) : 2 ^ (2 * w) = 2 ^ w * 2 ^ w := by rw [Nat.two_mul, Nat.pow_add]
theorem and_popMask (w n x : Nat) : x &&& popMask w (n + 1) = x % 2 ^ w + 2 ^ (2 * w) * (x / 2 ^ (2 * w) &&& popMask w n) := by
  have p := Nat.two_pow_pos w
  have l : 2 ^ w - 1 < 2 ^ (2 * w) := by have := Nat.pow_le_pow_right (n := 2) (by omega) (show w ≤ 2 * w by omega); omega
  rw [← Nat.mod_add_div (x &&& popMask w (n + 1)) (2 ^ (2 * w)), Nat.and_mod_two_pow, Nat.and_div_two_pow, popMask, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt l,
    Nat.add_mul_div_left _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt l, Nat.zero_add, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (by omega))]
theorem popStep_eq (w n x : Nat) : (x &&& popMask w n) + (x / 2 ^ w &&& popMask w n) = popStep w n x := by
  induction n generalizing x with
  | zero => simp [popMask, popStep]
  | succ n ih => rw [and_popMask, and_popMask, popStep, ← ih, Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, Nat.mul_comm (2 ^ w), Nat.mul_add]; omega
theorem pop_half (w x : Nat) (h : 0 < w) : x % 2 ^ w + x / 2 ^ w % 2 ^ w < 2 ^ (2 * w) := by
  have p := Nat.two_pow_pos w
  have := Nat.mod_lt x p; have := Nat.mod_lt (x / 2 ^ w) p
  have : 2 ^ w * 2 ≤ 2 ^ w * 2 ^ w := Nat.mul_le_mul_left _ (Nat.one_lt_two_pow (by omega))
  rw [pop_pow]; omega
theorem popStep_lt (w n x : Nat) (h : 0 < w) : popStep w n x < 2 ^ (2 * w * n) := by
  induction n generalizing x with
  | zero => simp [popStep]
  | succ n ih =>
    have := pop_half w x h; have := Nat.mul_le_mul_left (2 ^ (2 * w)) (ih (x / 2 ^ (2 * w)))
    rw [popStep, Nat.mul_succ, Nat.pow_add, Nat.mul_comm (2 ^ (2 * w * n))]; rw [Nat.mul_succ] at this; omega
theorem digitSum_step (w n x : Nat) (h : 0 < w) : digitSum (2 * w) n (popStep w n x) = digitSum w (2 * n) x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    have l := pop_half w x h
    rw [popStep, digitSum, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt l, Nat.add_mul_div_left _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt l, Nat.zero_add, ih,
      show 2 * (n + 1) = 2 * n + 1 + 1 by omega, digitSum, digitSum, Nat.div_div_eq_div_mul, ← pop_pow, Nat.add_assoc]
theorem digitSum_one (n x : Nat) : digitSum 1 n x = popAux n x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => rw [digitSum, popAux, ih]
theorem popAux_le (n k x : Nat) (h : x < 2 ^ k) : popAux n x ≤ k := by
  induction n generalizing x k with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    cases k with
    | zero => obtain rfl : x = 0 := by simpa using h
              simpa [popAux] using ih 0 0 h
    | succ k => have := ih k (x / 2) (by rw [Nat.pow_succ] at h; omega); rw [popAux]; omega
def swar (w : Nat) (m x : W) : W := (x &&& m) + ((x >>> w) &&& m)
theorem swar_nat (w n : Nat) {m : Nat} (x : W) (h : 0 < w) (e : 2 * w * n = 64) (hm : m = popMask w n) : (swar w (BitVec.ofNat 64 m) x).toNat = popStep w n x.toNat := by
  subst hm
  have a : popMask w n < 2 ^ 64 := by
    rw [← e]; clear e
    induction n with
    | zero => simp [popMask]
    | succ n ih =>
      have := Nat.pow_le_pow_right (n := 2) (by omega) (show w ≤ 2 * w by omega); have := Nat.two_pow_pos w; have := Nat.mul_le_mul_left (2 ^ (2 * w)) ih
      rw [popMask, Nat.mul_succ, Nat.pow_add, Nat.mul_comm (2 ^ (2 * w * n))]; rw [Nat.mul_succ] at this; omega
  rw [swar, BitVec.toNat_add, BitVec.toNat_and, BitVec.toNat_and, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.mod_eq_of_lt a, Nat.shiftRight_eq_div_pow, popStep_eq]
  have := popStep_lt w n x.toNat h
  rw [e] at this; exact Nat.mod_eq_of_lt this
theorem swar_pop (x : W) : (swar 32 0x00000000ffffffff#64 (swar 16 0x0000ffff0000ffff#64 (swar 8 0x00ff00ff00ff00ff#64 (swar 4 0x0f0f0f0f0f0f0f0f#64
    (swar 2 0x3333333333333333#64 (swar 1 0x5555555555555555#64 x)))))).toNat = popAux 64 x.toNat := by
  have d (y : W) : y.toNat = digitSum (2 * 32) 1 y.toNat := (Nat.mod_eq_of_lt y.isLt).symm
  rw [d, swar_nat 32 1 _ (by omega) rfl (by decide), digitSum_step _ _ _ (by omega), swar_nat 16 2 _ (by omega) rfl (by decide), digitSum_step 16 _ _ (by omega), swar_nat 8 4 _ (by omega) rfl (by decide), digitSum_step 8 _ _ (by omega),
    swar_nat 4 8 _ (by omega) rfl (by decide), digitSum_step 4 _ _ (by omega), swar_nat 2 16 _ (by omega) rfl (by decide), digitSum_step 2 _ _ (by omega), swar_nat 1 32 _ (by omega) rfl (by decide), digitSum_step 1 _ _ (by omega), digitSum_one]
@[sail_spec] theorem popcount_spec {n : Nat} (v : BitVec n) (h : n ≤ 64) : popcount v σ = .ok (popAux 64 v.toNat) σ := by
  have e := swar_pop (v.setWidth 64)
  rw [BitVec.toNat_setWidth_of_le h] at e
  have l := popAux_le 64 n _ v.isLt
  simp only [swar] at e
  refine WP.eq ?_
  sail_run [e]
  sail_rfl

end SailX86
