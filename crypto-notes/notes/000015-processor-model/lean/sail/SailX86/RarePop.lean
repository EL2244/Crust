import SailX86.BMul
import SailX86.KBase
/-! # popcnt -/
noncomputable section
namespace SailX86
open Sail Sail.ConcurrencyInterfaceV1 _root_.X86 _root_.X86.Functions Register Isa Isa.Core Isa.X86 Isa.X86.Dec

variable {T : Setup}
set_option maxHeartbeats 400000
set_option maxRecDepth 20000
def fieldSum (w : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, x => x % 2 ^ w + fieldSum w n (x / 2 ^ w)
def evenMask (w : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => 2 ^ (2 * w) * evenMask w n + (2 ^ w - 1)
def pairStep (w n x : Nat) : Nat := (x &&& evenMask w n) + (x >>> w &&& evenMask w n)
theorem and_mask (w n x : Nat) : x &&& evenMask w (n + 1) = 2 ^ (2 * w) * (x / 2 ^ (2 * w) &&& evenMask w n) + x % 2 ^ w := by
  have a : 2 ^ w ≤ 2 ^ (2 * w) := Nat.pow_le_pow_right (by omega) (by omega)
  have b := Nat.two_pow_pos w
  have c := Nat.mod_lt x b
  apply Nat.eq_of_testBit_eq; intro i
  rw [evenMask, Nat.testBit_and, Nat.testBit_two_pow_mul_add _ (by omega), Nat.testBit_two_pow_mul_add _ (by omega)]
  split
  · rw [Nat.testBit_two_pow_sub_one, Nat.testBit_mod_two_pow, Bool.and_comm]
  · rw [Nat.testBit_and, Nat.testBit_div_two_pow]; congr 2; omega
theorem pair_succ (w n x : Nat) : pairStep w (n + 1) x = 2 ^ (2 * w) * pairStep w n (x / 2 ^ (2 * w)) + (x % 2 ^ w + x / 2 ^ w % 2 ^ w) := by
  simp only [pairStep, and_mask, Nat.shiftRight_eq_div_pow, Nat.mul_add]
  rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul x, Nat.mul_comm (2 ^ w)]; omega
theorem pair_facts {w : Nat} (h : 0 < w) (n x : Nat) : fieldSum (2 * w) n (pairStep w n x) = fieldSum w (2 * n) x ∧ pairStep w n x < 2 ^ (2 * w * n) := by
  induction n generalizing x with
  | zero => simp [fieldSum, pairStep, evenMask]
  | succ n ih =>
    have b := Nat.two_pow_pos w
    have a : 2 * 2 ^ w ≤ 2 ^ (2 * w) := by rw [← Nat.pow_succ']; exact Nat.pow_le_pow_right (by omega) (by omega)
    have l : x % 2 ^ w + x / 2 ^ w % 2 ^ w < 2 ^ (2 * w) := by have := Nat.mod_lt x b; have := Nat.mod_lt (x / 2 ^ w) b; omega
    obtain ⟨i1, i2⟩ := ih (x / 2 ^ (2 * w))
    rw [pair_succ]
    constructor
    · rw [fieldSum, Nat.mul_add_mod, Nat.mod_eq_of_lt l, Nat.mul_add_div (by omega), Nat.div_eq_of_lt l, Nat.add_zero, i1, show 2 * (n + 1) = 2 * n + 1 + 1 from rfl, fieldSum, fieldSum,
        Nat.div_div_eq_div_mul, ← Nat.pow_add, ← Nat.two_mul, Nat.add_assoc]
    · rw [Nat.mul_succ, Nat.pow_add, Nat.mul_comm (2 ^ (2 * w * n))]
      exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left l _) (Nat.mul_le_mul_left _ i2)
theorem pair_bv (x : W) (w n : Nat) (m : W) (h : 0 < w) (e : 2 * w * n = 64) (hm : m.toNat = evenMask w n) :
    fieldSum (2 * w) n ((x &&& m) + (x >>> w &&& m)).toNat = fieldSum w (2 * n) x.toNat := by
  have := pair_facts h n x.toNat
  rw [e] at this
  rw [BitVec.toNat_add, BitVec.toNat_and, BitVec.toNat_and, BitVec.toNat_ushiftRight, hm, ← pairStep, Nat.mod_eq_of_lt this.2, this.1]
theorem pop_sum (n x : Nat) : popAux n x = fieldSum 1 n x ∧ popAux n x ≤ n := by
  induction n generalizing x with
  | zero => exact ⟨rfl, Nat.le_refl _⟩
  | succ n ih => have := ih (x / 2); simp only [popAux, fieldSum, Nat.pow_one]; omega
theorem pop_spec (x : W) : popcount x σ = .ok (popAux 64 x.toNat) σ := by
  have s (y : W) : y.toNat = fieldSum 64 1 y.toNat := by have := y.isLt; simp only [fieldSum]; omega
  have b := (pop_sum 64 x.toNat).2
  refine WP.eq ?_
  unfold popcount
  simp only [zero_extend, Sail.BitVec.zeroExtend, BitVec.setWidth_eq, Sail.shiftr, BitVec.toNatInt]
  rw [s (_ + _), pair_bv _ 32 1 _ (by decide) rfl (by decide), pair_bv _ 16 2 _ (by decide) rfl (by decide), pair_bv _ 8 4 _ (by decide) rfl (by decide), pair_bv _ 4 8 _ (by decide) rfl (by decide),
    pair_bv _ 2 16 _ (by decide) rfl (by decide), pair_bv _ 1 32 _ (by decide) rfl (by decide), ← (pop_sum 64 _).1]
  generalize popAux 64 x.toNat = c at *
  sail_run; sail_rfl
theorem op_pop (y : W) : Op.eval .popcnt y b c = to_bits_truncate (popAux 64 y.toNat : Int) := by rw [trunc_int, BitVec.ofInt_natCast]; rfl
theorem Regs.pop {d : Nat} {v v' z : W} {f : BitVec 1} (hr : Regs reg σ) (hd : d < 16) (e : v = v') (ez : z = f.setWidth 64) :
    Regs (upd (upd (upd (upd (upd reg d v) Loc.cf 0#64) Loc.of 0#64) Loc.sf 0#64) Loc.zf z)
      (SailX86.setG (SailX86.set (SailX86.set (SailX86.set (SailX86.set (SailX86.set (SailX86.set σ OF 0#1) SF 0#1) AF 0#1) CF 0#1) PF 0#1) ZF f) d v') := by
  subst e ez; regs_vals <;> rfl
attribute [local irreducible] popAux
theorem popcntF (bs h) (H : hd bs = some h) (ok : (!h.o66 && !h.f2 && h.f3 && h.op == 0x0f#8 && bs.getD h.k 0#8 == 0xb8#8 && bs.length == (h.rm bs (h.k + 1)).fin) = true) :
    Executes bs [.popcnt] (sI .popcnt [.r (reg4 h.r (regF bs (h.k + 1))) h.os, (h.rm bs (h.k + 1)).op h.os]) := by
  k_hd
  obtain ⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, o⟩, hl⟩ := ok
  generalize hR : rmo x b bs (k + 1) 1 = R at *
  k_open
  have ft : get σ has_popcnt = true := F .popcnt (.head _)
  have hd := reg4_lt r ((bs.getD (k + 1) 0#8).extractLsb' 3 3)
  rm_cases <;> cases w
  all_goals
    k_sem [ternary, Option.isNone_some]
    open_access
    sail_run [hc.long, p, o, ft] using [sc] until [fetch_modrm]
    run_rm [] using [pop_spec]
    post_plain
    refine Regs.pop (by sail_inv) hd ?_ ?_ <;> simp (disch := omega) only [op_pop, b_eqz, zb_wide, Nat.mul_zero, slice_zero, hr.g _ (reg4_lt ..), BitVec.setWidth_eq]

end SailX86
