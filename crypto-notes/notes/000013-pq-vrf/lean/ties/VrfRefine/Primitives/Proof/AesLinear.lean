import VrfRefine.Primitives.Proof.AesCipher
import Faest.Proof.CSPlain
/-! # ShiftRows and MixColumns on a word of 128 bits -/
namespace VrfRefine.Primitives.AesProof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust vrf_primitives
open Faest (B8)

theorem row_bit : ∀ m < 4, ∀ p < 128, (U128.bv aes.FIRST_ROW <<< (8 * m)).getLsbD p = decide (p / 8 % 4 = m) := by
  unfold aes.FIRST_ROW; decide +kernel
theorem row0_bit (p : ℕ) (h : p < 128) : (U128.bv aes.FIRST_ROW).getLsbD p = decide (p / 8 % 4 = 0) :=
  BitVec.shiftLeft_zero (U128.bv aes.FIRST_ROW) ▸ row_bit 0 (by omega) p h
theorem turn_bit (x : U128) (r : U32) (p : ℕ) (hr : r.val < 128) (h : p < 128) :
    (U128.bv (core.num.U128.rotate_right x r)).getLsbD p = x.bv.getLsbD ((p + r.val) % 128) := by
  show (x.bv.rotateRight r.val).getLsbD p = _
  rw [BitVec.getLsbD_rotateRight, Nat.mod_eq_of_lt hr]
  by_cases c : p < 128 - r.val
  · simp only [c, decide_true, cond_true]; exact congrArg x.bv.getLsbD (by omega)
  · simp only [c, h, decide_true, decide_false, cond_false, Bool.true_and]; exact congrArg x.bv.getLsbD (by omega)

theorem shift_rows_spec (x : U128) : aes.shift_rows x ⦃ y => ∀ j < 16, bt y.bv j = bt x.bv (src j) ⦄ := by
  unfold aes.shift_rows
  simp only [lift, bind_tc_ok]
  step as ⟨m1, _, h1⟩
  step as ⟨m2, _, h2⟩
  step as ⟨m3, _, h3⟩
  refine fun j hj => b8_ext fun i hi => ?_
  have hp : 8 * j + i < 128 := by omega
  rw [bt_bit _ _ _ hi, bt_bit _ _ _ hi]
  simp only [or_bv, and_bv, h1, h2, h3, BitVec.getLsbD_or, BitVec.getLsbD_and, row0_bit _ hp, row_bit 1 (by omega) _ hp,
    row_bit 2 (by omega) _ hp, row_bit 3 (by omega) _ hp, turn_bit x 32#u32 _ (by simp) hp, turn_bit x 64#u32 _ (by simp) hp,
    turn_bit x 96#u32 _ (by simp) hp, show (8 * j + i) / 8 = j by omega, src]
  have : j % 4 = 0 ∨ j % 4 = 1 ∨ j % 4 = 2 ∨ j % 4 = 3 := by omega
  rcases this with c | c | c | c <;> simp [c] <;> exact congrArg x.bv.getLsbD (by omega)

theorem next_row_spec (x : U128) : aes.next_row x ⦃ y => ∀ j < 16, bt y.bv j = bt x.bv (below j 1) ⦄ := by
  unfold aes.next_row
  simp only [lift, bind_tc_ok]
  step as ⟨a, _, h1⟩
  step as ⟨b, _, h2⟩
  refine fun j hj => b8_ext fun i hi => ?_
  have hp : 8 * j + i < 128 := by omega
  rw [bt_bit _ _ _ hi, bt_bit _ _ _ hi]
  simp only [or_bv, and_bv, not_bv, h1, h2, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_shiftLeft,
    BitVec.getLsbD_ushiftRight, row0_bit _ (by omega : 8 * j + i - 24 < 128), below]
  by_cases c : j % 4 = 3
  · have : (decide (8 + (8 * j + i) < 128) && !(U128.bv aes.FIRST_ROW).getLsbD (8 + (8 * j + i))) = false := by
      by_cases d : 8 + (8 * j + i) < 128
      · rw [row0_bit _ d]; simp; omega
      · simp [d]
    simp [this, hp, show ¬ 8 * j + i < 24 by omega, show (8 * j + i - 24) / 8 % 4 = 0 by omega]
    exact congrArg x.bv.getLsbD (by omega)
  · have : 8 * j + i < 24 ∨ (8 * j + i - 24) / 8 % 4 ≠ 0 := by omega
    rw [row0_bit _ (by omega), show 8 * (4 * (j / 4) + (j % 4 + 1) % 4) + i = 8 + (8 * j + i) by omega]
    rcases this with d | d <;>
      simp only [d, show 8 + (8 * j + i) < 128 by omega, show ¬ (8 + (8 * j + i)) / 8 % 4 = 0 by omega] <;> simp

theorem ones_bit : ∀ p < 128, (U128.bv 1334440654591915542993625911497130241#u128).getLsbD p = decide (p % 8 = 0) ∧
    (U128.bv 169473963133173273960190490760135540607#u128).getLsbD p = decide (p % 8 ≠ 7) := by decide +kernel
theorem double_bytes_spec (x : U128) : aes.double_bytes x ⦃ y => ∀ j < 16, bt y.bv j = Faest.byte 2 * bt x.bv j ⦄ := by
  unfold aes.double_bytes
  simp only [lift, bind_tc_ok]
  step as ⟨a, _, h0⟩
  step as ⟨b, _, h1⟩
  step as ⟨c1, _, h2⟩
  step as ⟨c3, _, h3⟩
  step as ⟨c4, _, h4⟩
  refine fun j hj => b8_ext fun i hi => ?_
  have hp : 8 * j + i < 128 := by omega
  have carry (s) (hs : s < 8) : ((x.bv >>> 7 &&& U128.bv 1334440654591915542993625911497130241#u128) <<< s).getLsbD (8 * j + i) =
      (decide (i = s) && (bt x.bv j).val.getLsbD 7) := by
    rw [BitVec.getLsbD_shiftLeft, BitVec.getLsbD_and, (ones_bit _ (by omega)).1, BitVec.getLsbD_ushiftRight, bt_bit _ _ _ (by omega)]
    by_cases c : i = s
    · subst c; simp [hp, Nat.add_comm 7]
    · have : 8 * j + i < s ∨ (8 * j + i - s) % 8 ≠ 0 := by omega
      rcases this with d | d <;> simp [c, d]
  have low : ((x.bv &&& U128.bv 169473963133173273960190490760135540607#u128) <<< 1).getLsbD (8 * j + i) =
      (decide (i ≠ 0) && (bt x.bv j).val.getLsbD (i - 1)) := by
    rw [BitVec.getLsbD_shiftLeft, BitVec.getLsbD_and, (ones_bit _ (by omega)).2, bt_bit _ _ _ (by omega)]
    by_cases c : i = 0
    · have : 8 * j + i < 1 ∨ (8 * j + i - 1) % 8 = 7 := by omega
      rcases this with d | d <;> simp only [d] <;> simp [c]
    · simp [c, hp, show (i - 1) % 8 ≠ 7 by omega, show 8 * j + i - 1 = 8 * j + (i - 1) by omega]
  have c0 := carry 0 (by omega)
  rw [BitVec.shiftLeft_zero] at c0
  obtain ⟨e0, e1, e2, e3, e4, e5, e6, e7⟩ := Faest.bitsEq_iff (Faest.xt_bits (bt x.bv j))
  rw [bt_bit _ _ _ hi]
  simp only [xor_bv, and_bv, h0, h1, h2, h3, h4, BitVec.getLsbD_xor, c0, carry 1 (by omega), carry 3 (by omega), carry 4 (by omega), low]
  interval_cases i <;> simp only [e0, e1, e2, e3, e4, e5, e6, e7] <;> simp

theorem mix_columns_spec (x : U128) : aes.mix_columns x ⦃ y => ∀ j < 16, bt y.bv j =
    Faest.byte 2 * bt x.bv (below j 0) + Faest.byte 3 * bt x.bv (below j 1) + bt x.bv (below j 2) + bt x.bv (below j 3) ⦄ := by
  unfold aes.mix_columns
  simp only [lift, bind_tc_ok]
  step with next_row_spec as ⟨a, ha⟩
  step with double_bytes_spec as ⟨d, hd⟩
  step with next_row_spec as ⟨a', ha'⟩
  step with next_row_spec as ⟨b, hb⟩
  step with next_row_spec as ⟨c, hc⟩
  intro j hj
  have lt (j t) : j < 16 → below j t < 16 := by unfold below; omega
  simp only [xor_bv, bt_xor, hd _ hj, ha' _ hj, hc _ hj, hb _ (lt _ _ hj), ha _ hj, ha _ (lt _ _ (lt _ _ hj))]
  rw [show below j 0 = j by unfold below; omega, show below (below j 1) 1 = below j 2 by unfold below; omega,
    show below (below j 2) 1 = below j 3 by unfold below; omega, Faest.byte_three]
  grind
end VrfRefine.Primitives.AesProof
