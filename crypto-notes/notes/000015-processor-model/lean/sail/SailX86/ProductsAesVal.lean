import SailX86.ArBase
import SailX86.PBase
import SailX86.ProductsAesBox
/-! # A round of AES, column by column -/
noncomputable section
namespace SailX86
open Sail Sail.ConcurrencyInterfaceV1 _root_.X86 _root_.X86.Functions Register Isa Isa.Core Isa.X86 Isa.X86.Dec

variable {T : Setup}
set_option maxHeartbeats 400000
set_option maxRecDepth 20000

theorem cat4 (a b c d : BitVec 8) : (d ++ (c ++ (b ++ a))).toNat = a.toNat ||| b.toNat <<< 8 ||| c.toNat <<< 16 ||| d.toNat <<< 24 := by
  have (p q u v : Nat) : p ||| (q ||| (u ||| v)) = v ||| u ||| q ||| p := by ac_rfl
  rw [BitVec.toNat_append, BitVec.toNat_append, BitVec.toNat_append]; exact this ..
theorem mix_def (x : BitVec 32) : aes_mix_column x =
    (gf2p8_mul (x.extractLsb' 0 8) 3#8 ^^^ (x.extractLsb' 8 8 ^^^ (x.extractLsb' 16 8 ^^^ gf2p8_mul (x.extractLsb' 24 8) 2#8))) ++
    ((x.extractLsb' 0 8 ^^^ (x.extractLsb' 8 8 ^^^ (gf2p8_mul (x.extractLsb' 16 8) 2#8 ^^^ gf2p8_mul (x.extractLsb' 24 8) 3#8))) ++
    ((x.extractLsb' 0 8 ^^^ (gf2p8_mul (x.extractLsb' 8 8) 2#8 ^^^ (gf2p8_mul (x.extractLsb' 16 8) 3#8 ^^^ x.extractLsb' 24 8))) ++
    (gf2p8_mul (x.extractLsb' 0 8) 2#8 ^^^ (gf2p8_mul (x.extractLsb' 8 8) 3#8 ^^^ (x.extractLsb' 16 8 ^^^ x.extractLsb' 24 8))))) := rfl
theorem mix_eq (x : BitVec 32) : (Op.eval (.mixColumn false) (x.setWidth 64) 0 0).setWidth 32 = aes_mix_column x := by
  have b (k) (h : k < 4) : (x.setWidth 64).toNat >>> (8 * k) % 256 = (x.extractLsb' (8 * k) 8).toNat := by
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans x.isLt (by decide))]; rfl
  have e : GF8.mix 2 3 1 1 (x.setWidth 64).toNat = (aes_mix_column x).toNat := by
    simp (disch := omega) only [GF8.mix, Nat.reduceAdd, Nat.reduceMod, b, gf_small]
    rw [mix_def, cat4]
    simp only [BitVec.toNat_xor, Nat.reduceMul, Nat.shiftLeft_zero]
    have r (p0 q0 p1 q1 p2 q2 p3 q3 a0 a1 a2 a3 : Nat) : (p0 ^^^ q1 ^^^ a2 ^^^ a3) ||| (p1 ^^^ q2 ^^^ a3 ^^^ a0) <<< 8 ||| (p2 ^^^ q3 ^^^ a0 ^^^ a1) <<< 16 ||| (p3 ^^^ q0 ^^^ a1 ^^^ a2) <<< 24 =
        (p0 ^^^ (q1 ^^^ (a2 ^^^ a3))) ||| (a0 ^^^ (p1 ^^^ (q2 ^^^ a3))) <<< 8 ||| (a0 ^^^ (a1 ^^^ (p2 ^^^ q3))) <<< 16 ||| (q0 ^^^ (a1 ^^^ (a2 ^^^ p3))) <<< 24 := by
      rw [show p0 ^^^ q1 ^^^ a2 ^^^ a3 = p0 ^^^ (q1 ^^^ (a2 ^^^ a3)) by ac_rfl, show p1 ^^^ q2 ^^^ a3 ^^^ a0 = a0 ^^^ (p1 ^^^ (q2 ^^^ a3)) by ac_rfl,
        show p2 ^^^ q3 ^^^ a0 ^^^ a1 = a0 ^^^ (a1 ^^^ (p2 ^^^ q3)) by ac_rfl, show p3 ^^^ q0 ^^^ a1 ^^^ a2 = q0 ^^^ (a1 ^^^ (a2 ^^^ p3)) by ac_rfl]
    with_reducible exact r ..
  simp only [Op.eval, Bool.false_eq_true, if_false, e]
  apply BitVec.eq_of_toNat_eq; have := (aes_mix_column x).isLt; simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega
/-- column j of the states after ShiftRows and SubBytes -/
def aesCol (s : BitVec n) (j : Nat) : BitVec 32 :=
  let y := fun r => aes_sbox (s.extractLsb' ((j / 4 * 16 + (4 * ((j % 4 + r) % 4) + r)) * 8) 8)
  y 3 ++ (y 2 ++ (y 1 ++ y 0))
theorem sub_eq (x : BitVec 128) : aes_sub_bytes x = lanes 128 8 fun i => aes_sbox (x.extractLsb' (i * 8) 8) := by
  unfold aes_sub_bytes; id_open
  refine id_lanes _ rfl fun r j hj => ?_
  refine (p_upd r _ _ (by omega) (by omega) rfl ?_)
  rw [Int.toNat_natCast, velem_eq _ (by omega)]; exact BitVec.setWidth_eq _
theorem col_eq (x : BitVec 128) (c : Nat) (h : c < 4) : (aes_sub_bytes (aes_shift_rows x)).extractLsb' (c * 32) 32 = aesCol x c := by
  refine ext_bytes' (n := 32) rfl fun t ht => ?_
  rw [slice_slice _ (by omega), show c * 32 + 8 * t = (c * 4 + t) * 8 by omega, sub_eq, slice_lanes (by omega)]
  rcases (by omega : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3) with rfl | rfl | rfl | rfl <;> rcases (by omega : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3) with rfl | rfl | rfl | rfl <;>
    simp (disch := omega) only [aesCol, aes_shift_rows, velem_eq, slice_app_lo, slice_app_hi, slice_whole, Nat.reduceMul, Nat.reduceSub, Nat.reduceAdd, Nat.reduceDiv, Nat.reduceMod]
theorem mixes_eq (x : BitVec 128) (c : Nat) (h : c < 4) : (aes_mix_columns x).extractLsb' (c * 32) 32 = aes_mix_column (x.extractLsb' (c * 32) 32) := by
  unfold aes_mix_columns
  rcases (by omega : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3) with rfl | rfl | rfl | rfl <;>
    simp (disch := omega) only [slice_app_lo, slice_app_hi, slice_whole, Nat.reduceMul, Nat.reduceSub, Nat.reduceAdd] <;> rfl
theorem round_lanes {n : Nat} (op) (s k : BitVec n) : avx_aes_round op s k = lanes n 128 fun i => aes_round op (s.extractLsb' (i * 128) 128) (k.extractLsb' (i * 128) 128) := by
  unfold avx_aes_round; id_open
  refine id_lanes _ (count_nat _) fun r j _ => ?_
  refine (p_upd r _ _ (by omega) (by omega) rfl ?_)
  rw [Int.toNat_natCast, velem_eq _ (by omega), velem_eq _ (by omega)]; exact BitVec.setWidth_eq _
theorem col_lane {n j : Nat} (s : BitVec n) : aesCol (s.extractLsb' (j / 4 * 128) 128) (j % 4) = aesCol s j := by
  have (r) (h : r < 4) : (s.extractLsb' (j / 4 * 128) 128).extractLsb' ((j % 4 / 4 * 16 + (4 * ((j % 4 % 4 + r) % 4) + r)) * 8) 8 = s.extractLsb' ((j / 4 * 16 + (4 * ((j % 4 + r) % 4) + r)) * 8) 8 := by
    rw [slice_slice _ (by omega)]; congr 1; omega
  simp (disch := omega) only [aesCol, this]
theorem slice_round {n j : Nat} (last : Bool) (s k : BitVec n) (hn : n % 128 = 0) (h : j < n / 32) :
    (avx_aes_round (if last then .AES_EncLast else .AES_Enc) s k).extractLsb' (j * 32) 32 = (if last then aesCol s j else aes_mix_column (aesCol s j)) ^^^ k.extractLsb' (j * 32) 32 := by
  rw [round_lanes, show j * 32 = j / 4 * 128 + j % 4 * 32 by omega, ← slice_slice (m := 128) _ (by omega), slice_lanes (by omega)]
  cases last <;> simp only [Bool.false_eq_true, if_true, if_false, aes_round, aesenc, aesenclast, ar_slice_xor] <;> rw [slice_slice k (by omega)]
  · rw [mixes_eq _ _ (by omega), col_eq _ _ (by omega), col_lane]
  · rw [col_eq _ _ (by omega), col_lane]
theorem box_eval (y : BitVec 8) : Op.eval (.sbox false) (y.setWidth 64) 0 0 = (aes_sbox y).setWidth 64 := by
  have := y.isLt
  simp only [Op.eval, Bool.false_eq_true, if_false, BitVec.toNat_setWidth, show y.toNat % 2 ^ 64 % 256 = y.toNat by omega, sbox_eq, BitVec.ofNat_toNat]
theorem four (a b c d : BitVec 8) : a.setWidth 64 <<< 0 ||| (b.setWidth 64 <<< 8 ||| (c.setWidth 64 <<< 16 ||| d.setWidth 64 <<< 24)) = (d ++ (c ++ (b ++ a))).setWidth 64 := by
  ext i hi; simp only [← BitVec.getLsbD_eq_getElem, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, BitVec.getLsbD_append, hi, decide_true, Bool.true_and]
  have := BitVec.getLsbD_of_ge a i; have := BitVec.getLsbD_of_ge b (i - 8); have := BitVec.getLsbD_of_ge c (i - 16); have := BitVec.getLsbD_of_ge d (i - 24)
  by_cases h1 : i < 8 <;> by_cases h2 : i < 16 <;> by_cases h3 : i < 24 <;> first | omega | grind
theorem col_ours {n j : Nat} {s : BitVec n} {o : Operand} (h : ∀ t, t / 16 = j / 4 → (Vec.el o 8 t).eval sym nx reg ld = (s.extractLsb' (t * 8) 8).setWidth 64) :
    (E.aesColumn false (fun k => Vec.el o 8 (j / 4 * 16 + k)) (j % 4)).eval sym nx reg ld = (aesCol s j).setWidth 64 := by
  simp (disch := omega) only [E.aesColumn, Bool.false_eq_true, if_false, ours, h, box_eval, Nat.reduceMul]
  exact four ..
theorem aes_elem {n j : Nat} {s k : BitVec n} {o : Operand} {e : E} (last : Bool) (hn : n % 128 = 0) (hj : j < n / 32)
    (h : ∀ t, t / 16 = j / 4 → (Vec.el o 8 t).eval sym nx reg ld = (s.extractLsb' (t * 8) 8).setWidth 64) (he : e.eval sym nx reg ld = (k.extractLsb' (j * 32) 32).setWidth 64) :
    ((E.xor (if last then E.aesColumn false (fun k => Vec.el o 8 (j / 4 * 16 + k)) (j % 4) else .op1 (.mixColumn false) (E.aesColumn false (fun k => Vec.el o 8 (j / 4 * 16 + k)) (j % 4))) e).eval sym nx reg ld).setWidth 32 =
      (avx_aes_round (if last then .AES_EncLast else .AES_Enc) s k).extractLsb' (j * 32) 32 := by
  rw [slice_round last s k hn hj, eval_xor, he, BitVec.setWidth_xor]
  cases last <;> simp only [Bool.false_eq_true, if_true, if_false, eval_op1, col_ours h, mix_eq] <;> simp

end SailX86
