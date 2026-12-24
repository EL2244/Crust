import Forms.AesRounds
import Validator.Aes
/-! AES-256 round by round on strings (byte 4c + w is row w of column c), proved equal to the functions of Aes. -/
namespace ByteValidator
open Standards Standards.Fips197 Agree
namespace Fast
def xt (a : Byte) : Byte := a * 2 ^^^ if 128 ≤ a then 27 else 0
def gm (a b : Byte) : Byte := (List.range 8).foldr (fun i r => xt r ^^^ if b.1.testBit i then a else 0) 0
/-- a^254; the affine map; the box. -/
def inv8 (a : Byte) : Byte := (Nat.repeat (fun z => let s := gm z.1 z.1; (s, gm z.2 s)) 7 (a, 1)).2
def aff8 (y : Byte) : Byte := let r := fun n => Fin.ofNat 256 (y.1 * 257 / 2 ^ (8 - n)); y ^^^ r 1 ^^^ r 2 ^^^ r 3 ^^^ r 4 ^^^ 0x63
def sbox (a : Byte) : Byte := aff8 (inv8 a)
def kcol (a : Str) (t : Byte) (w : Nat) : Nat → Byte
  | 0 => a[w]! ^^^ t
  | c + 1 => a[4 * (c + 1) + w]! ^^^ kcol a t w c
/-- Round keys r and r + 1; the state after round r. -/
def keys (k : Str) : Nat → Str × Str
  | 0 => (k.take 16, k.drop 16)
  | r + 1 => let z := keys k r; (z.2, b16 fun i => kcol z.1
      (ByteValidator.sbox z.2[12 + (i % 4 + 1 - r % 2) % 4]! ^^^ Fin.ofNat 256 (if i % 4 = 0 ∧ r % 2 = 0 then 2 ^ (r / 2) else 0)) (i % 4) (i / 4))
def ast (k x : Str) : Nat → Str
  | 0 => b16 fun i => k[i]! ^^^ x[i]!
  | r + 1 => let a := ast k x r; let s := b16 fun i => ByteValidator.sbox a[(i + 4 * (i % 4)) % 16]!; let g := fun i d => s[i / 4 * 4 + (i + d) % 4]!
    let q := (keys k (r + 1)).1; b16 fun i => q[i]! ^^^ if r = 13 then s[i]! else ByteValidator.xt (g i 0 ^^^ g i 1) ^^^ (g i 1 ^^^ (g i 2 ^^^ g i 3))
def aes (k x : Str) : Str := ast k x 14
end Fast
open Fast
theorem ofFin_xor (a b : Byte) : BitVec.ofFin (w := 8) (a ^^^ b) = .ofFin a ^^^ .ofFin b :=
  BitVec.eq_of_toNat_eq (Nat.mod_eq_of_lt (Nat.xor_lt_two_pow (n := 8) a.isLt b.isLt))
@[csimp] theorem xt_eq_fast : @xt = @Fast.xt := funext (by simp only [xt, XTIMES_eq_double]; decide +kernel)
@[csimp] theorem gm_eq_fast : @gm = @Fast.gm := funext fun a => funext fun b => by
  have two (a : Byte) : BitVec.ofFin (w := 8) (Fast.xt a) = .ofFin a • 0x02 := xt_eq_fast ▸ XTIMES_eq _
  have (l : List Nat) : BitVec.ofFin (w := 8) (l.foldr (fun i r => Fast.xt r ^^^ if b.1.testBit i then a else 0) 0) =
      .ofFin a • .ofFin (l.foldr (fun i r => Fast.xt r ^^^ if b.1.testBit i then 1 else 0) 0) := by
    induction l with
    | nil => exact (Fips197.mul_zero _).symm
    | cons i l ih =>
      rw [List.foldr_cons, List.foldr_cons, ofFin_xor, ofFin_xor, two, two, ih, mul_xor, Fips197.mul_assoc]
      split
      · exact congrArg _ (Fips197.mul_one _).symm
      · exact congrArg _ (Fips197.mul_zero _).symm
  have := this (List.range 8)
  rw [← Fast.gm, ← Fast.gm, (by decide +kernel : ∀ b, Fast.gm 1 b = b) b] at this
  rw [gm, ← this]
@[csimp] theorem inv8_eq_fast : @inv8 = @Fast.inv8 := funext fun a => by
  have e (n : Nat) : Nat.repeat (fun z => let s := Fast.gm z.1 z.1; (s, Fast.gm z.2 s)) n (a, 1) =
      ((pow (.ofFin a) (2 ^ n)).toFin, (pow (.ofFin a) (2 ^ (n + 1) - 2)).toFin) := by
    induction n with
    | zero => exact Prod.ext (congrArg BitVec.toFin ((Fips197.mul_comm ..).trans (Fips197.mul_one _))).symm rfl
    | succ n ih =>
      have := Nat.two_pow_pos n
      rw [Nat.repeat, ih, ← gm_eq_fast, show 2 ^ (n + 1 + 1) - 2 = 2 ^ (n + 1) - 2 + 2 ^ (n + 1) by omega, pow_add,
        show 2 ^ (n + 1) = 2 ^ n + 2 ^ n by omega, pow_add]
      rfl
  rw [Fast.inv8, e]; rfl
theorem sbox_eq (a) : sbox a = aff8 (inv8 a) := by
  have : (if h : BitVec.ofFin (w := 8) a = 0x00 then 0x00 else inverse (.ofFin a) h) = .ofFin (inv8 a) := by
    split
    next h => exact ((congrArg (pow _ 253 • ·) h).trans (Fips197.mul_zero _)).symm
    next => rfl
  rw [sbox, SBOX, this]
  generalize inv8 a = y
  revert y; decide +kernel
theorem sbox_eq_fast : @sbox = @Fast.sbox := funext fun a => by rw [sbox_eq, inv8_eq_fast, Fast.sbox]
/-- Byte i of a string. -/
def Fast.nth (s : Str) (i : Nat) : Standards.Byte := .ofFin s[i]!
theorem Fast.nth_b16 (f : Nat → Fin 256) {i : Nat} (h : i < 16) : (b16 f)[i]! = f i := by simp [b16, h]
theorem aes_map (k x : Str) :
    (Fast.aes k x).map BitVec.ofFin = (AES_256 (.ofFn fun i => nth x i) (.ofFn fun i => nth k i)).toList := by
  have xor := ofFin_xor
  have sb : ∀ a : Fin 256, BitVec.ofFin (w := 8) (sbox a) = SBOX (.ofFin a) := fun _ => rfl
  have two : ∀ a : Fin 256, BitVec.ofFin (w := 8) (xt a) = 0x02 • .ofFin a := fun a => (XTIMES_eq _).trans (Fips197.mul_comm ..)
  have three : ∀ a : Standards.Byte, 0x03 • a = 0x02 • a ^^^ a := by
    simp only [mul_eq_multiple]; exact forall_byte (by decide +kernel)
  have rc : ∀ n < 7, BitVec.ofFin (w := 8) (Fin.ofNat 256 (2 ^ n)) = pow 0x02 n := by decide +kernel
  have sub (s : Str) {i} (h : i < 16) : BitVec.ofFin (w := 8) (b16 fun i => sbox s[(i + 4 * (i % 4)) % 16]!)[i]! =
      Aes.subShift (nth s) i := by rw [nth_b16 _ h, sb]; rfl
  refine List.ext_getElem (by simp [Fast.aes, ast, b16]) fun i _ hi => ?_
  have hi : i < 16 := by simpa using hi
  rw [Vector.getElem_toList, Aes.AES_256_eq _ (fun r => nth (keys k r).1) (fun r => nth (ast k x r)) _
    (fun i h => by simp [keys, nth, getElem!_def, List.getElem?_take, h])
    (fun i h => by simp [keys, nth, getElem!_def]) (fun r hr i hi => ?_)
    (fun i h => ?_) (fun r hr i hi => ?_) i hi, List.getElem_map, ← getElem!_pos, Fast.aes, ast]
  · simp only [nth_b16 _ hi, if_true, xor, sb]; exact BitVec.xor_comm ..
  · have e (j) (hj : j < 16) : nth (keys k (r + 2)).1 j = .ofFin (kcol (keys k r).1
        (sbox (keys k r).2[12 + (j % 4 + 1 - r % 2) % 4]! ^^^
          Fin.ofNat 256 (if j % 4 = 0 ∧ r % 2 = 0 then 2 ^ (r / 2) else 0)) (j % 4) (j / 4)) := by
      rw [nth, keys, keys, nth_b16 _ hj]
    rw [e i hi]
    by_cases h : i < 4
    · rw [if_pos h, Nat.div_eq_of_lt h, Nat.mod_eq_of_lt h, kcol, xor, xor, sb, apply_ite (Fin.ofNat 256),
        apply_ite BitVec.ofFin, rc _ (by omega)]
      rfl
    · rw [if_neg h, e _ (by omega), show i / 4 = (i - 4) / 4 + 1 by omega, kcol, xor, show (i - 4) % 4 = i % 4 by omega,
        show 4 * ((i - 4) / 4 + 1) + i % 4 = i by omega]; rfl
  · simp only [nth, ast, nth_b16 _ h, xor, Vector.getElem_ofFn, BitVec.xor_comm]
    simp [keys, getElem!_def, List.getElem?_take, h, BitVec.xor_comm]
  · have h (d) : i / 4 * 4 + (i + d) % 4 < 16 := by omega
    rw [nth, ast, nth_b16 _ hi, if_neg (show r ≠ 13 by omega), Aes.mix, three, xor, xor, two, xor, xor, xor, mul_xor,
      sub _ (h _), sub _ (h _), sub _ (h _), sub _ (h _), nth]
    generalize Aes.subShift _ = s, BitVec.ofFin (w := 8) _ = q
    generalize 0x02 • s (i / 4 * 4 + (i + 0) % 4) = a, 0x02 • s (i / 4 * 4 + (i + 1) % 4) = b
    ac_rfl

theorem aes_eq_fast : @aes = @Fast.aes := funext fun k => funext fun x =>
  .trans (List.ext_getElem (by simp) fun i _ _ => by simp only [aes, List.getElem_ofFn, List.getElem_map, Vector.getElem_toList]; rfl)
    ((congrArg (List.map BitVec.toFin) (aes_map k x)).symm.trans (by simp [Function.comp_def]))
end ByteValidator
