import Forms.TurboShake
import Validator.Prim
/-! The steps of Keccak on machine words, proved equal to those of Prim; the output of TurboSHAKE256 read from the chain of calls. -/
namespace ByteValidator
open Standards Standards.Fips202 Agree
namespace Fast
def rot (x : UInt64) (n : Nat) : UInt64 := x <<< .ofNat n ||| x >>> .ofNat (64 - n)
def RO : List Nat := [0, 1, 62, 28, 27, 36, 44, 6, 55, 20, 3, 10, 43, 25, 39, 41, 45, 15, 21, 8, 18, 2, 61, 56, 14]
def RC : List UInt64 := [0x8000808B, 0x800000000000008B, 0x8000000000008089, 0x8000000000008003, 0x8000000000008002, 0x8000000000000080,
  0x800A, 0x800000008000000A, 0x8000000080008081, 0x8000000000008080, 0x80000001, 0x8000000080008008]
def lin (a : St) : St :=
  let c : Vector UInt64 5 := .ofFn fun x => a[x.1]! ^^^ a[x.1 + 5]! ^^^ a[x.1 + 10]! ^^^ a[x.1 + 15]! ^^^ a[x.1 + 20]!
  .ofFn fun j => let x := (j.1 % 5 + 3 * (j.1 / 5)) % 5; let i := x + 5 * (j.1 % 5)
    rot (a[i]! ^^^ c[(x + 4) % 5]! ^^^ rot c[(x + 1) % 5]! 1) RO[i]!
def chi (b : St) : St := .ofFn fun j => b[j.1]! ^^^ (~~~b[j.1 / 5 * 5 + (j.1 + 1) % 5]! &&& b[j.1 / 5 * 5 + (j.1 + 2) % 5]!)
def pad (s : Str) : Str := if s.length % 136 = 135 then s ++ [0x9F] else s ++ 0x1F :: zero (134 - s.length % 136) ++ [0x80]
end Fast
@[csimp] theorem RO_eq_fast : @RO = @Fast.RO := by decide +kernel
@[csimp] theorem RC_eq_fast : @RC = @Fast.RC := by decide +kernel

namespace Turbo
theorem arr_eq (a : St) : a.arr = Keccak.arr fun x y z => Lanes.ubit a[x + 5 * y]! z := rfl
theorem ubit_of (A : StateArray 1600) {j z} (hj : j < 25) (hz : z < 64) :
    Lanes.ubit (St.of A)[j]! z = A[j % 5][j / 5][z] := by
  rw [getElem!_pos (St.of A) j hj, St.of, Vector.getElem_ofFn, Lanes.ubit_eq, UInt64.toNat_ofNat', Nat.testBit_mod_two_pow, testBit_natOfBitsLsb]
  simp [hz, show z < w 1600 from hz]
theorem arr_of (A : StateArray 1600) : (St.of A).arr = A := StateArray.ext fun x y z => by
  rw [arr_eq, Keccak.get_arr, ubit_of _ (by omega) z.2]
  simp only [show (x.1 + 5 * y.1) % 5 = x by omega, show (x.1 + 5 * y.1) / 5 = y by omega]; rfl
theorem of_arr (a : St) : St.of a.arr = a := Vector.ext fun j hj => UInt64.toBitVec_inj.1 (BitVec.eq_of_getLsbD_eq fun z hz => by
  have := ubit_of a.arr hj hz
  rw [getElem!_pos (St.of _) j hj] at this
  refine this.trans ?_
  simp only [St.arr, array, Vector.getElem_ofFn, Nat.mod_add_div, getElem!_pos a j hj]; rfl)
theorem of_eq {A} {b : St} (h : b.arr = A) : St.of A = b := h ▸ of_arr b
theorem get {n j : Nat} (f : Fin n → UInt64) (h : j < n) : (Vector.ofFn f)[j]! = f ⟨j, h⟩ := by simp [h]
theorem ubit_rot (x : UInt64) {r z} (hr : r < 64) (hz : z < 64) : Lanes.ubit (Fast.rot x r) z = Lanes.ubit x ((z + 64 - r) % 64) :=
  Lanes.ubit_rot_ofNat x hr (by rw [UInt64.toNat_ofNat_of_lt' (by simp [UInt64.size]; omega)]) hz
end Turbo
open Turbo

@[csimp] theorem lin_eq_fast : @lin = @Fast.lin := funext fun a => of_eq (by
  have ro : ∀ j < 25, Fast.RO[j]! = Keccak.offsets.getD j 0 := by decide
  rw [arr_eq, arr_eq, ← Keccak.theta_eq, ← Keccak.rho_eq, ← Keccak.pi_eq]
  refine Keccak.arr_congr fun x hx y hy z hz => ?_
  have m (x) : x % 5 < 5 := by omega
  have l : (x + 3 * y) % 5 + 5 * x < 25 := by omega
  simp only [Fast.lin, get _ (show x + 5 * y < 25 by omega), get _ (m _), show (x + 5 * y) % 5 = x by omega, show (x + 5 * y) / 5 = y by omega, ro _ l]
  rw [ubit_rot _ (Keccak.offsets_lt _ l) hz, Lanes.ubit_xor, Lanes.ubit_xor, ubit_rot _ (by decide) (by omega)]
  simp only [Lanes.ubit_xor, Keccak.pi, Keccak.rho, Keccak.theta, Keccak.parity, Bool.xor_assoc]; rfl)
@[csimp] theorem chi_eq_fast : @chi = @Fast.chi := funext fun a => of_eq (by
  rw [arr_eq, arr_eq, ← Keccak.chi_eq]
  refine Keccak.arr_congr fun x hx y hy z hz => ?_
  simp only [Fast.chi, get _ (show x + 5 * y < 25 by omega), Lanes.ubit_xor, Lanes.ubit_and, Lanes.ubit_not _ hz, Keccak.chi,
    show ∀ d, (x + 5 * y) / 5 * 5 + (x + 5 * y + d) % 5 = (x + d) % 5 + 5 * y by omega])
theorem st_succ (a : St) (r) : st a (r + 1) = let b := chi (lin (st a r)); b.set 0 (b[0] ^^^ RC[r]!) := by
  rw [st, RC_eq_fast]
  split
  next h =>
    have rc : ∀ r < 12, Fast.RC[r]!.toNat = Keccak.constants.getD (12 + r) 0 := by decide
    refine of_eq ?_
    rw [Rnd, ← arr_of (π _), ← lin, ← arr_of (χ _), ← chi]
    generalize chi _ = b
    rw [arr_eq, arr_eq, ← show ((12 + r : Nat) : Int) = 12 + r by omega, ← Keccak.iota_eq _ (by omega), ← rc r h]
    refine Keccak.arr_congr fun x hx y hy z hz => ?_
    by_cases e : x = 0 ∧ y = 0
    · simp [Keccak.iota, e, Lanes.ubit_eq]
    · simp [Keccak.iota, e, show x + 5 * y < 25 by omega, Vector.getElem_set, show 0 ≠ x + 5 * y by omega]
  next h => rw [getElem!_neg Fast.RC r h]; simp [show (default : UInt64) = 0 from rfl]
theorem perm_st (a : St) : perm a = st a 12 := by
  rw [perm, KECCAK_p_eq, toStateArray_toBitString, toStateArray_toBitString]
  simp only [st, Nat.reduceLT, if_true, arr_of]; rfl

namespace Turbo
open Rfc9861
abbrev byte (b : Fin 256) : Standards.Byte := .ofFin b
theorem testBit_val (s : Str) (i : Nat) : (val s).testBit i = (byte (s.getD (i / 8) 0)).getLsbD (i % 8) := by
  induction s generalizing i with
  | nil => simp [val]
  | cons b s ih =>
    rw [val, Nat.add_comm]
    refine (Nat.testBit_two_pow_mul_add (i := 8) _ b.isLt i).trans ?_
    split
    next h => rw [Nat.div_eq_of_lt h, Nat.mod_eq_of_lt h]; rfl
    next h => rw [ih, show i / 8 = (i - 8) / 8 + 1 by omega, show i % 8 = (i - 8) % 8 by omega]; rfl
theorem getD_le (k n i : Nat) (hi : i < k) {j : Nat} (hj : j < 8) : ((le k n).getD i 0).1.testBit j = n.testBit (8 * i + j) := by
  induction k generalizing n i with
  | zero => omega
  | succ k ih =>
    cases i with
    | zero => simpa [le, hj] using Nat.testBit_mod_two_pow n 8 j
    | succ i =>
      rw [le, List.getD_cons_succ, ih _ _ (by omega), show 256 = 2 ^ 8 from rfl, Nat.testBit_div_two_pow]
      congr 1; omega
theorem pad_map (s : Str) : (ByteValidator.pad s).map byte = Rfc9861.pad 136 (s.map byte) 0x1F := by
  simp [ByteValidator.pad, Function.comp_def]
theorem chain_eq (k : Nat) (a : St) (s : Str) :
    (chain k a s).2 = (List.range k).foldl (fun a i => perm (ByteValidator.absorb a (s.drop (136 * i)))) a := by
  induction k generalizing a s with
  | zero => rfl
  | succ k ih => simp [chain, ih, List.range_succ_eq_map, List.foldl_map, Nat.mul_succ, Nat.add_comm]
theorem bit_arr (a : St) (i) (h : i < 1600) : (toBitString a.arr)[i] = Lanes.ubit a[i / 64]! (i % 64) := by
  rw [arr_eq, ← Keccak.string_eq, Keccak.getElem_string, show i / 64 % 5 + 5 * (i / 320) = i / 64 by omega]
end Turbo

@[csimp] theorem pad_eq_fast : @pad = @Fast.pad := funext fun s => by
  rw [pad, Rfc9861.pad_eq, Fast.pad, val_mod, List.length_map]
  split
  · rw [show (-(s.length + 1 : Int) % (136 : Nat)).toNat = 0 by omega]; simp [Rfc9861.ending, Function.comp_def]
  · rw [show (-(s.length + 1 : Int) % (136 : Nat)).toNat = 134 - s.length % 136 + 1 by omega]
    simp [Rfc9861.ending, zero, Function.comp_def]
@[simp] theorem xof_len (s n) : (xof s n).length = n := by simp [xof]
/-- Byte i of the output is byte i mod 136 of the last state of the chain after ⌊i / 136⌋ more calls. -/
theorem xof_bit (s : Str) {n i j} (hi : i < n) (hj : j < 8) :
    ((xof s n).getD i 0).1.testBit j = ubit (Nat.repeat perm (i / 136) (sponge s).2)[i % 136 / 8]! (8 * (i % 8) + j) := by
  rw [← List.getElem_eq_getD (h := by simpa using hi)]
  simp only [xof, List.getElem_ofFn, Fin.getElem_fin]
  show (Rfc9861.TurboSHAKE 136 _ _ n (by decide))[i].getLsbD j = _
  rw [TurboShake.turbo_eq _ (fun a : St => toBitString a.arr) (fun _ => True) (f := perm)
    (add := fun a k => absorb a ((pad s).drop (136 * k))) (zero := .replicate 25 0) _ _
    ⟨trivial, ?_⟩ (fun _ _ => ⟨trivial, by rw [perm, arr_of, toBitString_toStateArray]⟩) (fun a _ k => ⟨trivial, fun i hi => ?_⟩) hi hj,
    sponge, chain_eq, bit_arr, List.length_map, show (8 * (i % 136) + j) / 64 = i % 136 / 8 by omega,
    show (8 * (i % 136) + j) % 64 = 8 * (i % 8) + j by omega]
  · rfl
  · ext i hi
    have : i / 64 < 25 := by omega
    simp [bit_arr, this, Lanes.ubit]
  · have : i / 64 < 25 := by omega
    rw [← pad_map]
    simp only [bit_arr, absorb, getElem!_pos, this, Vector.getElem_ofFn, Lanes.ubit_xor]
    congr 1
    by_cases c : i / 8 < 136
    · rw [if_pos (by omega), Lanes.ubit_eq, lane, UInt64.toNat_ofNat', Nat.testBit_mod_two_pow, testBit_val]
      have e : 136 * k + (8 * (i / 64) + i % 64 / 8) = 136 * k + i / 8 := by omega
      simp [c, List.getElem?_take, show i % 64 / 8 < 8 by omega, show i % 64 < 64 by omega, Nat.add_assoc, e]
    · rw [if_neg (by omega)]; simp [c, Lanes.ubit]
/-- The output as lanes: 17 of each state. -/
theorem xof_lanes (s : Str) {n k} (h : n ≤ 8 * k) : xof s n =
    ((List.range k).flatMap fun l => le 8 (Nat.repeat perm (l / 17) (sponge s).2)[l % 17]!.toNat).take n := by
  have len (k n) : (le k n).length = k := by induction k generalizing n <;> simp [le, *]
  have l (f : Nat → Nat) (k) : ((List.range k).flatMap fun i => le 8 (f i)).length = 8 * k := by simp [len, List.map_const', Nat.mul_comm]
  have get (f : Nat → Nat) (k i : Nat) (hi : i < 8 * k) :
      ((List.range k).flatMap fun i => le 8 (f i)).getD i 0 = (le 8 (f (i / 8))).getD (i % 8) 0 := by
    induction k with
    | zero => omega
    | succ k ih =>
      simp only [List.range_succ, List.flatMap_append, List.getD_eq_getElem?_getD, List.getElem?_append, l] at *
      split
      · exact ih ‹_›
      · simp [show i / 8 = k by omega, show i % 8 = i - 8 * k by omega]
  refine List.ext_getElem (by rw [xof_len, List.length_take, l]; omega) fun i hi _ => Fin.ext (Nat.eq_of_testBit_eq fun j => ?_)
  have hi : i < n := by simpa using hi
  by_cases hj : j < 8
  · rw [List.getElem_take, List.getElem_eq_getD 0, List.getElem_eq_getD 0, xof_bit _ hi hj, get _ _ _ (by omega), getD_le _ _ _ (by omega) hj,
      show i / 8 / 17 = i / 136 by omega, show i / 8 % 17 = i % 136 / 8 by omega]; rfl
  · have b (x : Fin 256) : x.1.testBit j = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le x.2 (Nat.pow_le_pow_right (n := 2) (i := 8) (by decide) (by omega)))
    rw [b, b]
theorem H_lanes (s : Str) : H s = (List.range 8).flatMap fun i => le 8 (sponge s).2[i]!.toNat := by
  rw [H, xof_lanes s (k := 8) (by decide)]; generalize (sponge s).2 = z; rfl
end ByteValidator
