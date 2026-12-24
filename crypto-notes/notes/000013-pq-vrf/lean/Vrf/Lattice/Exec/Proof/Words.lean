import Vrf.Lattice.Exec.Shake
import Standards.Fips202.Fast
import Forms.Keccak
/-! # A faster SHAKE on machine words, which compiled code calls in place of the definition -/
namespace Vrf.Lattice.Exec.Shake
open Standards Fips202
open Fast (Lanes permute)

/-- The bytes from `i` on, at most n of them, as a lane. -/
def laneOf (P : Array Byte) : (n i : ℕ) → UInt64
  | 0, _ => 0
  | n + 1, i => if i < P.size then (P.getD i 0).toNat.toUInt64 ||| laneOf P n (i + 1) <<< 8 else 0
def add (A : Lanes) (X : Bytes) : Lanes := let P := X.toArray; .of fun x y => A.lane x y ^^^ laneOf P 8 (8 * (x + 5 * y))
def soak (r : ℕ) : ℕ → Lanes → Bytes → Lanes
  | 0, A, _ => A
  | n + 1, A, P => soak r n (permute 24 (add A (P.take r))) (P.drop r)
def lanes (A : Lanes) : Array UInt64 := ((List.range 25).map fun i => A.lane i (i / 5)).toArray
def byte (a : Array UInt64) (i : ℕ) : UInt8 := (a.getD (i / 8) 0 >>> (8 * (i % 8)).toUInt64).toUInt8
/-- Appends the first n bytes of a state. -/
def emit (A : Lanes) (n : ℕ) (t : ByteArray) : ByteArray := let a := lanes A; n.fold (fun i _ t => t.push (byte a i)) t
/-- Appends k blocks and then m bytes. -/
def wring (r m : ℕ) : (k : ℕ) → Lanes → ByteArray → ByteArray
  | 0, A, t => emit A m t
  | k + 1, A, t => wring r m k (permute 24 A) (emit A r t)
def words (r : ℕ) (M : Common.Bytes) (n : ℕ) : ByteArray :=
  let P := Agree.Keccak.pad r 0x1F (M.map .ofFin)
  wring r (n % r) (n / r) (soak r (P.length / r) Fast.zero P) (.emptyWithCapacity n)

theorem bit_laneOf (P : Array Byte) (n i j : ℕ) (hj : j < 64) : (laneOf P n i).toBitVec.getLsbD j =
    (decide (j < 8 * n) && (P.getD (i + j / 8) 0).getLsbD (j % 8)) := by
  induction n generalizing i j with
  | zero => simp [laneOf]
  | succ n ih =>
    unfold laneOf
    split_ifs with h
    · rw [UInt64.toBitVec_or, UInt64.toBitVec_shiftLeft, BitVec.getLsbD_or, BitVec.shiftLeft_eq',
        show ((8 : UInt64).toBitVec % 64).toNat = 8 from rfl, BitVec.getLsbD_shiftLeft, ih _ _ (by omega),
        Nat.toUInt64_eq, UInt64.toBitVec_ofNat', BitVec.getLsbD_ofNat, BitVec.testBit_toNat]
      by_cases h8 : j < 8
      · simp [h, h8, hj, Nat.div_eq_of_lt h8, Nat.mod_eq_of_lt h8, show j < 8 * (n + 1) by omega, -BitVec.getLsbD_eq_getElem]
      · rw [BitVec.getLsbD_of_ge _ _ (by omega), show i + 1 + (j - 8) / 8 = i + j / 8 by omega, show (j - 8) % 8 = j % 8 by omega]
        simp [h8, hj, show j - 8 < 8 * n ↔ j < 8 * (n + 1) by omega]
    · simp [show ¬ i + j / 8 < P.size by omega]
theorem string_add (A : Lanes) (X : Bytes) (i : ℕ) (h : i < 1600) :
    (add A X).string[i] = (A.string[i] ^^ (X.getD (i / 8) 0).getLsbD (i % 8)) := by
  rw [Fast.getElem_string, Fast.getElem_string, add, Fast.lane_of, UInt64.toBitVec_xor, BitVec.getLsbD_xor, bit_laneOf _ _ _ _ (by omega),
    Fast.lane_congr A (Nat.mod_mod ..) (Nat.mod_mod ..), show 8 * (i / 64 % 5 + 5 * (i / 64 / 5 % 5)) + i % 64 / 8 = i / 8 by omega,
    show i % 64 % 8 = i % 8 by omega, decide_eq_true (by omega), Bool.true_and]
  simp
theorem soak_eq (r n : ℕ) (A : Lanes) (P : Bytes) :
    soak r n A P = (List.range n).foldl (fun A i => permute 24 (add A ((P.drop (r * i)).take r))) A := by
  induction n generalizing A P with
  | zero => rfl
  | succ n ih => simp only [soak, ih, List.range_succ_eq_map, List.foldl_cons, List.foldl_map, List.drop_drop, Nat.mul_zero,
      List.drop_zero, Nat.succ_eq_add_one, Nat.mul_add, Nat.mul_one, Nat.add_comm]
theorem bit_byte (A : Lanes) {i j : ℕ} (hi : i < 200) (hj : j < 8) :
    (byte (lanes A) i).toBitVec.getLsbD j = A.string[8 * i + j] := by
  rw [Fast.getElem_string, show (8 * i + j) / 64 = i / 8 by omega, show (8 * i + j) % 64 = 8 * (i % 8) + j by omega]
  simp [byte, lanes, show i / 8 < 25 by omega, hj, Nat.mod_eq_of_lt (show 8 * (i % 8) < 64 by omega),
    Nat.mod_eq_of_lt (show 8 * (i % 8) < 18446744073709551616 by omega), -BitVec.getLsbD_eq_getElem]
theorem data_emit (A : Lanes) (n : ℕ) (t : ByteArray) :
    (emit A n t).data.toList = t.data.toList ++ (List.range n).map (byte (lanes A)) := by
  rw [emit]
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.fold_succ, List.range_succ, List.map_append, ← List.append_assoc, ← ih, ByteArray.data_push, Array.toList_push]; rfl
theorem data_wring (r m k : ℕ) (hm : m < r) (A : Lanes) (t : ByteArray) : (wring r m k A t).data.toList =
    t.data.toList ++ (List.range (r * k + m)).map fun i => byte (lanes (Nat.repeat (permute 24) (i / r) A)) (i % r) := by
  have shift (n : ℕ) (A) : Nat.repeat (permute 24) n (permute 24 A) = Nat.repeat (permute 24) (n + 1) A := by
    induction n <;> simp_all [Nat.repeat]
  induction k generalizing A t with
  | zero =>
    rw [wring, data_emit, Nat.mul_zero, Nat.zero_add]
    refine congrArg _ (List.map_congr_left fun i hi => ?_)
    have := List.mem_range.1 hi
    rw [Nat.div_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; rfl
  | succ k ih =>
    rw [wring, ih, data_emit, List.append_assoc, show r * (k + 1) + m = r + (r * k + m) by rw [Nat.mul_succ]; omega,
      List.range_add (n := r), List.map_append, List.map_map]
    congr 2
    · refine List.map_congr_left fun i hi => ?_
      have := List.mem_range.1 hi
      rw [Nat.div_eq_of_lt this, Nat.mod_eq_of_lt this]; rfl
    · refine List.map_congr_left fun i _ => ?_
      rw [Function.comp, Nat.add_div_left _ (by omega), Nat.add_mod_left, shift]
theorem words_eq {r : ℕ} (hr : 0 < r ∧ r < 200) (M n) :
    onBytes (fun N d => SPONGE (KECCAK_p 1600 24) pad10s1 (8 * r) (N ++ [1, 1, 1, 1]) d) M n = words r M n := by
  refine ByteArray.ext (Array.toList_inj.1 ?_)
  rw [words, data_wring _ _ _ (Nat.mod_lt _ hr.1), Nat.div_add_mod, soak_eq, onBytes, Array.toList_map, Vector.toList_toArray,
    ← Agree.Keccak.take_eq (fun i => (byte (lanes (Nat.repeat (permute 24) (i / r) _)) (i % r)).toBitVec) _ fun i hi j hj => ?_]
  · simp [Function.comp_def]; rfl
  · rw [bit_byte _ (by have := Nat.mod_lt i hr.1; omega) hj]
    exact (Agree.Keccak.sponge_eq hr id Lanes.string (fun _ => True) ⟨trivial, Fast.string_zero⟩
      (fun A _ => ⟨trivial, Fast.string_permute 24 A⟩) (fun A _ X _ => ⟨trivial, fun i h => by rw [string_add, List.map_id]⟩)
      (d := 0x1F) (by decide) _ _ (List.map_id _) i).2 n hi j hj
def words128 := words 168
def words256 := words 136
@[csimp] theorem shake128_eq : @shake128 = @words128 := funext₂ (words_eq (r := 168) (by decide))
@[csimp] theorem shake256_eq : @shake256 = @words256 := funext₂ (words_eq (r := 136) (by decide))
end Vrf.Lattice.Exec.Shake
