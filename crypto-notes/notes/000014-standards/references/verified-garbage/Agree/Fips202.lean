import Standards.Fips202.Lemmas
import VerifiedGarbage.Spec.Sha3

/-! FIPS 202. The outside specification has width 1600, lanes as 64-bit numbers, and strings of whole bytes. -/
namespace Agree.Fips202
open Standards Standards.Fips202
open VG.Spec.Sha3 (State lane)

/-! ## Bytes as bits -/

theorem getElem?_bits (X : Bytes) (i : Nat) : (bitsOfBytesLsb X)[i]? = X[i / 8]?.map (·.getLsbD (i % 8)) := by
  induction X generalizing i with
  | nil => rfl
  | cons b X ih =>
    rw [show bitsOfBytesLsb (b :: X) = (bitsLsb b).toList ++ bitsOfBytesLsb X from rfl, List.getElem?_append]
    simp only [Vector.length_toList]
    split
    · simp [show i / 8 = 0 by omega, show i % 8 = i by omega, *]
    · simp [ih, show i / 8 = (i - 8) / 8 + 1 by omega, show (i - 8) % 8 = i % 8 by omega]

theorem bits_append (X Y : Bytes) : bitsOfBytesLsb (X ++ Y) = bitsOfBytesLsb X ++ bitsOfBytesLsb Y :=
  List.flatMap_append

theorem bits_drop (X : Bytes) (k : Nat) : bitsOfBytesLsb (X.drop k) = (bitsOfBytesLsb X).drop (8 * k) :=
  List.ext_getElem? fun i => by
    simp [getElem?_bits, show (8 * k + i) / 8 = k + i / 8 by omega]

theorem bits_take (X : Bytes) (k : Nat) : bitsOfBytesLsb (X.take k) = (bitsOfBytesLsb X).take (8 * k) :=
  List.ext_getElem? fun i => by
    simp only [getElem?_bits, List.getElem?_take, show i / 8 < k ↔ i < 8 * k by omega]; split <;> rfl

theorem bits_zeros (k : Nat) : bitsOfBytesLsb (.replicate k 0) = .replicate (8 * k) false :=
  List.ext_getElem? fun i => by
    simp only [getElem?_bits, List.getElem?_replicate, show i / 8 < k ↔ i < 8 * k by omega]; split <;> simp

theorem eq_bytes {n : Nat} {X : Bytes} {v : Vector Bool (8 * n)} (h : bitsOfBytesLsb X = v.toList) :
    X = (bytesOfBitsLsb v).toList := by
  rw [← bitsOfBytesLsb_bytesOfBitsLsb] at h
  have hl := congrArg List.length h
  refine List.ext_getElem (by simp at *; omega) fun i h1 h2 => BitVec.eq_of_getLsbD_eq fun j hj => ?_
  simpa [getElem?_bits, show (8 * i + j) / 8 = i by omega, Nat.mod_eq_of_lt hj, h1, h2, -Vector.length_toList, -Vector.getElem_toList, -Vector.getElem?_toList]
    using congrArg (·[8 * i + j]?) h

/-! ## The permutation -/

/-- The state array that lanes stand for. -/
def array (A : State) : StateArray 1600 := Standards.Fips202.array fun x y z => (lane A x y).getLsbD z

theorem get_array (A : State) (x y z) : (array A)[x, y, z] = (lane A x y).getLsbD z := Standards.Fips202.get_array ..

theorem lane_eq (A : State) (x y : Nat) : lane A x y = A[x % 5 + 5 * (y % 5)]'(by omega) :=
  getElem!_pos ..

theorem array_ofFn (f : Fin 25 → BitVec 64) {A : StateArray 1600}
    (h : ∀ (x y : Fin 5) (z : Fin (w 1600)), z.val < 64 → (f ⟨x + 5 * y, by omega⟩).getLsbD z = A[x, y, z]) :
    array (.ofFn f) = A :=
  StateArray.ext fun x y z => by
    simp only [get_array, lane_eq, Nat.mod_eq_of_lt x.isLt, Nat.mod_eq_of_lt y.isLt, Vector.getElem_ofFn, h x y z z.isLt]

theorem getLsbD_rot (v : BitVec 64) (k : Nat) {z : Nat} (hz : z < 64) :
    (v.rotateLeft k).getLsbD z = v.getLsbD ((z + 64 - k % 64) % 64) := by
  rw [BitVec.getLsbD_rotateLeft]
  by_cases h : z < k % 64 <;> simp [h, hz] <;> congr 1 <;> omega

theorem theta (A : State) : array (VG.Spec.Sha3.theta A) = θ (array A) :=
  array_ofFn _ fun x y z hz => by
    have e1 : (((x : Int) - 1) mod 5).val = (x + 4) % 5 := by rw [val_mod]; omega
    have e2 : (((x : Int) + 1) mod 5).val = (x + 1) % 5 := by rw [val_mod]; omega
    have e3 : (((z : Int) - 1) mod w 1600).val = (z + 64 - 1) % 64 := by rw [val_mod]; simp [w]; omega
    have e4 : (x.val + 5 * y.val) % 5 = x := by omega
    rw [θ, Standards.Fips202.get_array]
    simp only [get_array, e1, e2, e3, lane_eq A x y]
    simp only [Fin.getElem_fin, Vector.getElem_ofFn, e4, Nat.mod_eq_of_lt x.isLt, Nat.mod_eq_of_lt y.isLt]
    rw [BitVec.getLsbD_xor, BitVec.getLsbD_xor, getLsbD_rot _ 1 hz]
    simp only [BitVec.getLsbD_xor]
    rfl

theorem rho (A : State) : array (VG.Spec.Sha3.rho A) = ρ (array A) :=
  array_ofFn _ fun x y z hz => by
    have : ∀ x y : Fin 5, VG.Spec.Sha3.rhoOffsets[x.val + 5 * y.val] = offset x y % 64 := by clear hz; decide +kernel +revert
    simp only [get_ρ, get_array, getLsbD_rot _ _ hz, val_mod, this, lane_eq, Nat.mod_eq_of_lt x.isLt,
      Nat.mod_eq_of_lt y.isLt]
    congr 1; simp [w]; omega

theorem pi (A : State) : array (VG.Spec.Sha3.pi A) = π (array A) :=
  array_ofFn _ fun x y z _ => by
    have e1 : (x.val + 5 * y.val) % 5 = x := by omega
    have e2 : (x.val + 5 * y.val) / 5 = y := by omega
    simp only [π, Standards.Fips202.get_array, get_array, lane_eq, val_mod, e1, e2]
    congr 2; omega

theorem chi (A : State) : array (VG.Spec.Sha3.chi A) = χ (array A) :=
  array_ofFn _ fun x y z hz => by
    have e1 : (x.val + 5 * y.val) % 5 = x := by omega
    have e2 : (x.val + 5 * y.val) / 5 = y := by omega
    have e (k : Nat) : lane A (((x : Int) + k) mod 5).val y = lane A (x + k) y := by
      simp only [lane_eq, val_mod]; congr 1; omega
    rw [χ, Standards.Fips202.get_array, get_array, get_array, get_array]
    simp only [e1, e2, ← e 1, ← e 2]
    simp [hz]

/-- For every `t ≥ 0`. -/
theorem rc (t : Nat) : VG.Spec.Sha3.rc t = Standards.Fips202.rc t := by
  have e : ∀ t < 255, VG.Spec.Sha3.rc t = Standards.Fips202.rc t := by decide +kernel
  have h : VG.Spec.Sha3.rc t = VG.Spec.Sha3.rc (t % 255) := by simp [VG.Spec.Sha3.rc]
  have h' : (t : Int) mod 255 = ((t % 255 : Nat) : Int) mod 255 := Fin.ext (by simp)
  rw [h, e _ (Nat.mod_lt _ (by decide))]; simp only [Standards.Fips202.rc, h']

theorem RC (ir z : Nat) (hz : z < 64) : (VG.Spec.Sha3.RC ir).getLsbD z = Standards.Fips202.RC 1600 ir z := by
  have (L : List Nat) (R : BitVec 64) : (L.foldl (fun RC j =>
      if VG.Spec.Sha3.rc (j + 7 * ir) then RC ||| (1#64 <<< (2 ^ j - 1)) else RC) R).getLsbD z =
      (R.getLsbD z || L.any fun j => z == 2 ^ j - 1 && VG.Spec.Sha3.rc (j + 7 * ir)) := by
    induction L generalizing R with
    | nil => simp
    | cons j L ih =>
      have : (1#64 <<< (2 ^ j - 1)).getLsbD z = (z == 2 ^ j - 1) := by
        rw [Bool.eq_iff_iff]; simp [hz]; omega
      rw [List.foldl_cons, ih]; split <;> simp only [*, BitVec.getLsbD_or, List.any_cons] <;> simp [Bool.or_assoc]
  rw [VG.Spec.Sha3.RC, this]; simp [rc, Standards.Fips202.RC]; rfl

theorem iota (A : State) (ir : Nat) : array (VG.Spec.Sha3.iota A ir) = ι (array A) ir :=
  StateArray.ext fun x y z => by
    simp only [get_ι, get_array, lane_eq, VG.Spec.Sha3.iota, Vector.getElem_set, Fin.ext_iff, Fin.val_zero,
      show 0 = x.val % 5 + 5 * (y.val % 5) ↔ x.val = 0 ∧ y.val = 0 by omega]
    split
    · simp only [*, BitVec.getLsbD_xor, RC _ _ z.isLt]
    · rfl

/-- For every state and every round index `ir ≥ 0`. -/
theorem rnd (A : State) (ir : Nat) : array (VG.Spec.Sha3.rnd A ir) = Rnd (array A) ir := by
  rw [VG.Spec.Sha3.rnd, iota, chi, pi, rho, theta, Rnd]

/-- The string that lanes stand for. -/
def string (A : State) : Vector Bool 1600 := toBitString (array A)

theorem getElem_string (A : State) (i : Nat) (h : i < 1600) : (string A)[i] = A[i / 64].getLsbD (i % 64) := by
  rw [string, getElem_toBitString _ ⟨i / 64 % 5, by omega⟩ ⟨i / 64 / 5, by omega⟩ ⟨i % 64, by simp [w]; omega⟩
    i (by simp [w]; omega), get_array, lane_eq]
  congr 2; simp; omega

/-- The bytes of a state are those of its string, so that `string` loses nothing. -/
theorem toBytes (A : State) : bitsOfBytesLsb (VG.Spec.Sha3.toBytes A) = (string A).toList := by
  have (L : List (BitVec 64)) (k : Nat) : (L.flatMap fun a => (List.range 8).map fun k => a.extractLsb' (8 * k) 8)[k]? =
      L[k / 8]?.map (·.extractLsb' (8 * (k % 8)) 8) := by
    induction L generalizing k with
    | nil => rfl
    | cons a L ih =>
      simp only [List.flatMap_cons, List.getElem?_append, List.length_map, List.length_range]
      split
      · simp [show k / 8 = 0 by omega, show k % 8 = k by omega, *]
      · simp [ih, show k / 8 = (k - 8) / 8 + 1 by omega, show (k - 8) % 8 = k % 8 by omega]
  refine List.ext_getElem? fun i => ?_
  rw [getElem?_bits, VG.Spec.Sha3.toBytes, this]
  by_cases h : i < 1600
  · simp [h, show i / 8 / 8 = i / 64 by omega, show i / 64 < 25 by omega, getElem_string, show i % 8 < 8 by omega]
    congr 1; omega
  · simp [h, show ¬ i / 8 / 8 < 25 by omega]

/-- For every state. -/
theorem keccakF (A : State) : string (VG.Spec.Sha3.keccakF A) = KECCAK_p 1600 24 (string A) := by
  have r : fromTo (12 + 2 * l 1600 - (24 : Nat)) (12 + 2 * l 1600 - 1) = (List.range 24).map Nat.cast := by decide
  rw [KECCAK_p_eq, r, List.foldl_map, string, string, toStateArray_toBitString,
    List.foldl_hom array fun A ir => (rnd A ir).symm, VG.Spec.Sha3.keccakF]

/-! ## The sponge -/

theorem xorBytes (A : State) (X : Bytes) (i : Nat) (h : i < 1600) :
    (string (VG.Spec.Sha3.xorBytes A X))[i] = ((string A)[i] ^^ (bitsOfBytesLsb X)[i]?.getD false) := by
  have (b : Nat → Byte) (z : Nat) (hz : z < 64) : (VG.Spec.Sha3.laneOfBytes b).getLsbD z = (b (z / 8)).getLsbD (z % 8) := by
    simp only [VG.Spec.Sha3.laneOfBytes, BitVec.getLsbD_append]
    repeat' split
    all_goals congr 2 <;> omega
  simp only [getElem_string, VG.Spec.Sha3.xorBytes, Vector.getElem_ofFn, BitVec.getLsbD_xor, Fin.getElem_fin,
    this _ _ (Nat.mod_lt i (by omega)), getElem?_bits, List.getD_eq_getElem?_getD,
    show 8 * (i / 64) + i % 64 / 8 = i / 8 by omega, show i % 64 % 8 = i % 8 by omega]
  cases X[i / 8]? <;> simp

theorem absorb (rate : Nat) (hr : 8 * rate < 1600) (P : Bytes) :
    string (VG.Spec.Sha3.absorb rate P) = Standards.Fips202.absorb (KECCAK_p 1600 24) (8 * rate) hr (bitsOfBytesLsb P) := by
  have e : List.range (P.length / rate) = (List.finRange ((bitsOfBytesLsb P).length / (8 * rate))).map Fin.val :=
    List.ext_getElem (by simp [Nat.mul_div_mul_left]) (by simp)
  have z : string VG.Spec.Sha3.zero = zeros 1600 := by ext i h; simp [getElem_string, VG.Spec.Sha3.zero]
  rw [Standards.Fips202.absorb, VG.Spec.Sha3.absorb, e, List.foldl_map, ← z]
  refine (List.foldl_hom string fun S i => ?_).symm
  refine (congrArg _ ?_).trans (keccakF _).symm
  ext k hk
  rw [xorBytes, VG.Spec.Sha3.block, bits_take, bits_drop, ← Nat.mul_assoc, ← toList_block]
  generalize block _ _ i = X
  by_cases h : k < 8 * rate <;> simp [Vector.getElem_append, h]

theorem squeezeBlocks (rate : Nat) (hr : 0 < 8 * rate ∧ 8 * rate < 1600) (n : Nat) (A : State) (i : Nat) (h : i < n * (8 * rate)) :
    (bitsOfBytesLsb (VG.Spec.Sha3.squeezeBlocks rate A n))[i]? =
      (Nat.repeat (KECCAK_p 1600 24) (i / (8 * rate)) (string A))[i % (8 * rate)]? := by
  have shift {α} (f : α → α) (n : Nat) (S) : Nat.repeat f n (f S) = Nat.repeat f (n + 1) S := by
    induction n <;> simp_all [Nat.repeat]
  induction n generalizing A i with
  | zero => omega
  | succ n ih =>
    rw [VG.Spec.Sha3.squeezeBlocks, bits_append, bits_take, toBytes, List.getElem?_append, List.length_take,
      Vector.length_toList, Nat.min_eq_left (by omega)]
    split
    next h => simp [Nat.div_eq_of_lt h, Nat.mod_eq_of_lt h, h, Nat.repeat]
    next h' =>
      rw [ih _ _ (by rw [Nat.succ_mul] at h; omega), keccakF, shift, ← Nat.div_eq_sub_div hr.1 (by omega),
        ← Nat.mod_eq_sub_mod (by omega)]

/-- The byte `suffix` holds the bits `sfx` and the first bit of the padding. -/
def Suffix (suffix : Byte) (sfx : Bits) : Prop :=
  sfx.length ≤ 6 ∧ bitsOfBytesLsb [suffix] = sfx ++ [true] ++ .replicate (7 - sfx.length) false ∧
    bitsOfBytesLsb [suffix ^^^ 0x80] = sfx ++ [true] ++ .replicate (6 - sfx.length) false ++ [true]

instance (suffix sfx) : Decidable (Suffix suffix sfx) := by unfold Suffix; infer_instance

theorem pad (rate : Nat) [NeZero (8 * rate)] {suffix sfx} (hs : Suffix suffix sfx) (m : Bytes) :
    bitsOfBytesLsb (VG.Spec.Sha3.pad rate suffix m) =
      bitsOfBytesLsb m ++ sfx ++ pad10s1 (8 * rate) (bitsOfBytesLsb m ++ sfx).length := by
  obtain ⟨h, h1, h2⟩ := hs
  have := NeZero.ne (8 * rate)
  have hm := Nat.mod_lt m.length (show 0 < rate by omega)
  have j : ((-((8 * m.length + sfx.length : Nat) : Int) - 2) mod (8 * rate)).val =
      8 * (rate - m.length % rate) - sfx.length - 2 := by
    have e := Nat.div_add_mod m.length rate
    have e' : ((8 * rate : Nat) : Int) * (m.length / rate + 1 : Nat) = (8 * (rate * (m.length / rate)) + 8 * rate : Nat) := by
      rw [← Int.natCast_mul, Nat.mul_succ, Nat.mul_assoc]
    rw [val_mod, ← Int.add_mul_emod_self_left _ _ (m.length / rate + 1 : Nat), e', Int.emod_eq_of_lt] <;> omega
  simp only [VG.Spec.Sha3.pad, VG.Spec.Sha3.padding, pad10s1, bits_append, List.length_append, length_bitsOfBytesLsb,
    Vector.toList_replicate, j]
  split
  next e => rw [h2, e]; simp; omega
  · rw [List.cons_append, ← List.singleton_append, bits_append, bits_append, h1, bits_zeros,
      show bitsOfBytesLsb [0x80] = .replicate 7 false ++ [true] by decide]
    simp only [List.append_assoc, ← List.append_assoc (List.replicate _ _), List.replicate_append_replicate]
    simp; omega

/-- For every rate of 1 to 199 bytes, message of bytes, suffix of at most 6 bits and output of whole bytes. -/
theorem sponge (rate : Nat) (hr : 0 < 8 * rate ∧ 8 * rate < 1600) {suffix sfx} (hs : Suffix suffix sfx) (m : Bytes) (d : Nat) :
    VG.Spec.Sha3.sponge rate suffix m d =
      (bytesOfBitsLsb (SPONGE (KECCAK_p 1600 24) pad10s1 (8 * rate) (bitsOfBytesLsb m ++ sfx) (8 * d))).toList := by
  have : NeZero (8 * rate) := ⟨by omega⟩
  refine eq_bytes (List.ext_getElem? fun i => ?_)
  rw [VG.Spec.Sha3.sponge, VG.Spec.Sha3.squeeze, bits_take, List.getElem?_take]
  split
  next h =>
    have := Nat.lt_div_mul_add (a := d + rate - 1) (show 0 < rate by omega)
    rw [squeezeBlocks _ hr _ _ _ (by rw [Nat.mul_left_comm]; omega), absorb _ hr.2, pad _ hs]
    simp [h, getElem_SPONGE, show i % (8 * rate) < 1600 by have := Nat.mod_lt i hr.1; omega]
  next h => simp [h]

/-! ## The six functions, for every message of bytes and every output of whole bytes -/

theorem sha3_224 (m : Bytes) :
    VG.Spec.Sha3.sha3_224 m = (bytesOfBitsLsb (n := 28) (SHA3_224 (bitsOfBytesLsb m))).toList :=
  sponge 144 (by decide) (by decide) m 28
theorem sha3_256 (m : Bytes) :
    VG.Spec.Sha3.sha3_256 m = (bytesOfBitsLsb (n := 32) (SHA3_256 (bitsOfBytesLsb m))).toList :=
  sponge 136 (by decide) (by decide) m 32
theorem sha3_384 (m : Bytes) :
    VG.Spec.Sha3.sha3_384 m = (bytesOfBitsLsb (n := 48) (SHA3_384 (bitsOfBytesLsb m))).toList :=
  sponge 104 (by decide) (by decide) m 48
theorem sha3_512 (m : Bytes) :
    VG.Spec.Sha3.sha3_512 m = (bytesOfBitsLsb (n := 64) (SHA3_512 (bitsOfBytesLsb m))).toList :=
  sponge 72 (by decide) (by decide) m 64
theorem shake128 (m : Bytes) (d : Nat) :
    VG.Spec.Sha3.shake128 m d = (bytesOfBitsLsb (SHAKE128 (bitsOfBytesLsb m) (8 * d))).toList :=
  sponge 168 (by decide) (by decide) m d
theorem shake256 (m : Bytes) (d : Nat) :
    VG.Spec.Sha3.shake256 m d = (bytesOfBitsLsb (SHAKE256 (bitsOfBytesLsb m) (8 * d))).toList :=
  sponge 136 (by decide) (by decide) m d

end Agree.Fips202
