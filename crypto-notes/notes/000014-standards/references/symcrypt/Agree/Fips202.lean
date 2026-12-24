import Standards.Fips202.Lemmas
import Spec.SHA3.Spec

/-! FIPS 202. The outside specification has width 1600 and strings of bits, with the same state array as the library. -/
namespace Agree.Fips202
open Standards Standards.Fips202
open Spec.SHA3 (State)

/-! ## The permutation -/

/-- Lanes and bits, as functions of their indices. -/
def lane (A : State) (x y : Fin 5) : Vector Bool 64 := A[x][y]
def bit (a : Vector Bool 64) (z : Fin 64) : Bool := a[z]

theorem get_eq (A : StateArray 1600) (x y z) : A[x, y, z] = bit (lane A x y) z := rfl

theorem lane_ofFn (f : Fin 5 → Fin 5 → Vector Bool 64) (x y : Fin 5) :
    lane (Vector.ofFn fun x => Vector.ofFn fun y => f x y) x y = f x y := by simp [lane]

def xor (a b : Vector Bool 64) : Vector Bool 64 := Vector.zipWith (· != ·) a b
theorem bit_xor (a b z) : bit (xor a b) z = (bit a z ^^ bit b z) := by simp [bit, xor]

theorem bit_rot (a : Vector Bool 64) (k : Nat) (z : Fin 64) : bit (a.rotateLeft k) z = bit a (((z : Int) - k) mod 64) := by
  have : (z.val + 64 - k % 64) % 64 = (((z : Int) - k) mod 64).val := by rw [val_mod]; omega
  simp only [bit, Vector.rotateLeft, Fin.getElem_fin, ← this, show ¬ 64 = 0 by omega, ↓reduceDIte, Vector.getElem_ofFn]

theorem theta (A : State) : Spec.SHA3.θ A = θ (b := 1600) A :=
  StateArray.ext (b := 1600) fun x y z => by
    have e1 : ∀ x : Fin 5, (x - 1) mod 5 = x - 1 := by decide
    have e2 : ∀ x : Fin 5, (x + 1) mod 5 = x + 1 := by decide
    let C (x) := xor (lane A x 0) (xor (lane A x 1) (xor (lane A x 2) (xor (lane A x 3) (lane A x 4))))
    have e : lane (Spec.SHA3.θ A) x y = xor (lane A x y) (xor (C (x - 1)) ((C (x + 1)).rotateLeft 1)) := by
      unfold Spec.SHA3.θ; rw [lane_ofFn]; simp only [Fin.getElem_fin, Vector.getElem_ofFn]; rfl
    rw [θ, get_array]
    simp only [get_eq, e, e1, e2, C, bit_xor, bit_rot, Bool.xor_assoc]
    rfl

theorem rho (A : State) : Spec.SHA3.ρ A = ρ (b := 1600) A :=
  StateArray.ext (b := 1600) fun x y z => by
    have : ∀ x y : Fin 5, Spec.SHA3.ρ.Offsets[x][y] = offset x y := by decide +kernel
    have e : lane (Spec.SHA3.ρ A) x y = (lane A x y).rotateLeft (Spec.SHA3.ρ.Offsets[x][y] % 64) := lane_ofFn ..
    rw [get_ρ, get_eq, get_eq, e, bit_rot, this]
    congr 1; ext; simp only [val_mod, w]; omega

theorem pi (A : State) : Spec.SHA3.π A = π (b := 1600) A :=
  StateArray.ext (b := 1600) fun x y z => by
    have e1 : ∀ x y : Fin 5, (x + 3 * y) mod 5 = x + 3 * y := by decide
    have e : lane (Spec.SHA3.π A) x y = lane A (x + 3 * y) x := lane_ofFn ..
    rw [π, get_array, get_eq, get_eq, e, e1]

theorem chi (A : State) : Spec.SHA3.χ A = χ (b := 1600) A :=
  StateArray.ext (b := 1600) fun x y z => by
    have e1 : ∀ x : Fin 5, (x + 1) mod 5 = x + 1 := by decide
    have e2 : ∀ x : Fin 5, (x + 2) mod 5 = x + 2 := by decide
    have e : lane (Spec.SHA3.χ A) x y =
        xor (lane A x y) (.zipWith (· && ·) ((lane A (x + 1) y).map (!·)) (lane A (x + 2) y)) := lane_ofFn ..
    rw [χ, get_array, get_eq, get_eq, get_eq, get_eq, e, e1, e2, bit_xor]
    simp [bit]

/-- For every `t ≥ 0`. -/
theorem rc (t : Nat) : Spec.SHA3.rc t = Standards.Fips202.rc t := by
  have e : ∀ t < 255, Spec.SHA3.rc t = Standards.Fips202.rc t := by decide +kernel
  have h : Spec.SHA3.rc t = Spec.SHA3.rc (t % 255) := by simp only [Spec.SHA3.rc, Nat.mod_mod]
  have h' : (t : Int) mod 255 = ((t % 255 : Nat) : Int) mod 255 := Fin.ext (by simp)
  rw [h, e _ (Nat.mod_lt _ (by decide))]; simp only [Standards.Fips202.rc, h']

theorem RC (ir : Nat) (z : Fin 64) : bit (Spec.SHA3.ι.RC ir) z = Standards.Fips202.RC 1600 ir z := by
  have e (j : Nat) : Standards.Fips202.rc (j + 7 * ir) = Spec.SHA3.rc (j + 7 * ir) := by rw [rc]; rfl
  have (c : Nat → Bool) : ∀ z : Fin 64, bit (((((((Vector.replicate 64 false).set 0 (c 0)).set 1 (c 1)).set 3 (c 2)).set 7
      (c 3)).set 15 (c 4)).set 31 (c 5) |>.set 63 (c 6)) z = (List.range 7).any fun j => z.val == 2 ^ j - 1 && c j := by
    simp [Fin.forall_fin_succ, bit, List.range_succ]
  simp only [Standards.Fips202.RC, e]
  refine Eq.trans (congrArg (bit · z) ?_) (this (fun j => Spec.SHA3.rc (j + 7 * ir)) z)
  simp only [Spec.SHA3.ι.RC, Std.Legacy.Range.forIn'_eq_forIn'_range']
  rfl

theorem iota (A : State) (ir : Nat) : Spec.SHA3.ι A ir = ι (b := 1600) A ir :=
  StateArray.ext (b := 1600) fun x y z => by
    have e : lane (Spec.SHA3.ι A ir) x y =
        if x = 0 ∧ y = 0 then xor (lane A x y) (Spec.SHA3.ι.RC ir) else lane A x y := lane_ofFn ..
    rw [get_ι, get_eq, get_eq, e, ← RC]
    split
    · exact bit_xor ..
    · rfl

/-- For every state and every round index `ir ≥ 0`. -/
theorem rnd (A : State) (ir : Nat) : Spec.SHA3.Rnd A ir = Rnd (b := 1600) A ir := by
  rw [Spec.SHA3.Rnd, iota, chi, pi, rho, theta, Rnd]

theorem stringToState (S : Vector Bool 1600) : Spec.SHA3.stringToState S = toStateArray S := rfl

theorem stateToString (A : State) : Spec.SHA3.stateToString A = toBitString (b := 1600) A := by
  ext i h
  have h : i < 1600 := h
  rw [getElem_toBitString _ ⟨i / 64 % 5, by omega⟩ ⟨i / 64 / 5, by omega⟩ ⟨i % 64, by simp [w]; omega⟩ i (by simp [w]; omega)]
  simp [Spec.SHA3.stateToString]

theorem KECCAK_p_fold (nr : Nat) (S : Vector Bool 1600) : Spec.SHA3.KECCAK_p nr S = Spec.SHA3.stateToString
    ((List.range' (24 - nr) (24 - (24 - nr))).foldl Spec.SHA3.Rnd (Spec.SHA3.stringToState S)) := by
  simp [Spec.SHA3.KECCAK_p]; rfl

/-- For at most 24 rounds. -/
theorem KECCAK_p (nr : Nat) (h : nr ≤ 24) (S : Vector Bool 1600) :
    Spec.SHA3.KECCAK_p nr S = Standards.Fips202.KECCAK_p 1600 nr S := by
  have r : ∀ nr ≤ 24, fromTo (12 + 2 * l 1600 - (nr : Nat)) (12 + 2 * l 1600 - 1) =
      (List.range' (24 - nr) (24 - (24 - nr))).map Nat.cast := by decide
  rw [KECCAK_p_eq, r _ h, List.foldl_map, KECCAK_p_fold, stateToString, stringToState]
  simp only [← rnd]

theorem KECCAK_f (S : Vector Bool 1600) : Spec.SHA3.KECCAK_f S = Standards.Fips202.KECCAK_p 1600 24 S :=
  KECCAK_p 24 (by decide) S

/-! ## The sponge -/

theorem toList_append {m n} (a : Vector Bool m) (c : Vector Bool n) : (Vector.append a c).toList = a.toList ++ c.toList :=
  Vector.toList_append

theorem toList_slice {α n} (v : Vector α n) (o l h) : (Spec.slice v o l h).toList = (v.toList.drop o).take l :=
  List.ext_getElem (by simp; omega) fun i _ _ => by simp [Spec.slice]

/-- For every `x > 0` and `m`. -/
theorem pad (x m : Nat) [NeZero x] : (Spec.SHA3.«pad10*1» x m).toList = pad10s1 x m := by
  simp only [Spec.SHA3.«pad10*1», toList_append, pad10s1, Vector.toList_replicate]; rfl

theorem absorb {m r} (f) (P : Vector Bool m) (hr : r < 1600) (h1 h2) :
    Spec.SHA3.SPONGE.absorb f r P h1 h2 = Standards.Fips202.absorb f r hr P.toList := by
  have : Spec.SHA3.SPONGE.absorb f r P h1 h2 = (Spec.SHA3.blocks P r h2 h1).toList.foldl
      (fun S Pi => f (Vector.zipWith (· != ·) S (Spec.Bits.zeroExtend Pi 1600))) (Spec.Bits.ofNatLE 0) := by
    simp [Spec.SHA3.SPONGE.absorb, ← Vector.foldl_toList]; rfl
  have e : (Spec.SHA3.blocks P r h2 h1).toList = (List.finRange (P.toList.length / r)).map (block r P.toList) :=
    List.ext_getElem (by simp) fun i _ _ => Vector.toList_inj.1 (by simp [Spec.SHA3.blocks, toList_slice, Nat.mul_comm])
  rw [this, e, List.foldl_map, Standards.Fips202.absorb]
  refine congr (congr (congrArg _ ?_) ?_) rfl
  · funext S i; refine congrArg f ?_; ext k hk
    generalize block _ _ i = X
    by_cases h : k < r <;> simp [Spec.Bits.zeroExtend, Vector.getElem_append, h]
  · ext k hk; simp [Spec.Bits.ofNatLE]

theorem squeeze {m d r} (f) (hr) (Z : Vector Bool m) (S : Vector Bool 1600) :
    Spec.SHA3.SPONGE.squeeze (d := d) f r Z S hr = Standards.Fips202.squeeze f r d hr S Z.toList := by
  fun_induction Spec.SHA3.SPONGE.squeeze (d := d) f r Z S hr with
  | case1 m Z S h =>
    ext i hi; simp [getElem_squeeze, Spec.SHA3.Trunc, Spec.slice, show i < m by omega]
  | case2 m Z S hr h X S' e ih =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    rw [ih, toList_append, Standards.Fips202.squeeze.eq_1 (S := S), Spec.SHA3.Trunc, toList_slice]
    split
    next h =>
      rw [Standards.Fips202.squeeze, dif_pos (by simp at h ⊢; omega)]
      exact Vector.toList_inj.1 (List.take_append_of_le_length h)
    next => rfl

/-- For every `f` on 1600 bits, rate, message and length of output. -/
theorem SPONGE {n} (f) (r) (N : Vector Bool n) (d hr h) :
    Spec.SHA3.SPONGE f r N d hr h = Standards.Fips202.SPONGE f pad10s1 r N.toList d hr := by
  have : NeZero r := ⟨by omega⟩
  simp only [Spec.SHA3.SPONGE, Id.run, squeeze, absorb _ _ hr.2, toList_append, pad, ← Vector.length_toList (xs := N)]
  simp [Standards.Fips202.SPONGE, Standards.Fips202.absorb]

/-- For capacities below 1536, which the outside definition asks for. The library has those below 1600. -/
theorem KECCAK {n} (c) (N : Vector Bool n) (d h) :
    Spec.SHA3.KECCAK c N d h = Standards.Fips202.KECCAK c N.toList d ⟨h.1, by omega⟩ := by
  rw [Spec.SHA3.KECCAK, SPONGE, funext KECCAK_f]; rfl

/-! ## The functions on bits, for every message and length of output -/

variable {n : Nat}

theorem SHA3_224 (M : Vector Bool n) : Spec.SHA3.SHA3_224 M = Standards.Fips202.SHA3_224 M.toList := by
  rw [Spec.SHA3.SHA3_224, KECCAK, toList_append]; rfl
theorem SHA3_256 (M : Vector Bool n) : Spec.SHA3.SHA3_256 M = Standards.Fips202.SHA3_256 M.toList := by
  rw [Spec.SHA3.SHA3_256, KECCAK, toList_append]; rfl
theorem SHA3_384 (M : Vector Bool n) : Spec.SHA3.SHA3_384 M = Standards.Fips202.SHA3_384 M.toList := by
  rw [Spec.SHA3.SHA3_384, KECCAK, toList_append]; rfl
theorem SHA3_512 (M : Vector Bool n) : Spec.SHA3.SHA3_512 M = Standards.Fips202.SHA3_512 M.toList := by
  rw [Spec.SHA3.SHA3_512, KECCAK, toList_append]; rfl
theorem SHAKE128 (M : Vector Bool n) (d : Nat) : Spec.SHA3.SHAKE128 M d = Standards.Fips202.SHAKE128 M.toList d := by
  rw [Spec.SHA3.SHAKE128, KECCAK, toList_append]; rfl
theorem SHAKE256 (M : Vector Bool n) (d : Nat) : Spec.SHA3.SHAKE256 M d = Standards.Fips202.SHAKE256 M.toList d := by
  rw [Spec.SHA3.SHAKE256, KECCAK, toList_append]; rfl
theorem RawSHAKE128 (M : Vector Bool n) (d : Nat) : Spec.SHA3.RawSHAKE128 M d = Standards.Fips202.RawSHAKE128 M.toList d := by
  rw [Spec.SHA3.RawSHAKE128, KECCAK, toList_append]; rfl
theorem RawSHAKE256 (M : Vector Bool n) (d : Nat) : Spec.SHA3.RawSHAKE256 M d = Standards.Fips202.RawSHAKE256 M.toList d := by
  rw [Spec.SHA3.RawSHAKE256, KECCAK, toList_append]; rfl

/-! ## The functions on bytes -/

theorem bitsToBytes (v : Vector Bool (8 * n)) : Spec.bitsToBytes v = bytesOfBitsLsb v := by
  have : ∀ a b c d e f g h : Bool, Fin.foldl 8 (fun (acc : BitVec 8) (j : Fin 8) =>
      acc + (#v[a, b, c, d, e, f, g, h][j]).toNat * (2 ^ j.val)) 0 = .ofNat 8 (natOfBitsLsb [a, b, c, d, e, f, g, h]) := by
    decide +kernel
  ext1 i hi
  simp only [Spec.bitsToBytes, bytesOfBitsLsb, Vector.getElem_ofFn]
  refine Eq.trans ?_ ((this v[8 * i] v[8 * i + 1] v[8 * i + 2] v[8 * i + 3] v[8 * i + 4] v[8 * i + 5] v[8 * i + 6] v[8 * i + 7]).trans rfl)
  congr 1; funext acc j
  match j with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => rfl

theorem bytesToBits (m : Vector (BitVec 8) n) : (Spec.bytesToBits m).toList = bitsOfBytesLsb m.toList := by
  have : m = bytesOfBitsLsb (Spec.bytesToBits m) := by
    ext i hi j hj
    simp [bytesOfBitsLsb, Spec.bytesToBits, ← BitVec.getLsbD_eq_getElem, BitVec.getLsbD_ofNat, testBit_natOfBitsLsb, hj,
      show (8 * i + j) / 8 = i by omega, Nat.mod_eq_of_lt hj, BitVec.testBit_toNat]
  rw [← bitsOfBytesLsb_bytesOfBitsLsb, ← this]

theorem sha3_224 (m : Vector (BitVec 8) n) :
    Spec.SHA3.sha3_224 m = bytesOfBitsLsb (n := 28) (Standards.Fips202.SHA3_224 (bitsOfBytesLsb m.toList)) := by
  rw [Spec.SHA3.sha3_224, bitsToBytes, SHA3_224, bytesToBits]
theorem sha3_256 (m : Vector (BitVec 8) n) :
    Spec.SHA3.sha3_256 m = bytesOfBitsLsb (n := 32) (Standards.Fips202.SHA3_256 (bitsOfBytesLsb m.toList)) := by
  rw [Spec.SHA3.sha3_256, bitsToBytes, SHA3_256, bytesToBits]
theorem sha3_384 (m : Vector (BitVec 8) n) :
    Spec.SHA3.sha3_384 m = bytesOfBitsLsb (n := 48) (Standards.Fips202.SHA3_384 (bitsOfBytesLsb m.toList)) := by
  rw [Spec.SHA3.sha3_384, bitsToBytes, SHA3_384, bytesToBits]
theorem sha3_512 (m : Vector (BitVec 8) n) :
    Spec.SHA3.sha3_512 m = bytesOfBitsLsb (n := 64) (Standards.Fips202.SHA3_512 (bitsOfBytesLsb m.toList)) := by
  rw [Spec.SHA3.sha3_512, bitsToBytes, SHA3_512, bytesToBits]
theorem shake128 (m : Vector (BitVec 8) n) (d : Nat) :
    Spec.SHA3.shake128 m d = bytesOfBitsLsb (Standards.Fips202.SHAKE128 (bitsOfBytesLsb m.toList) (8 * d)) := by
  rw [Spec.SHA3.shake128, bitsToBytes, SHAKE128, bytesToBits]
theorem shake256 (m : Vector (BitVec 8) n) (d : Nat) :
    Spec.SHA3.shake256 m d = bytesOfBitsLsb (Standards.Fips202.SHAKE256 (bitsOfBytesLsb m.toList) (8 * d)) := by
  rw [Spec.SHA3.shake256, bitsToBytes, SHAKE256, bytesToBits]

end Agree.Fips202
