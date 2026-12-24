import VrfRefine.TableVrfHash.Statement.Sha256
import Forms.Sha256Bits
/-! # SHA-256 on lists, the form in which the proofs compute -/
namespace VrfRefine.Sha256
open Vrf.Hash
open Common (Bytes)
abbrev W := BitVec 32
def K : List W := [
  0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
  0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
  0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
  0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
  0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
  0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
  0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
  0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2]
def H0 : List W := [0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a, 0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19]
def ch (x y z : W) : W := (x &&& y) ^^^ (~~~x &&& z)
def maj (x y z : W) : W := (x &&& y) ^^^ (x &&& z) ^^^ (y &&& z)
def bigS0 (x : W) : W := x.rotateRight 2 ^^^ x.rotateRight 13 ^^^ x.rotateRight 22
def bigS1 (x : W) : W := x.rotateRight 6 ^^^ x.rotateRight 11 ^^^ x.rotateRight 25
def s0 (x : W) : W := x.rotateRight 7 ^^^ x.rotateRight 18 ^^^ x >>> 3
def s1 (x : W) : W := x.rotateRight 17 ^^^ x.rotateRight 19 ^^^ x >>> 10
/-- A one bit, zeros, and the length in bits, to a multiple of 64 bytes. -/
def pad (m : Bytes) : Bytes := m ++ [0x80] ++ List.replicate ((119 - m.length % 64) % 64) 0 ++ be 8 (8 * m.length)
/-- The four bytes from place j, most significant first. -/
def word (p : Bytes) (j : ℕ) : W := .ofNat 32 (2 ^ 24 * p[j]!.val + 2 ^ 16 * p[j + 1]!.val + 2 ^ 8 * p[j + 2]!.val + p[j + 3]!.val)
def block (p : Bytes) (i : ℕ) : List W := (List.range 16).map fun t => word p (64 * i + 4 * t)
/-- The first 16 + n words of the message schedule. -/
def schedule (b : List W) : ℕ → List W
  | 0 => b
  | n + 1 => let w := schedule b n; w ++ [s1 w[n + 14]! + w[n + 9]! + s0 w[n + 1]! + w[n]!]
/-- One round on the working variables a to h. -/
def round (s : List W) (k w : W) : List W :=
  let t1 := s[7]! + bigS1 s[4]! + ch s[4]! s[5]! s[6]! + k + w
  let t2 := bigS0 s[0]! + maj s[0]! s[1]! s[2]!
  [t1 + t2, s[0]!, s[1]!, s[2]!, s[3]! + t1, s[4]!, s[5]!, s[6]!]
def compress (h b : List W) : List W :=
  let w := schedule b 48
  List.zipWith (· + ·) h ((List.range 64).foldl (fun s t => round s K[t]! w[t]!) h)
def plain (m : Bytes) : Bytes :=
  let p := pad m
  ((List.range (p.length / 64)).foldl (fun h i => compress h (block p i)) H0).flatMap fun x => be 4 x.toNat

open Standards hiding Bytes block
open Standards.Fips180 hiding word
open Agree.Sha2 (pad64 block64 toList_eight)
abbrev up (m : Bytes) : Standards.Bytes := m.map (BitVec.ofFin (w := 8))
theorem up_be (n x : ℕ) : up (be n x) = (bytesBE (n := n) (.ofNat _ x)).toList := by
  refine List.ext_getElem (by simp [be]) fun i hi _ => ?_
  have hi : i < n := by simpa [be] using hi
  have e (a : ℕ) : BitVec.ofFin (w := 8) (Fin.ofNat 256 a) = .ofNat 8 a := rfl
  ext z hz
  simp only [be, bytesBE, bytesLE, List.getElem_map, List.getElem_reverse, List.getElem_range, List.length_range, e,
    Vector.getElem_toList, Vector.getElem_reverse, Vector.getElem_ofFn, ← BitVec.getLsbD_eq_getElem,
    BitVec.getLsbD_ofNat, BitVec.getLsbD_extractLsb', show 256 = 2 ^ 8 from rfl, ← Nat.pow_mul, Nat.testBit_div_two_pow]
  rw [decide_eq_true (show 8 * (n - 1 - i) + z < 8 * n by omega), Bool.true_and, Nat.add_comm]
theorem up_pad (m : Bytes) : up (pad m) = pad64 (up m) := by
  simp only [pad, pad64, List.map_append, up_be, List.length_map, List.map_replicate]; rfl
theorem block_eq (p : Bytes) (i : ℕ) (h : 64 * i + 64 ≤ p.length) : block p i = (block64 (up p) i).toList := by
  refine List.ext_getElem (by simp [block]) fun t _ ht => ?_
  have ht : t < 16 := by simpa using ht
  simp only [block, block64, List.getElem_map, List.getElem_range, Vector.getElem_toList, Vector.getElem_ofFn]
  generalize hj : 64 * i + 4 * t = j
  have e : (p.drop j).take 4 = [p[j]!, p[j + 1]!, p[j + 2]!, p[j + 3]!] := by
    refine List.ext_getElem (by simp; omega) fun i hi _ => ?_
    match i with
    | 0 | 1 | 2 | 3 => simp [getElem!_pos, show j < p.length ∧ j + 1 < p.length ∧ j + 2 < p.length ∧ j + 3 < p.length by omega]
    | i + 4 => simp at hi
  rw [word, ← List.map_drop, ← List.map_take, e]
  simp only [natOfBytesBE, natOfBytesLE, List.map, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append, List.foldr,
    BitVec.toNat_ofFin]
  congr 1; omega
theorem schedule_eq (B : Block 32) (n : ℕ) : schedule B.toList n = (SHA256.schedule B (16 + n)).toList := by
  induction n with
  | zero =>
    refine List.ext_getElem (by simp [schedule]) fun t _ ht => ?_
    have ht : t < 16 := by simpa using ht
    rw [Vector.getElem_toList, SHA256.getElem_schedule, dif_pos (by omega)]; rfl
  | succ n ih =>
    rw [schedule, ih, ← Nat.add_assoc, SHA256.schedule, dif_neg (by omega), Vector.toList_push]
    simp (disch := rw [Vector.length_toList]; omega) only [getElem!_pos, Vector.getElem_toList, SHA256.σ0, SHA256.σ1,
      ROTR_eq_rotateRight, show 16 + n - 2 = n + 14 by omega, show 16 + n - 7 = n + 9 by omega, show 16 + n - 15 = n + 1 by omega,
      show 16 + n - 16 = n by omega]
    rfl
theorem compress_eq (H : Vector W 8) (B : Block 32) : compress H.toList B.toList = (SHA256.processBlock H B).toList := by
  let list (s : W × W × W × W × W × W × W × W) :=
    [s.1, s.2.1, s.2.2.1, s.2.2.2.1, s.2.2.2.2.1, s.2.2.2.2.2.1, s.2.2.2.2.2.2.1, s.2.2.2.2.2.2.2]
  have step (s k w) : round (list s) k w = list (SHA256.round k w s) := by
    simp only [SHA256.round, SHA256.Sigma0, SHA256.Sigma1, ROTR_eq_rotateRight]; rfl
  have range : List.range 64 = (List.finRange 64).map Fin.val := by decide
  rw [compress, schedule_eq B 48, SHA256.processBlock_eq, range, List.foldl_map, toList_eight H, show K = SHA256.K.toList from rfl]
  rw [show [H[0], H[1], H[2], H[3], H[4], H[5], H[6], H[7]] = list (H[0], H[1], H[2], H[3], H[4], H[5], H[6], H[7]) from rfl,
    List.foldl_hom list (g₁ := fun s t => SHA256.round SHA256.K[t] (SHA256.schedule B 64)[t] s) fun s t => by rw [step]; simp]
  simp [list, BitVec.add_comm]
theorem plain_eq (m : Bytes) : plain m = (Agree.Sha2.hash64 SHA256.H0 (up m)).toList.flatMap fun x => be 4 x.toNat := by
  have loop (L : List ℕ) (hL : ∀ i ∈ L, i < (pad m).length / 64) (H : Vector W 8) :
      L.foldl (fun h i => compress h (block (pad m) i)) H.toList =
        (L.foldl (fun H i => SHA256.processBlock H (block64 (up (pad m)) i)) H).toList := by
    induction L generalizing H with
    | nil => rfl
    | cons i L ih =>
      obtain ⟨hi, hL⟩ := List.forall_mem_cons.1 hL
      rw [List.foldl_cons, block_eq _ _ (by omega), compress_eq, ih hL, List.foldl_cons]
  rw [plain, show H0 = SHA256.H0.toList from rfl, loop _ fun _ => List.mem_range.1, Agree.Sha2.hash64, ← up_pad, List.length_map]
theorem long_eq (M : Standards.Bytes) (k) (hk : k = 8 * M.length / 2 ^ 64 * 2 ^ 64) (h) : SHA256.hashComputation SHA256.H0
    (parse512 ((bitsOfBytesMsb M).take k ++ pad512 ((bitsOfBytesMsb M).drop k) h)) = Agree.Sha2.hash64 SHA256.H0 M := by
  have e : (bitsOfBytesMsb M).take k ++ pad512 ((bitsOfBytesMsb M).drop k) h = bitsOfBytesMsb (pad64 M) := by
    rw [Agree.Sha2.pad512_eq', ← List.append_assoc, List.take_append_drop, List.length_drop, length_bitsOfBytesMsb,
      show (959 - (8 * M.length - k) % 512) % 512 = 7 + 8 * ((119 - M.length % 64) % 64) by omega,
      show BitVec.ofNat 64 (8 * M.length - k) = .ofNat 64 (8 * M.length) from BitVec.eq_of_toNat_eq (by simp; omega),
      ← List.replicate_append_replicate]
    simp only [pad64, bitsOfBytesMsb_append, Agree.Sha2.bits_zeros, bitsOfBytesMsb_bytesBE, List.append_assoc,
      show bitsOfBytesMsb [0x80] = [true] ++ .replicate 7 false by decide +kernel]
    rfl
  rw [SHA256.hashComputation_eq, Agree.Sha2.hash64, ← List.foldl_map (f := block64 _), e]
  congr 1
  refine List.ext_getElem (by simp; omega) fun i hi _ => Vector.ext fun j hj => ?_
  rw [Vector.getElem_toList, getElem_parse512, List.getElem_map, List.getElem_range, block64, Vector.getElem_ofFn,
    ← natOfBitsMsb_bitsOfBytesMsb, bitsOfBytesMsb_take, bitsOfBytesMsb_drop]
  congr 4; dsimp only; omega
theorem sha256_eq (m : Bytes) : sha256 m = plain m := by
  rw [plain_eq, sha256]
  split
  · rw [Agree.Sha2.SHA256_eq, Agree.Sha2.bytes, List.map_flatMap]
    refine List.flatMap_congr fun x _ => ?_
    rw [← show up _ = (bytesBE (n := 4) x).toList from by simpa using up_be 4 x.toNat, List.map_map]
    exact List.map_id _
  · dsimp only; rw [long_eq _ _ (by rw [length_bitsOfBytesMsb])]
end VrfRefine.Sha256
