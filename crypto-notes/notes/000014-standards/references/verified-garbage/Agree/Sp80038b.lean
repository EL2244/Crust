import Agree.Sp80038a
import Standards.Sp80038b.Lemmas
import VerifiedGarbage.Spec.Cmac

/-! SP 800-38B, in the reading of Agree/Sp80038a.lean. The outside block size `k` counts bytes, so that `b = 8k`, and
messages and MACs are whole bytes. -/
namespace Agree.Sp80038b
open Standards Standards.Sp80038a Standards.Sp80038b Agree.Sp80038a
open VG.Spec
variable {n k : Nat}

theorem zeros (k : Nat) : Same (Cmac.zeros k) (zeros (8 * k)) :=
  List.ext_getElem (by simp [Cmac.zeros]) fun i _ _ => by simp [Cmac.zeros, getElem_bitsOfBytesMsb]

/-- Every pair of strings of one length. -/
theorem xor {x y : Bytes} {X Y : Vector Bool n} (ex : Same x X) (ey : Same y Y) : Same (Cmac.xor x y) (X ^^^ Y) :=
  Sp80038a.xor ex ey

/-- Every string. -/
theorem shiftLeft1 {x : Bytes} {X : Vector Bool n} (e : Same x X) : Same (Cmac.shiftLeft1 x) (shiftLeft X) := by
  have byte (a c : Byte) : (bitsMsb (a <<< 1 ||| c >>> 7)).toList = (bitsMsb a).toList.tail ++ [c.msb] := by
    refine List.ext_getElem (by simp) fun i h _ => ?_
    simp at h
    have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [BitVec.msb_eq_getLsbD_last]
  have head (a : Byte) : (bitsMsb a).toList = a.msb :: (bitsMsb a).toList.tail := by
    refine List.ext_getElem (by simp) fun i h _ => ?_
    cases i <;> simp [BitVec.msb_eq_getLsbD_last]
  have (x : Bytes) : bitsOfBytesMsb (Cmac.shiftLeft1 x) = (bitsOfBytesMsb x ++ [false]).tail := by
    induction x with
    | nil => rfl
    | cons a x ih =>
      rcases x with _ | ⟨c, x⟩
      · simpa [Cmac.shiftLeft1, bitsOfBytesMsb_cons] using byte a 0
      · simp only [Cmac.shiftLeft1, List.drop_succ_cons, List.drop_zero, List.cons_append, List.zipWith_cons_cons] at *
        rw [bitsOfBytesMsb_cons, ih, byte, bitsOfBytesMsb_cons a, bitsOfBytesMsb_cons c, head a, head c]; simp
  rw [Same, this, e, shiftLeft, LSB, toList_first, List.take_of_length_le (by simp)]; simp

/-- Every string but the empty one. -/
theorem msb1 {x : Bytes} {X : Vector Bool n} (e : Same x X) (h) : #v[Cmac.msb1 x] = MSB 1 X h := by
  have := e.length
  rcases x with _ | ⟨a, x⟩
  · simp at h this; omega
  · ext i hi; simp [← e, Cmac.msb1, getElem_bitsOfBytesMsb, show i = 0 by omega, BitVec.msb_eq_getLsbD_last]

/-- The padding in step 4 of 6.2, on every string shorter than a block. -/
theorem padding {u : Nat} {x : Bytes} {X : Vector Bool u} (e : Same x X) (h : u < 8 * k) :
    Same (x ++ [0x80] ++ Cmac.zeros (k - x.length - 1))
      (X ++ (#v[1] : Vector Bool 1) ++ Standards.zeros (8 * k - u - 1)) := by
  have := e.length
  rw [Same, bitsOfBytesMsb_append, bitsOfBytesMsb_append, e, zeros, Vector.toList_append, Vector.toList_append,
    show bitsOfBytesMsb [0x80] = [true] ++ List.replicate 7 false by decide +kernel, Vector.toList_replicate,
    Vector.toList_replicate, show 8 * k - u - 1 = 7 + 8 * (k - x.length - 1) by omega,
    ← List.replicate_append_replicate]
  simp only [List.append_assoc]; rfl

instance : BlockSize (8 * 16) := inferInstanceAs (BlockSize 128)
instance : BlockSize (8 * 8) := inferInstanceAs (BlockSize 64)

variable [BlockSize (8 * k)]

/-- Blocks of 16 and of 8 bytes. -/
theorem rb : Same (Cmac.rb k) (R (8 * k)) := by
  obtain rfl | rfl : k = 16 ∨ k = 8 := by have := BlockSize.eq (8 * k); omega
  · show bitsOfBytesMsb (Cmac.rb 16) = R₁₂₈.toList; decide +kernel
  · show bitsOfBytesMsb (Cmac.rb 8) = R₆₄.toList; decide +kernel

/-- Steps 2 and 3 of 6.1, on every block. -/
theorem dbl {x : Bytes} {X : Block (8 * k)} (e : Same x X) (h) :
    Same (Cmac.dbl k x) (if MSB 1 X h = #v[0] then shiftLeft X else shiftLeft X ^^^ R (8 * k)) := by
  rw [← msb1 e, Cmac.dbl]
  cases Cmac.msb1 x
  · exact shiftLeft1 e
  · exact xor (shiftLeft1 e) rb

variable {ciph : Cmac.Cipher} {CIPH_K : Block (8 * k) → Block (8 * k)} (hc : SameFunction ciph CIPH_K)
include hc

/-- Every cipher on blocks of 16 or 8 bytes, as in all that follows. -/
theorem subkeys : Same (Cmac.subkeys ciph k).1 (SUBK CIPH_K).1 ∧ Same (Cmac.subkeys ciph k).2 (SUBK CIPH_K).2 :=
  ⟨dbl (hc (zeros k)) _, dbl (dbl (hc (zeros k)) _) _⟩

omit [BlockSize (8 * k)] in
/-- Steps 5 and 6 of 6.2, on every sequence of blocks. -/
theorem chain {ms : List Bytes} {M : Vector (Block (8 * k)) n} (e : SameSequence ms M) :
    Same (Cmac.chain ciph (Cmac.zeros k) ms) (chain CIPH_K M) := by
  suffices ∀ (ms : List Bytes) (M : List (Block (8 * k))) c C, ms.map bitsOfBytesMsb = M.map (·.toList) → Same c C →
      Same (Cmac.chain ciph c ms) (M.foldl (fun C m => CIPH_K (C ^^^ m)) C) from this _ _ _ _ e (zeros k)
  intro ms
  induction ms with
  | nil =>
    rintro (_ | _) c C e h
    · exact h
    · simp at e
  | cons m ms ih =>
    rintro (_ | ⟨M₁, M⟩) c C e h
    · simp at e
    · exact ih M _ _ (List.cons.inj e).2 (hc (xor h (List.cons.inj e).1))

omit hc [BlockSize (8 * k)] in
/-- Step 4 of 6.2, on every string of at most a block. -/
theorem lastBlock {u : Nat} {k1 k2 x : Bytes} {K1 K2 : Block (8 * k)} {X : Vector Bool u}
    (e1 : Same k1 K1) (e2 : Same k2 K2) (e : Same x X) (h : u ≤ 8 * k) :
    Same (Cmac.lastBlock k k1 k2 x) (if whole : u = 8 * k then K1 ^^^ X.cast whole
      else K2 ^^^ (X ++ (#v[1] : Vector Bool 1) ++ Standards.zeros (8 * k - u - 1)).cast (by omega)) := by
  have := e.length
  rw [Cmac.lastBlock]
  split
  · rw [dif_yes (by omega)]; exact xor e1 e
  · rw [dif_no (by omega)]; exact xor e2 (padding e (by omega))

/-- Every message, the empty one among them, with the whole of `C_n` as the MAC. -/
theorem macFull (m : Bytes) : Same (Cmac.macFull ciph k m) (CMAC CIPH_K (bitsOfBytesMsb m) (8 * k)) := by
  have pos : 0 < k := by have := BlockSize.eq (8 * k); omega
  have : NeZero k := ⟨by omega⟩
  simp only [Cmac.macFull_eq, Cmac.macWith]
  generalize hn : (if m.length = 0 then 1 else (m.length + k - 1) / k) = n
  have s : 1 ≤ n ∧ k * (n - 1) ≤ m.length ∧ m.length ≤ k * (n - 1) + k ∧ (m.length = k * (n - 1) → n = 1) := by
    split at hn
    · subst hn; omega
    · have := count_rest k (l := m.length) (by omega)
      rw [rest, count, ceilDiv, show m.length + (k - 1) = m.length + k - 1 by omega, hn, Nat.mul_comm] at this
      omega
  have l : len(bitsOfBytesMsb (m.take (k * (n - 1)))) = (n - 1) * (8 * k) := by
    simp [Nat.mul_left_comm (n - 1), Nat.mul_comm (n - 1)]; omega
  have last : Same (m.drop (k * (n - 1)))
      (first (8 * (m.length - k * (n - 1))) (bitsOfBytesMsb (m.drop (k * (n - 1))))) :=
    (List.take_of_length_le (by simp)).symm
  have parts := bitsOfBytesMsb_append (m.take (k * (n - 1))) (m.drop (k * (n - 1)))
  rw [List.take_append_drop, last, ← flatten_segments (bitsOfBytesMsb (m.take _)) l] at parts
  rw [CMAC_eq _ _ _ _ _ _ parts s.1 (by omega), Same, MSB, toList_first, List.take_of_length_le (by simp), Cmac.chain,
    List.foldl_append]
  refine hc (xor (chain hc ?_) (lastBlock (subkeys hc).1 (subkeys hc).2 last (by omega)))
  refine (congrArg _ (List.ext_getElem ?_ fun i hi _ => ?_)).trans (segments _ l)
  · simp [Cfb.segments, Nat.min_eq_left s.2.1, pos]
  · have := Nat.mul_le_mul_left k (show i < n - 1 by simpa using hi)
    simp [Cfb.segments, List.drop_take, List.take_take, Nat.mul_succ] at *; omega

/-- Every message, and every length of the MAC up to a block. Beyond that the outside function gives the block. -/
theorem mac (m : Bytes) (t : Nat) (h) : Same (Cmac.mac ciph k t m) (CMAC CIPH_K (bitsOfBytesMsb m) (8 * t) h) := by
  rw [CMAC_MSB, Same, Cmac.mac, bitsOfBytesMsb_take, macFull hc]; rfl

/-- The outside specification leaves 6.3 to its caller. `VER` is the comparison with its MAC, for every string `T'`. -/
theorem ver (m T' : Bytes) (t : Nat) (h) :
    VER CIPH_K (8 * t) (bitsOfBytesMsb m) (bitsOfBytesMsb T') h ↔ Cmac.mac ciph k t m = T' := by
  rw [VER_iff, ← mac hc]; exact ⟨bitsOfBytesMsb_inj, congrArg _⟩

omit hc

open Fips197 in
/-- Every key of 16, 24 or 32 bytes, every message, and MACs of up to 16 bytes. -/
theorem aesCmac {Nk Nr : Nat} [Combination Nk Nr] (key : Vector Byte (4 * Nk)) (m : Bytes) (t : Nat) (h) :
    bitsOfBytesMsb (Cmac.aesCmac key.toList t m) = (CMAC (b := 128)
      (onBits (n := 16) (CIPHER · Nr (KEYEXPANSION Nk key))) (bitsOfBytesMsb m) (8 * t) h).toList :=
  mac (k := 16) (aes key).1 m t h

/-- Blocks of 64 bits. The library does not define TDEA, so both sides run the outside cipher. Every key, every
message, and MACs of up to 8 bytes. -/
theorem tdesCmac (key m : Bytes) (t : Nat) (h) : bitsOfBytesMsb (Cmac.tdesCmac key t m) = (CMAC (b := 64)
    (onBits (n := 8) (TripleDes.encryptBlock (TripleDes.expandKey key))) (bitsOfBytesMsb m) (8 * t) h).toList :=
  mac (k := 8) (cipher _) m t h

end Agree.Sp80038b
