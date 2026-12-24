import Forms.Blake2b

/-! BLAKE2b of RFC 7693, without a key and with a personal string. The string is two words of the parameter block, which
the RFC sets to zero. -/
namespace Words
open Standards Standards.Rfc7693
attribute [local instance] BLAKE2b

/-- The initial state for `nn` bytes of output: the IV plus the parameter block with the personal string. -/
def blake2bInit (nn : Byte) (p₀ p₁ : BitVec 64) : Vector (BitVec 64) 8 :=
  .zipWith (· ^^^ ·) IV (((p 0 nn).set 6 p₀).set 7 p₁)

/-- The state after the loop of 3.3 over the blocks of `data`. The digest is its first `nn` bytes. -/
def blake2b (nn : Byte) (p₀ p₁ : BitVec 64) (data : Bytes) : Vector (BitVec 64) 8 :=
  let n := dd 0 data.length
  let d : Vector (Vector Byte bb) n := blocks [] data
  (List.finRange n).foldl (init := blake2bInit nn p₀ p₁) fun h (i : Fin n) =>
    F h (words d[i]) (.ofNat _ (min data.length (128 * i + 128))) (i.val + 1 = n)

/-- BLAKE2b-512 of one block of sixteen words. -/
def blake2bBlock (p₀ p₁ : BitVec 64) (m : Vector (BitVec 64) 16) : Vector (BitVec 64) 8 :=
  F (blake2bInit 64 p₀ p₁) m 128 true

open Agree.Blake2b

/-- Over any IV, so that no kernel computes with the words. -/
theorem zipWith_set (iv : Vector W 8) {a c n : W} (p₀ p₁ : W) (h : a = c ^^^ n) :
    .zipWith (· ^^^ ·) iv ((#v[a, 0, 0, 0, 0, 0, 0, 0].set 6 p₀).set 7 p₁) =
      ((iv.set 0 (iv[0] ^^^ c ^^^ n)).set 6 (iv[6] ^^^ p₀)).set 7 (iv[7] ^^^ p₁) := by
  ext1 i hi
  rw [Vector.getElem_zipWith, h, BitVec.xor_assoc]
  match i with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => simp
  | i + 8 => omega

theorem blake2bInit_eq (nn : Byte) (p₀ p₁ : BitVec 64) : blake2bInit nn p₀ p₁ = personal (nn.setWidth 64) p₀ p₁ := by
  have e : ∀ n : Fin 256, BitVec.ofNat 64 (natOfBytesLE [.ofFin n, 0, 1, 1]) =
    0x01010000 ^^^ (BitVec.ofFin n : Byte).setWidth 64 := by decide +kernel
  obtain ⟨n⟩ := nn
  rw [blake2bInit, p, personal]
  exact zipWith_set _ _ _ (e n)

theorem blake2b_eq (nn : Byte) (p₀ p₁ : BitVec 64) (data : Bytes) :
    blake2b nn p₀ p₁ data = chain (personal (nn.setWidth 64) p₀ p₁) data := by
  have n : dd 0 data.length = (data.length - 1) / 128 + 1 := by
    show (if _ then 1 else (0 + 127) / 128 + (data.length + 127) / 128) = _
    by_cases c : data.length = 0 <;> simp [c]; omega
  have zero (X : Bytes) (k : Nat) : natOfBytesLE (X ++ .replicate k 0) = natOfBytesLE X := by
    rw [natOfBytesLE, List.foldr_append]
    congr 1
    induction k <;> simp_all [List.replicate_succ]
  have bl (i) (hi : i < dd 0 data.length) : words (blocks [] data)[i] = block data i := by
    ext1 j hj
    obtain ⟨k, hk⟩ : ∃ k, (if ([] : Bytes).length = 0 ∧ data.length = 0 then .replicate bb 0 else pad [] ++ pad data) =
        data ++ .replicate k 0 := by
      split
      next h => exact ⟨bb, by rw [List.eq_nil_of_length_eq_zero h.2]; rfl⟩
      next => exact ⟨_, rfl⟩
    simp only [words, word, blocks, Agree.Blake2b.block, Vector.getElem_ofFn, toList_block, hk, List.drop_take,
      List.take_take, List.drop_drop, List.drop_append, List.take_append, List.drop_replicate, List.take_replicate, zero]
    congr 4 <;> simp [w, bb] <;> omega
  have range (k) : List.range k = (List.finRange k).map Fin.val := List.ext_getElem (by simp) (by simp)
  rw [blake2b, chain, blake2bInit_eq]
  simp only [← n, range, List.foldl_map]
  refine congrArg (List.foldl · _ _) (funext fun h => funext fun i => ?_)
  rw [← bl i i.2]
  exact congrArg _ (decide_eq_decide.2 (by omega))

/-- With zeros for the personal string, this is the digest of the RFC. -/
theorem blake2b_zero (nn : Byte) (data : Bytes) (h : Ranges data.length 0 nn.toNat) :
    (digest nn.toNat [] data h).toList = (bytes (blake2b nn 0 0 data)).toList.take nn.toNat := by
  rw [blake2b_eq, digest_eq, BitVec.ofNat_toNat]

/-- The block form is the hash of the 128 bytes. -/
theorem blake2b_block (p₀ p₁ : BitVec 64) (x : Vector Byte 128) :
    blake2b 64 p₀ p₁ x.toList = blake2bBlock p₀ p₁ (words x) := by
  rw [blake2b_eq, blake2bBlock, blake2bInit_eq, chain, Vector.length_toList]
  refine congrArg (F _ · 128 true) (?_ : block x.toList 0 = _)
  ext1 j hj
  simp only [words, word, Agree.Blake2b.block, Vector.getElem_ofFn, toList_block]
  congr 4 <;> simp [w] <;> omega

end Words
