import Agree.Bytes
import Theorems.Basic
import Standards.Rfc8439.Lemmas
import Wychelean.StreamCiphers.ChaCha.Basic

/-! RFC 8439, sections 2.1 to 2.4. Whole algorithms are compared in the words of the text, and by the last theorem in
its pseudocode. Their block function and cipher take a number of rounds, and are compared at the 20 of the text. -/
namespace Agree.Rfc8439
open Standards Standards.Rfc8439 Standards.Rfc8439.Pseudocode
open Wychelean.StreamCiphers
variable {n : Nat} (key : Vector UInt8 32) (counter : UInt32) (nonce : Vector UInt8 12) (s : ChaCha.State)

/-- Their words, as ours. -/
def state (v : Vector UInt32 n) : Vector Word n := v.map (·.toBitVec)

/-- 2.1, all words. -/
theorem quarterRound (a b c d : UInt32) :
    let (a', b', c', d') := ChaCha.quarterRound a b c d
    (a'.toBitVec, b'.toBitVec, c'.toBitVec, d'.toBitVec) = quarterRound a.toBitVec b.toBitVec c.toBitVec d.toBitVec :=
  rfl

/-- 2.2, every state and four different indices. Their function also takes repeated indices. -/
theorem qround (x y z w : Fin 16) (h) : state (ChaCha.qround x y z w s) = QUARTERROUND (state s) x y z w h := by
  simp only [ChaCha.qround, QUARTERROUND, state, Fin.getElem_fin, Vector.getElem_map, Vector.map_set]; rfl

/-- 2.3, every state. -/
theorem columnRound : state (ChaCha.columnRound s) = columnRound (state s) := by
  simp only [ChaCha.columnRound, Standards.Rfc8439.columnRound, ← qround]

/-- 2.3, every state. -/
theorem diagonalRound : state (ChaCha.diagonalRound s) = diagonalRound (state s) := by
  simp only [ChaCha.diagonalRound, Standards.Rfc8439.diagonalRound, ← qround]

/-- 2.3.1, every state. -/
theorem doubleRound : state (ChaCha.doubleRound s) = inner_block (state s) := by
  rw [ChaCha.doubleRound, diagonalRound, columnRound, inner_block_eq]

/-- 2.3.1, every state and even number of rounds. The text has 20. -/
theorem rounds (k : Nat) : state (ChaCha.rounds (2 * k) s) = Nat.repeat inner_block k (state s) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Nat.repeat, ← ih, ← doubleRound, ChaCha.rounds, Nat.mul_succ, Fin.foldl_succ_last, Fin.foldl_succ_last,
      if_no (by simp), if_yes (by simp)]
    rfl

/-- 2.3.1, the rounds and the addition, from every initial state. -/
theorem block : state (ChaCha.block 20 s) = Nat.repeat inner_block 10 (state s) + state s := by
  rw [← rounds, ChaCha.block]
  exact Vector.ext fun i _ => by simp [state]

/-- 2.3, every string of whole words. -/
theorem wordsOfBytesLE (x : Vector UInt8 (4 * n)) : state (ChaCha.wordsOfBytesLE x) = words (bytes x) := by
  ext1 i hi
  simp only [state, ChaCha.wordsOfBytesLE, words, Vector.getElem_map, Vector.getElem_ofFn]
  refine ((BitVec.ofNat_toNat ..).trans (BitVec.setWidth_eq _)).symm.trans (congrArg _ ?_)
  rw [← natOfBitsLsb_bitsLsb, ofBytesLE, natOfBitsLsb_bitsOfBytesLsb]
  congr 2; ext1; simp

/-- 2.3, every state. -/
theorem wordsToBytesLE : bytes (ChaCha.wordsToBytesLE s) = serialize (state s) := by
  ext i hi j hj
  simp [ChaCha.wordsToBytesLE, serialize, bytesLE, state, show 8 * (i % 4) % 32 = 8 * (i % 4) by omega]

/-- 2.3. -/
theorem constants : state ChaCha.constants = Standards.Rfc8439.constants := by decide +kernel

/-- 2.3, every key, counter and nonce, as in all that follows. -/
theorem initState : state (ChaCha.initState key counter nonce) = setup (bytes key) counter.toBitVec (bytes nonce) := by
  rw [setup_eq, ← constants, ← wordsOfBytesLE, ← wordsOfBytesLE]
  simp only [state, ← Vector.map_singleton (f := UInt32.toBitVec), ← Vector.map_append]; rfl

/-- 2.3, the block function. -/
theorem chacha20Block : bytes (ChaCha.chacha20Block key counter nonce) =
    blockFunction (bytes key) counter.toBitVec (bytes nonce) := by
  rw [ChaCha.chacha20Block, ChaCha.chachaBlock, wordsToBytesLE, block, initState, blockFunction_eq]
  exact congrArg serialize (Vector.ext fun i _ => by simp only [Vector.getElem_add]; exact BitVec.add_comm ..)

/-- 2.4, every number of blocks for which the block counter stays below `2^32`. -/
theorem keystream (m : Nat) (h) : bytes (ChaCha.keystream 20 key counter nonce m h) =
    keystream (bytes key) counter.toBitVec (bytes nonce) m h := by
  refine Vector.map_flatten.trans (congrArg Vector.flatten (Vector.ext fun j hj => ?_))
  simp only [Vector.getElem_map, Vector.getElem_ofFn]
  refine (chacha20Block ..).trans (congrArg (blockFunction _ · _) (BitVec.eq_of_toNat_eq ?_))
  simp; omega

/-- 2.4: both sides admit the same counters and lengths. -/
theorem fits : counter.toNat + ChaCha.numBlocks n ≤ 2 ^ 32 ↔ Fits counter.toBitVec n := by
  simp only [ChaCha.numBlocks, ChaCha.blockBytes, ChaCha.stateWords, Fits, UInt32.toNat_toBitVec]; omega

/-- 2.4, every message for which the block counter stays below `2^32`. -/
theorem chacha20 (X : Vector UInt8 n) (h h') : (bytes (ChaCha.chacha20 key counter nonce X h)).toList =
    (ChaCha20 (bytes key) counter.toBitVec (bytes nonce) (bytes X) h').toList := by
  refine List.ext_getElem (by simp) fun i _ _ => ?_
  simp only [ChaCha.chacha20, ChaCha.chachaEncrypt, ChaCha20, Vector.getElem_toList, getElem_bytes, Vector.getElem_ofFn,
    getElem_xor_bytes, getElem_first, UInt8.toBitVec_xor]
  rw [← getElem_bytes (ChaCha.keystream ..), keystream, BitVec.xor_comm]
  simp only [Standards.Rfc8439.keystream, Vector.getElem_flatten, Vector.getElem_ofFn]; rfl

/-- 2.3.1 and 2.4.1, the pseudocode, on the same inputs. -/
theorem pseudocode (X : Vector UInt8 n) :
    bytes (ChaCha.chacha20Block key counter nonce) = chacha20_block (bytes key) counter.toBitVec (bytes nonce) ∧
    ∀ h h', (bytes (ChaCha.chacha20 key counter nonce X h)).toList =
      (chacha20_encrypt (bytes key) counter.toBitVec (bytes nonce) (bytes X) h').toList :=
  ⟨chacha20_block_eq .. ▸ chacha20Block .., fun _ _ => chacha20_encrypt_eq .. ▸ chacha20 ..⟩

end Agree.Rfc8439
