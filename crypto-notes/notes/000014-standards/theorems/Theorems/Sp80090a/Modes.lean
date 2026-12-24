import Standards.Sp80038a
import Standards.Sp80090a.Lemmas
import Theorems.Basic

/-! The relation to the modes of SP 800-38A. -/
namespace Standards.Sp80090a
open Sp80038a
variable (E : BlockCipher) (K : Vector Bool E.keylen)

/-- `Block_Encrypt` is the ECB mode on one block. -/
theorem Block_Encrypt_eq_ECB (X : Vector Bool E.blocklen) :
    #v[E.Block_Encrypt K X] = ECB_Encryption (E.Block_Encrypt K) #v[X] := rfl

/-- BCC is the last block of the CBC mode from a block of zeros. -/
theorem BCC_eq_CBC (n : ℕ) (hn : 1 ≤ n) (X : Bits) (h : len(X) = n * E.blocklen) : BCC E K X (by simp [h]) =
    (CBC_Encryption (E.Block_Encrypt K) (zeros _) (segments n E.blocklen X))⟦n⟧ := by
  set P := segments n E.blocklen X
  let chain (j : ℕ) := (P.toList.take j).foldl (fun Y B => E.Block_Encrypt K (B ^^^ Y)) (zeros _)
  have step (j) (hj : 1 ≤ j ∧ j ≤ n) : chain j = E.Block_Encrypt K (P⟦j⟧ ^^^ chain (j - 1)) := by
    obtain ⟨j, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    simp [chain, term, List.take_succ_eq_append_getElem (show j < P.toList.length by simp; omega)]
  have : BCC E K X (by simp [h]) = chain n := by
    have : P.toList = (List.finRange _).map (block E.blocklen X) :=
      List.ext_getElem (by simp [h, Nat.pos_of_neZero]) fun i _ _ => by simp [P, segments]
    simp only [BCC_eq, chain, List.take_of_length_le P.length_toList.le]
    rw [this, List.foldl_map]
    congr; funext Y i; congr 1; ext; simp [Bool.xor_comm]
  rw [this]
  simp only [CBC_Encryption, List.forIn_pure_yield_eq_foldl]
  refine (foldl_between (fun i C => ∀ j (h : 1 ≤ j ∧ j ≤ n), j < i → C⟦j⟧ = chain j) _ (by omega) ?_ ?_ n _
    (by omega)).symm
  · intro j hj _
    obtain rfl : j = 1 := by omega
    rw [step 1 hj]; simp [term, assign, chain]
  · intro i hi C ih j hj _
    by_cases e : j = i
    · subst e; rw [step j hj, ← ih (j - 1) (by omega) (by omega)]; simp [term, assign]
    · rw [← ih j hj (by omega)]; simp [term, assign, show ¬i - 1 = j - 1 by omega]

/-- The bits that a request returns (`CTR_DRBG_Generate_eq`) are the key stream of the CTR mode. -/
theorem stream_eq_CTR (T : ℕ → Vector Bool E.blocklen) (X : Bits) (h : 1 ≤ len(X)) :
    (CTR_Encryption (E.Block_Encrypt K) (.ofFn fun j => T j) (.ofBits E.blocklen X)).toBits.toList =
      List.zipWith (· ^^ ·) X (stream len(X) fun j => E.Block_Encrypt K (T j)) := by
  obtain ⟨h1, h2, h3, h4⟩ := count_rest E.blocklen h
  have hb := Nat.pos_of_neZero E.blocklen
  have flat (m : ℕ) (f : ℕ → Vector Bool E.blocklen) :
      (List.range m).flatMap (fun j => (f j).toList) = (Vector.ofFn fun j : Fin m => f j).flatten.toList := by
    simp [Vector.flatten, List.flatMap, Function.comp_def, List.ofFn_eq_map, ← List.map_coe_finRange_eq_range]
    rfl
  have := le_ceilDiv_mul len(X) E.blocklen
  refine List.ext_getElem (by simp [stream, flat]; omega) fun i hi _ => ?_
  simp only [Vector.length_toList] at hi
  simp only [Blocks.toBits, CTR_Encryption, Blocks.ofBits, stream, flat, Vector.getElem_toList, Vector.getElem_append,
    List.getElem_zipWith, List.getElem_take, Vector.getElem_flatten, Vector.getElem_ofFn, Sp80038a.sequence, term,
    segments, getElem_xor, getElem_block, getElem_LSB, MSB, toList_first, Nat.add_sub_cancel,
    getElem_first]
  split
  · congr 2; exact Nat.div_add_mod ..
  · have e : i / E.blocklen = count len(X) E.blocklen - 1 :=
      Nat.div_eq_of_lt_le (by omega) (by rw [Nat.succ_mul]; omega)
    have := Nat.div_add_mod' i E.blocklen
    simp only [e] at *
    congr 2 <;> omega

end Standards.Sp80090a
