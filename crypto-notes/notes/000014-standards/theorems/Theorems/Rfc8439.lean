import Standards.Rfc8439.Kernel
import Theorems.Basic
import Theorems.Field

/-! What RFC 8439 asserts of words and bytes, of the prime `P` and of the accumulator. -/
namespace Standards.Rfc8439

theorem val_words {n : ℕ} (x : Vector Byte (4 * n)) (i : ℕ) (h : i < n) :
    (words x)[i].toNat = natOfBytesLE ((x.toList.drop (4 * i)).take 4) := by
  have := natOfBytesLE_lt ((x.toList.drop (4 * i)).take 4)
  rw [List.length_take, List.length_drop, Vector.length_toList, min_eq_left (by omega)] at this
  simp [words, Nat.mod_eq_of_lt this]

/-- Serializing and reading words are inverse to each other. -/
theorem words_serialize (state : State) : words (n := 16) (serialize state) = state := by
  ext1 i hi
  apply BitVec.eq_of_toNat_eq
  rw [val_words, ← natOfBytesLE_bytesLE (n := 4)]
  congr 1
  refine List.ext_getElem (by simp; omega) fun j _ hj => ?_
  simp at hj
  simp only [Vector.getElem_toList, List.getElem_take, List.getElem_drop]
  refine (Vector.getElem_flatten ..).trans ?_
  simp [show (4 * i + j) / 4 = i by omega, show (4 * i + j) % 4 = j by omega]

/-- In the original design, words 12 and 13 hold the block counter, and words 14 and 15 the nonce. -/
theorem setup_original (key : Vector Byte 32) (counter : BitVec 64) (nonce : Vector Byte 8) :
    let state := setup key (counter.extractLsb' 0 32) (bytesLE (n := 4) (counter.extractLsb' 32 32) ++ nonce)
    originalBlock key counter nonce = serialize (state + Nat.repeat (diagonalRound ∘ columnRound) 10 state) ∧
      state[12].toNat + 2 ^ 32 * state[13].toNat = counter.toNat ∧
      state[14] = (words (n := 2) nonce)[0] ∧ state[15] = (words (n := 2) nonce)[1] := by
  refine ⟨blockFunction_eq .., ?_⟩
  have := counter.isLt
  simp only [setup, Vector.getElem_mk, List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero, val_words,
    ← BitVec.toNat_inj, Vector.toList_append]
  rw [List.drop_zero, List.take_left' (by simp), natOfBytesLE_bytesLE]
  simp [Nat.shiftRight_eq_div_pow, List.drop_append, List.drop_eq_nil_of_le]; omega

theorem flatten_blocks (message : Bytes) : (blocks message).flatten = message := by
  have : blocks message = (List.range (ceilDiv message.length 16)).map fun i => (message.drop (16 * i)).take 16 :=
    List.ext_getElem (by simp [length_blocks]) fun i _ _ => by simp [getElem_blocks]
  rw [this, ← List.flatMap_def, flatten_take, List.take_of_length_le (Nat.mul_comm .. ▸ le_ceilDiv_mul ..)]

theorem P_prime : P = 0x3fffffffffffffffffffffffffffffffb ∧ P.Prime :=
  ⟨by decide, pratt_sound (l := [
    (1361129467683753853853498429727072845819, 2, [2, 23, 32985101, 897064739519922787230182993783]),
    (897064739519922787230182993783, 5, [2, 73, 487, 3134801, 4024685905107147541]),
    (4024685905107147541, 2, [2, 2, 3, 3, 5, 13, 43, 4889, 37003, 221101]), (32985101, 2, [2, 2, 5, 5, 17, 19403]),
    (3134801, 3, [2, 2, 2, 2, 5, 5, 17, 461]), (221101, 22, [2, 2, 3, 5, 5, 11, 67]), (37003, 2, [2, 3, 7, 881]),
    (19403, 2, [2, 89, 109]), (4889, 3, [2, 2, 2, 13, 47]), (881, 3, [2, 2, 2, 2, 5, 11]), (487, 3, [2, 3, 3, 3, 3, 3]),
    (461, 2, [2, 2, 5, 23]), (109, 6, [2, 2, 3, 3, 3]), (89, 3, [2, 2, 2, 11]), (73, 5, [2, 2, 2, 3, 3]),
    (67, 2, [2, 3, 11]), (47, 5, [2, 23]), (43, 3, [2, 3, 7]), (23, 5, [2, 11]), (17, 3, [2, 2, 2, 2]),
    (13, 2, [2, 2, 3]), (11, 2, [2, 5]), (7, 3, [2, 3]), (5, 2, [2, 2]), (3, 2, [2]), (2, 1, [])])
    (by decide +kernel) _ (by decide +kernel)⟩

/-- After `m` blocks `c₁, …, c_m`, the accumulator is `c₁ r^m + c₂ r^(m - 1) + … + c_m r` modulo `P`. -/
theorem accumulate_eq_sum (r : ℕ) (l : List Bytes) :
    accumulate r l = (∑ i : Fin l.length, value l[i] * r ^ (l.length - i)) % P := by
  induction l using List.reverseRecOn with
  | nil => rfl
  | append_singleton l c ih =>
    rw [accumulate, List.foldl_concat, ← accumulate, ih, ← Fin.sum_congr' _ (List.length_append ..).symm,
      Fin.sum_univ_add]
    simp only [Nat.mul_mod, Nat.add_mod, Nat.mod_mod]
    simp only [← Nat.mul_mod, ← Nat.add_mod, add_mul, Finset.sum_mul]
    congr 2
    · exact Finset.sum_congr rfl fun i _ => by simp [mul_assoc, ← pow_succ, Nat.sub_add_comm i.isLt.le]
    · simp

end Standards.Rfc8439
