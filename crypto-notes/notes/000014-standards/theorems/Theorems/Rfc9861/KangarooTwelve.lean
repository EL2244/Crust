import Theorems.Rfc9861.TurboSHAKE

/-! RFC 9861, sections 3, 4 and 7. -/
namespace Standards.Rfc9861

/-! ## 3.1 -/

private theorem KT_prefix (T : Instance)
    (hT : ∀ M D hD L₁ L₂ (h : L₁ ≤ L₂), T M D L₁ hD = first L₁ (T M D L₂ hD))
    (cv M C hM) {L₁ L₂ : ℕ} (h : L₁ ≤ L₂) : KT @T cv M C L₁ hM = first L₁ (KT @T cv M C L₂ hM) := by
  simp only [KT_eq]; split <;> exact hT _ _ _ _ _ h

theorem KT128_prefix (M C) (hM : M.length < 256 ^ 255 ∧ C.length < 256 ^ 255) {L₁ L₂ : ℕ} (h : L₁ ≤ L₂) :
    KT128 M C L₁ hM = first L₁ (KT128 M C L₂ hM) := by
  unfold KT128; exact KT_prefix @TurboSHAKE128 (fun _ _ _ _ _ => TurboSHAKE128_prefix _ _ _) 32 M C hM h

theorem KT256_prefix (M C) (hM : M.length < 256 ^ 255 ∧ C.length < 256 ^ 255) {L₁ L₂ : ℕ} (h : L₁ ≤ L₂) :
    KT256 M C L₁ hM = first L₁ (KT256 M C L₂ hM) := by
  unfold KT256; exact KT_prefix @TurboSHAKE256 (fun _ _ _ _ _ => TurboSHAKE256_prefix _ _ _) 64 M C hM h

/-! ## 3.3 -/

theorem smallest_isLeast (x : ℕ) : IsLeast {n | x < 256 ^ n} (smallest x 0) := by
  have (n : ℕ) : x < 256 ^ smallest x n := by fun_induction smallest x n <;> assumption
  exact ⟨this 0, fun m h => Nat.le_of_not_lt fun hm => smallest_least x 0 m (by omega) hm h⟩

/-- The output is `x_(n-1) || .. || x_0 || n`, where the `x_i` are the digits of `x` in base 256 and `n` is the least
number with `x < 256^n`. -/
theorem length_encode_spec (x : ℕ) (h : x < 256 ^ 255) : ∃ (X : Bytes) (n : Byte), length_encode x = X ++ [n] ∧
    X.length = n.toNat ∧ x = ∑ i : Fin X.reverse.length, X.reverse[i].toNat * 256 ^ i.val ∧
    IsLeast {n | x < 256 ^ n} n.toNat := by
  have ⟨h1, h2⟩ := smallest_bounds x 0 h (by omega)
  refine ⟨_, _, rfl, by simp, ?_, by simpa using smallest_isLeast x⟩
  rw [← natOfBytesLE_eq]; exact (natOfBytesBE_bytesBE (.ofNatLT x h1)).symm

theorem example_length_encode : length_encode 0 = [0x00] ∧ length_encode 12 = [0x0C, 0x01] ∧
    length_encode 65538 = [0x01, 0x00, 0x02, 0x03] := by decide +kernel

/-- What precedes an encoded number, and the number, can be read from the end. -/
theorem length_encode_parse {X X' : Bytes} {x x' : ℕ} {h h'}
    (e : X ++ length_encode x h = X' ++ length_encode x' h') : X = X' ∧ x = x' := by
  obtain ⟨Y, n, e₁, l, v, -⟩ := length_encode_spec x h
  obtain ⟨Y', n', e₂, l', v', -⟩ := length_encode_spec x' h'
  simp only [e₁, e₂, ← List.append_assoc] at e
  obtain ⟨e, hn⟩ := List.append_inj' e rfl
  obtain ⟨e', rfl⟩ := List.append_inj' e (by simp_all)
  exact ⟨e', v.trans v'.symm⟩

/-! ## 3.2 -/

/-- `M` and `C` are merged in a reversible way. -/
theorem merge_injective {M C M' C' : Bytes} (hC : C.length < 256 ^ 255) (hC' : C'.length < 256 ^ 255)
    (h : merge M C = merge M' C') : M = M' ∧ C = C' := by
  obtain ⟨e, l⟩ := length_encode_parse h
  exact List.append_inj' e l

/-- `S = S_0 || .. || S_(n-1)`. -/
theorem flatten_chunk (S : Bytes) : (List.finRange _).flatMap (chunk S) = S := by
  have : (List.finRange (ceilDiv S.length 8192)).map Fin.val = List.range (ceilDiv S.length 8192) :=
    List.ext_getElem (by simp) (by simp)
  rw [funext (chunk_eq S), ← List.flatMap_map Fin.val (fun i => (S.drop (8192 * i)).take 8192), this,
    flatten_take, List.take_of_length_le (by simp only [ceilDiv]; omega)]

/-- Each chunk but the last has 8192 bytes, and the last has from 1 to 8192. -/
theorem length_chunk (S : Bytes) (i) : (i.val + 1 < ceilDiv S.length 8192 → (chunk S i).length = 8192) ∧
    0 < (chunk S i).length ∧ (chunk S i).length ≤ 8192 := by
  have := i.isLt; simp only [chunk_eq, List.length_take, List.length_drop, ceilDiv] at *; omega

/-- 3.2 and 7: the final node determines `S_0` and the chaining values, so two strings with one final node are equal
or have different chunks with one chaining value. -/
theorem finalNode_injective (T : Instance) (cv) {S S' : Bytes} {h h'} (hS : 8192 < S.length ∧ 8192 < S'.length)
    (e : finalNode @T cv S h = finalNode @T cv S' h') :
    let part (S : Bytes) (i) := if i.val = 0 then chunk S i else T (chunk S i) 0x0B cv
    (List.finRange _).map (part S) = (List.finRange _).map (part S') := by
  obtain ⟨e, n⟩ := length_encode_parse (List.append_cancel_right e)
  rw [List.append_assoc, List.append_assoc] at e
  obtain ⟨e₀, e⟩ := List.append_inj e (by simp; omega)
  have links (n i) (X X' : Bytes) (hi : i < n) (e : chain @T cv n X = chain @T cv n X') :
      T ((X.drop (8192 * i)).take 8192) 0x0B cv = T ((X'.drop (8192 * i)).take 8192) 0x0B cv := by
    induction n generalizing i X X' with
    | zero => omega
    | succ n ih =>
      obtain ⟨e₁, e₂⟩ := List.append_inj e (by simp)
      cases i with
      | zero => exact Vector.toList_inj.1 e₁
      | succ i => simpa [Nat.mul_succ, Nat.add_comm] using ih i _ _ (by omega) e₂
  refine List.ext_getElem (by simp only [List.length_map, List.length_finRange, ceilDiv]; omega) fun i hi _ => ?_
  cases i with
  | zero => simpa [chunk_eq] using e₀
  | succ i =>
    have := links _ i _ _ (by simp [ceilDiv] at hi; omega) (n ▸ List.append_cancel_left e)
    rw [List.drop_drop, List.drop_drop] at this
    simpa [chunk_eq, Nat.mul_succ, Nat.add_comm, Vector.toList_inj] using this

/-- Table 2 and 7: the tree hash mode calls TurboSHAKE with three values of `D` only. -/
theorem KT_separators (T T' : Instance) (h : ∀ D ∈ [0x06, 0x07, 0x0B], ∀ M L hD, T M D L hD = T' M D L hD) :
    @KT @T = @KT @T' := by
  funext cv M C L hM
  simp only [KT_eq, finalNode, chain_eq, h 0x06 (by simp), h 0x07 (by simp), h 0x0B (by simp)]

/-! ## 4 -/

private theorem encode_cv : length_encode 32 = [32, 1] ∧ length_encode 64 = [64, 1] := by decide +kernel

private theorem single (r : ℕ) [NeZero r] (M D L hr) (hM : M.length < r) (hL : L ≤ r) :
    TurboSHAKE r M D L hr = first L (KP (extend (pad r M D))) (by simp; omega) := by
  have len : (pad r M D).length = r := by simp [length_pad, Nat.div_eq_of_lt hM]
  have zero (S : Vector Byte 200) : zeroBytes 200 ^^^ S = S := by ext1; simp
  ext1 i hi
  rw [getElem_TurboSHAKE, stream_lt (by omega) (by omega), len, Nat.div_self hr.1]
  simp [absorb, zero, List.take_of_length_le len.le]

/-- With a key of at most 133 bytes and a tag within the rate, the outer call is one permutation. -/
theorem HopMAC128_single (Key M C L h) (hK : Key.length ≤ 133) (hL : L ≤ 168) : HopMAC128 Key M C L h =
    first L (KP (extend (pad 168 (Key ++ (KT128 M C 32 h.2).toList ++ [32, 1]) 0x07))) (by simp; omega) := by
  have e : merge Key (KT128 M C 32 h.2) = Key ++ (KT128 M C 32 h.2).toList ++ [32, 1] := by
    simp only [merge, Vector.length_toList, encode_cv.1]
  rw [HopMAC128, KT128, KT_eq]
  simp only [e]
  rw [ite_eq_left (by simp; omega), TurboSHAKE128, single _ _ _ _ _ (by simp; omega) hL]

/-- With a key of at most 69 bytes and a tag within the rate, the outer call is one permutation. -/
theorem HopMAC256_single (Key M C L h) (hK : Key.length ≤ 69) (hL : L ≤ 136) : HopMAC256 Key M C L h =
    first L (KP (extend (pad 136 (Key ++ (KT256 M C 64 h.2).toList ++ [64, 1]) 0x07))) (by simp; omega) := by
  have e : merge Key (KT256 M C 64 h.2) = Key ++ (KT256 M C 64 h.2).toList ++ [64, 1] := by
    simp only [merge, Vector.length_toList, encode_cv.2]
  rw [HopMAC256, KT256, KT_eq]
  simp only [e]
  rw [ite_eq_left (by simp; omega), TurboSHAKE256, single _ _ _ _ _ (by simp; omega) hL]

/-- The padded input of the outer call is one block just for these keys. -/
theorem HopMAC128_block (Key M C : Bytes) (h) :
    (pad 168 (merge Key (KT128 M C 32 h)) 0x07).length = 168 ↔ Key.length ≤ 133 := by
  simp [length_pad, merge, encode_cv.1]; omega

theorem HopMAC256_block (Key M C : Bytes) (h) :
    (pad 136 (merge Key (KT256 M C 64 h)) 0x07).length = 136 ↔ Key.length ≤ 69 := by
  simp [length_pad, merge, encode_cv.2]; omega

end Standards.Rfc9861
