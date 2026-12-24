import Standards.Sp800185.Requirements
import Theorems.Sp800185.Encodings

/-! SP 800-185, sections 3 to 8. What the text says of unrelated outputs rests on the sponge and on a fact that is
proved here: different inputs of these functions give different inputs of the sponge, unless two blocks of
ParallelHash have the same hash value. -/
namespace Standards.Sp800185
open Fips202
set_option exponentiation.threshold 2040

/-! ## 3 -/

/-- The input of the sponge, for a rate of `w` bytes. -/
def input (w : ℕ) [NeZero w] (X N S : Bits)
    (h : w < 2 ^ 2040 ∧ N.length < 2 ^ 2040 ∧ S.length < 2 ^ 2040 := by bound) : Bits :=
  if N = [] ∧ S = [] then X ++ [1, 1, 1, 1] else bytepad (encode_string N ++ encode_string S) w ++ X ++ [0, 0]

/-- 3.3: 168 and 136 bytes are the rates. -/
theorem cSHAKE_eq_SPONGE (X L N S) (h : N.length < 2 ^ 2040 ∧ S.length < 2 ^ 2040) :
    cSHAKE128 X L N S h = SPONGE (KECCAK_p 1600 24) pad10s1 (8 * 168) (input 168 X N S) L (by decide) ∧
    cSHAKE256 X L N S h = SPONGE (KECCAK_p 1600 24) pad10s1 (8 * 136) (input 136 X N S) L (by decide) := by
  unfold cSHAKE128 cSHAKE256 input; split <;> exact ⟨rfl, rfl⟩

/-- 3.2, 8.2.2: the input of the sponge determines `X`, `N` and `S`, also if they are those of SHAKE. -/
theorem input_injective {w : ℕ} [NeZero w] {X N S X' N' S' h h'} (e : input w X N S h = input w X' N' S' h') :
    X = X' ∧ N = N' ∧ S = S' := by
  unfold input at e
  split at e <;> split at e
  · simp_all
  · simpa using congrArg List.getLast? e
  · simpa using congrArg List.getLast? e
  · simp only [bytepad_eq, List.append_assoc] at e
    obtain ⟨rfl, e⟩ := encode_string_parse (List.append_cancel_left e)
    obtain ⟨rfl, e⟩ := encode_string_parse e
    exact ⟨List.append_cancel_right (List.append_cancel_left e), rfl, rfl⟩

/-- 1: it is not that of a SHA-3 hash function. -/
theorem input_ne_SHA3 (w : ℕ) [NeZero w] (X N S h) (M : Bits) : input w X N S h ≠ M ++ [0, 1] := fun e => by
  unfold input at e; split at e
  · exact domain_separation M (X ++ [1, 1]) (by simpa using e.symm)
  · simpa using congrArg List.getLast? e

/-- 8.2.2. -/
theorem cSHAKE_prefix (X q e N S h) :
    Trunc q (cSHAKE128 X (q + e) N S h) = cSHAKE128 X q N S h ∧
    Trunc q (cSHAKE256 X (q + e) N S h) = cSHAKE256 X q N S h := by
  simp only [cSHAKE_eq_SPONGE, SPONGE_prefix, and_self]

/-- 4.3, 5.3, 6.3: the names as printed. -/
theorem names_printed :
    ascii "KMAC" = [1, 1, 0, 1, 0, 0, 1, 0] ++ [1, 0, 1, 1, 0, 0, 1, 0] ++
      [1, 0, 0, 0, 0, 0, 1, 0] ++ [1, 1, 0, 0, 0, 0, 1, 0] ∧
    ascii "TupleHash" = [0, 0, 1, 0, 1, 0, 1, 0] ++ [1, 0, 1, 0, 1, 1, 1, 0] ++ [0, 0, 0, 0, 1, 1, 1, 0] ++
      [0, 0, 1, 1, 0, 1, 1, 0] ++ [1, 0, 1, 0, 0, 1, 1, 0] ++ [0, 0, 0, 1, 0, 0, 1, 0] ++ [1, 0, 0, 0, 0, 1, 1, 0] ++
      [1, 1, 0, 0, 1, 1, 1, 0] ++ [0, 0, 0, 1, 0, 1, 1, 0] ∧
    ascii "ParallelHash" = [0, 0, 0, 0, 1, 0, 1, 0] ++ [1, 0, 0, 0, 0, 1, 1, 0] ++ [0, 1, 0, 0, 1, 1, 1, 0] ++
      [1, 0, 0, 0, 0, 1, 1, 0] ++ [0, 0, 1, 1, 0, 1, 1, 0] ++ [0, 0, 1, 1, 0, 1, 1, 0] ++ [1, 0, 1, 0, 0, 1, 1, 0] ++
      [0, 0, 1, 1, 0, 1, 1, 0] ++ [0, 0, 0, 1, 0, 0, 1, 0] ++ [1, 0, 0, 0, 0, 1, 1, 0] ++ [1, 1, 0, 0, 1, 1, 1, 0] ++
      [0, 0, 0, 1, 0, 1, 1, 0] := by
  decide

/-- 3.4, footnote 6: the names are whole bytes. -/
theorem RecommendedName.bytes {N : Bits} (h : RecommendedName N) : 8 ∣ N.length := by
  simp only [RecommendedName, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> simp

/-- 8.2.2: the functions have different names. -/
theorem names_differ : [[], ascii "KMAC", ascii "TupleHash", ascii "ParallelHash"].Nodup := by decide

/-! ## 4 -/

/-- 4.1, 8.2.2: `newX` determines `K`, `X` and the encoded length. -/
theorem KMAC_newX_injective {w : ℕ} [NeZero w] {K X K' X' : Bits} {L L' h h'}
    (e : keyed w K X L h = keyed w K' X' L' h') : K = K' ∧ X = X' ∧ L = L' :=
  have ⟨e, l⟩ := right_encode_parse e
  ⟨(bytepad_parse e).2.1, (bytepad_parse e).2.2, l⟩

/-- 4.3.1: an output is the beginning of each longer one. -/
theorem KMACXOF_prefix (K X q e S) (h : K.length < 2 ^ 2040 ∧ S.length < 2 ^ 2040) :
    Trunc q (KMACXOF128 K X (q + e) S h) = KMACXOF128 K X q S h ∧
    Trunc q (KMACXOF256 K X (q + e) S h) = KMACXOF256 K X q S h := by
  simp only [KMACXOF128, KMACXOF256, cSHAKE_prefix, and_self]

/-! ## 5 -/

/-- 5.1: `newX` determines the tuple and the encoded length. -/
theorem TupleHash_newX_injective {X X' : List Bits} {L L' h h' hL hL'}
    (e : encodeAll X h ++ right_encode L hL = encodeAll X' h' ++ right_encode L' hL') : X = X' ∧ L = L' := by
  refine ⟨?_, (right_encode_parse e).2⟩
  replace e := (right_encode_parse e).1
  have cons (Y : Bits) (X h) : encodeAll (Y :: X) h =
      encode_string Y (h _ (by simp)) ++ encodeAll X fun Z hZ => h Z (by simp [hZ]) := by
    simp [encodeAll, List.flatMap_map]
  have nil (h) : encodeAll [] h = [] := rfl
  induction X generalizing X' with
  | nil => cases X' with
    | nil => rfl
    | cons => simpa [cons, nil, encode_string, length_encode] using (congrArg List.length e).symm
  | cons Y X ih => cases X' with
    | nil => simpa [cons, nil, encode_string, length_encode] using congrArg List.length e
    | cons Y' X' => rw [cons, cons] at e; obtain ⟨rfl, e⟩ := encode_string_parse e; rw [ih e]

/-- 5.3.1. -/
theorem TupleHashXOF_prefix (X q e S) (h : (∀ Y ∈ X, Y.length < 2 ^ 2040) ∧ S.length < 2 ^ 2040) :
    Trunc q (TupleHashXOF128 X (q + e) S h) = TupleHashXOF128 X q S h ∧
    Trunc q (TupleHashXOF256 X (q + e) S h) = TupleHashXOF256 X q S h := by
  simp only [TupleHashXOF128_eq, TupleHashXOF256_eq, cSHAKE_prefix, and_self]

/-! ## 6 -/

variable (X : Bits) (B : ℕ) [NeZero B]

/-- 6.3, step 1. -/
theorem blocks_eq : ceilDiv X.length (8 * B) = ⌈(X.length / 8 / B : ℚ)⌉₊ := by
  rw [ceilDiv_eq, div_div]; norm_cast

/-- 6.3, step 3: block `i`. -/
abbrev part (i : Fin (ceilDiv X.length (8 * B))) : Bits := substring X (i * B * 8) ((i + 1) * B * 8)

private theorem part_eq (i) : part X B i = (X.drop (8 * B * i)).take (8 * B) := by
  rw [part, substring_eq]; congr 1; · rw [add_mul, add_mul]; omega
  congr 1; ring

/-- 6.3: the blocks are contiguous, do not overlap and make up `X`. -/
theorem flatten_parts : (List.finRange _).flatMap (part X B) = X := by
  conv => rhs; rw [← List.take_of_length_le (le_ceilDiv_mul X.length (8 * B)), mul_comm, ← flatten_take,
    ← List.map_coe_finRange_eq_range, List.flatMap_map]
  exact List.flatMap_congr fun i _ => part_eq X B i

/-- 6.3: each block has `B` bytes, but for the last, which may be shorter and is not empty. -/
theorem length_part (i) : 0 < (part X B i).length ∧ (part X B i).length ≤ 8 * B ∧
    (i + 1 < ceilDiv X.length (8 * B) → (part X B i).length = 8 * B) := by
  have := NeZero.pos B
  have lt (j) (h : j < ceilDiv X.length (8 * B)) : 8 * B * j < X.length :=
    Nat.lt_of_not_le fun c => absurd (ceilDiv_le (c.trans_eq (mul_comm ..))) (by omega)
  have := lt i i.isLt
  simp only [part_eq, List.length_take, List.length_drop]
  exact ⟨by omega, by omega, fun h => by have := lt _ h; rw [mul_add] at this; omega⟩

variable {X B} in
/-- 6.1: `newX` determines `B`, the encoded length and the hash values of the blocks. -/
theorem ParallelHash_newX_injective {d : ℕ} (f : Bits → Vector Bool d) {X' : Bits} {B' : ℕ} [NeZero B'] {L L' h h'}
    (e : final f X B L h = final f X' B' L' h') : B = B' ∧ L = L' ∧
      (List.finRange _).map (fun i => f (part X B i)) = (List.finRange _).map fun i => f (part X' B' i) := by
  obtain ⟨e, rfl⟩ := right_encode_parse e
  obtain ⟨e, n⟩ := right_encode_parse e
  obtain ⟨rfl, e⟩ := left_encode_parse e
  refine ⟨rfl, rfl, ?_⟩
  have (X : Bits) (n : ℕ) := foldl_chain f X B n []
  simp only [List.foldl_append_eq_append, List.nil_append, ← List.flatMap_def] at this
  unfold part
  generalize ceilDiv X.length (8 * B) = m, ceilDiv X'.length (8 * B) = m' at n e ⊢
  subst n
  rw [← this, ← this] at e
  rw [blocks_unique _ _ e]

variable {X B} in
/-- 6.1: it also determines `X`, unless two different blocks at one position have the same hash value. -/
theorem ParallelHash_newX_collision {d : ℕ} (f : Bits → Vector Bool d) {X' : Bits} {B' : ℕ} [NeZero B'] {L L' h h'}
    (e : final f X B L h = final f X' B' L' h') : X = X' ∨
      ∃ i i', i.val = i'.val ∧ part X B i ≠ part X' B' i' ∧ f (part X B i) = f (part X' B' i') := by
  have e := (ParallelHash_newX_injective f e).2.2
  have n : ceilDiv X.length (8 * B) = ceilDiv X'.length (8 * B') := by simpa using congrArg List.length e
  refine or_iff_not_imp_right.2 fun c => ?_
  rw [← flatten_parts X B, ← flatten_parts X' B', List.flatMap_def, List.flatMap_def]
  refine congrArg _ (List.ext_getElem (by simpa using n) fun i hi hi' => ?_)
  simp only [List.length_map, List.length_finRange] at hi hi'
  have := List.getElem_of_eq e (i := i) (by simpa using hi)
  simp only [List.getElem_map, List.getElem_finRange] at this ⊢
  exact by_contra fun ne => c ⟨_, _, rfl, ne, this⟩

/-- 6.3.1. -/
theorem ParallelHashXOF_prefix (q e S)
    (h : B < 2 ^ 2040 ∧ ceilDiv X.length B < 2 ^ 2040 ∧ S.length < 2 ^ 2040) :
    Trunc q (ParallelHashXOF128 X B (q + e) S h) = ParallelHashXOF128 X B q S h ∧
    Trunc q (ParallelHashXOF256 X B (q + e) S h) = ParallelHashXOF256 X B q S h := by
  simp only [ParallelHashXOF128_eq, ParallelHashXOF256_eq, cSHAKE_prefix, and_self]

/-! ## 7.1 -/

section
variable {b : ℕ} (f : Vector Bool b → Vector Bool b) (r : ℕ) (hr : 0 < r ∧ r < b)

/-- Step 6 of Algorithm 8 of FIPS 202, started from the state `S`. -/
def absorbFrom (S : Vector Bool b) (P : Bits) : Vector Bool b :=
  (List.finRange (P.length / r)).foldl (fun S i => f (S ^^^ (block r P i ++ zeros (b - r)).cast (by omega))) S

/-- Algorithm 8 with `pad10*1`, started from the state `S`. -/
def resume (S : Vector Bool b) (M : Bits) (d : ℕ) : Vector Bool d :=
  have : NeZero r := ⟨by omega⟩
  squeeze f r d hr (absorbFrom f r hr S (M ++ pad10s1 r M.length)) []

private theorem absorbFrom_append (S) (T P : Bits) (k : ℕ) (hk : T.length = r * k) :
    absorbFrom f r hr S (T ++ P) = absorbFrom f r hr (absorbFrom f r hr S T) P := by
  have step (S) (X : Vector Bool r) (P : Bits) : absorbFrom f r hr S (X.toList ++ P) =
      absorbFrom f r hr (f (S ^^^ (X ++ zeros (b - r)).cast (by omega))) P := by
    have e : P.length / r + 1 = (X.toList ++ P).length / r := by simp [Nat.add_div_left _ hr.1]
    have : List.finRange _ = (List.finRange _).map (Fin.cast e) := List.ext_getElem (by simp [e]) (by simp)
    rw [absorbFrom, this, List.foldl_map, List.finRange_succ, List.foldl_cons, List.foldl_map, absorbFrom]
    congr
    · funext S i; congr 4
      simp [← Vector.toList_inj, mul_add, add_comm (r * i), ← List.drop_drop]
    · simp [← Vector.toList_inj]
  induction k generalizing T S with
  | zero => obtain rfl : T = [] := by simpa using hk
            have : absorbFrom f r hr S [] = S := by
              rw [absorbFrom, List.eq_nil_of_length_eq_zero (l := List.finRange _) (by simp)]; rfl
            rw [this, List.nil_append]
  | succ k ih =>
    obtain ⟨X, T, rfl⟩ : ∃ (X : Vector Bool r) (T' : Bits), T = X.toList ++ T' :=
      ⟨first r T (by rw [hk]; nlinarith), T.drop r, by simp⟩
    rw [List.append_assoc, step, step, ih _ T (by simp [mul_add] at hk; omega) step]

/-- The state after whole blocks can be computed beforehand. -/
theorem SPONGE_append (T M : Bits) (d : ℕ) (h : r ∣ T.length) :
    SPONGE f pad10s1 r (T ++ M) d hr = resume f r hr (absorbFrom f r hr (zeros b) T) M d := by
  have : NeZero r := ⟨by omega⟩
  obtain ⟨k, hk⟩ := h
  have : (-((T ++ M).length : ℤ) - 2) mod r = (-(M.length : ℤ) - 2) mod r := Fin.ext (by
    rw [val_mod, val_mod, ← Int.add_mul_emod_self_left _ r k]; congr 2; simp [hk]; ring)
  have pad : pad10s1 r (T ++ M).length = pad10s1 r M.length := by unfold pad10s1; rw [this]
  rw [resume, ← absorbFrom_append _ _ _ _ _ _ k hk, ← pad, ← List.append_assoc]
  simp only [SPONGE, absorbFrom, List.forIn_pure_yield_eq_foldl, pure_bind, Id.run_pure]
end

/-- 7.1: the state after `N` and `S` serves for every `X` and `L`. -/
theorem cSHAKE_precompute (N S) (h : N.length < 2 ^ 2040 ∧ S.length < 2 ^ 2040) (ne : ¬(N = [] ∧ S = [])) (X L) :
    cSHAKE128 X L N S h = resume (KECCAK_p 1600 24) (8 * 168) (by decide)
      (absorbFrom (KECCAK_p 1600 24) (8 * 168) (by decide) (zeros 1600)
        (bytepad (encode_string N ++ encode_string S) 168)) (X ++ [0, 0]) L ∧
    cSHAKE256 X L N S h = resume (KECCAK_p 1600 24) (8 * 136) (by decide)
      (absorbFrom (KECCAK_p 1600 24) (8 * 136) (by decide) (zeros 1600)
        (bytepad (encode_string N ++ encode_string S) 136)) (X ++ [0, 0]) L := by
  simp only [cSHAKE_eq_SPONGE, input, ne, ↓reduceIte, List.append_assoc]
  exact ⟨SPONGE_append _ _ _ _ _ _ (bytepad_spec ..).choose_spec.2.2,
    SPONGE_append _ _ _ _ _ _ (bytepad_spec ..).choose_spec.2.2⟩

/-- 7.1: so does the state after `N`, `S` and `K`. -/
theorem KMAC_precompute (K S L) (h : K.length < 2 ^ 2040 ∧ L < 2 ^ 2040 ∧ S.length < 2 ^ 2040) (X) :
    KMAC128 K X L S h = resume (KECCAK_p 1600 24) (8 * 168) (by decide)
      (absorbFrom (KECCAK_p 1600 24) (8 * 168) (by decide) (zeros 1600)
        (bytepad (encode_string (ascii "KMAC") ++ encode_string S) 168 ++ bytepad (encode_string K) 168))
      (X ++ right_encode L ++ [0, 0]) L ∧
    KMAC256 K X L S h = resume (KECCAK_p 1600 24) (8 * 136) (by decide)
      (absorbFrom (KECCAK_p 1600 24) (8 * 136) (by decide) (zeros 1600)
        (bytepad (encode_string (ascii "KMAC") ++ encode_string S) 136 ++ bytepad (encode_string K) 136))
      (X ++ right_encode L ++ [0, 0]) L := by
  have (w) [NeZero w] (h) (X Y : Bits) : 8 * w ∣ (bytepad X w h ++ bytepad Y w h).length :=
    List.length_append ▸ Nat.dvd_add (bytepad_spec ..).choose_spec.2.2 (bytepad_spec ..).choose_spec.2.2
  simp only [KMAC128, KMAC256, cSHAKE_eq_SPONGE, input, names, false_and, ↓reduceIte,
    ← SPONGE_append _ _ _ _ _ _ (this ..), List.append_assoc, and_self]

theorem KMACXOF_precompute (K S L) (h : K.length < 2 ^ 2040 ∧ S.length < 2 ^ 2040) (X) :
    KMACXOF128 K X L S h = resume (KECCAK_p 1600 24) (8 * 168) (by decide)
      (absorbFrom (KECCAK_p 1600 24) (8 * 168) (by decide) (zeros 1600)
        (bytepad (encode_string (ascii "KMAC") ++ encode_string S) 168 ++ bytepad (encode_string K) 168))
      (X ++ right_encode 0 ++ [0, 0]) L ∧
    KMACXOF256 K X L S h = resume (KECCAK_p 1600 24) (8 * 136) (by decide)
      (absorbFrom (KECCAK_p 1600 24) (8 * 136) (by decide) (zeros 1600)
        (bytepad (encode_string (ascii "KMAC") ++ encode_string S) 136 ++ bytepad (encode_string K) 136))
      (X ++ right_encode 0 ++ [0, 0]) L := by
  have (w) [NeZero w] (h) (X Y : Bits) : 8 * w ∣ (bytepad X w h ++ bytepad Y w h).length :=
    List.length_append ▸ Nat.dvd_add (bytepad_spec ..).choose_spec.2.2 (bytepad_spec ..).choose_spec.2.2
  simp only [KMACXOF128, KMACXOF256, cSHAKE_eq_SPONGE, input, names, false_and, ↓reduceIte,
    ← SPONGE_append _ _ _ _ _ _ (this ..), List.append_assoc, and_self]

end Standards.Sp800185
