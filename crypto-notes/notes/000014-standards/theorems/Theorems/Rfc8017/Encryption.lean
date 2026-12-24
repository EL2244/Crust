import Theorems.Rfc8017.Primitives

/-! B.2 and section 7. A ciphertext decrypts to `M` exactly if it is an encryption of `M`. -/
namespace Standards.Rfc8017
variable {Hash : Hash} {MGF : MGF} {P : PublicKey} {K : PrivateKey} {C M L : Bytes}

theorem xor_cancel {n : ℕ} (X Y : Vector Byte n) : X ^^^ Y ^^^ Y = X := by
  ext1; simp [getElem_xor_bytes, BitVec.xor_assoc]

theorem isSome_bind {α β} {x : Option α} {f : α → Option β} (h : x.isSome) (hf : ∀ a, (f a).isSome) :
    (x.bind f).isSome := by cases x <;> simp_all

/-! ## MGF1 -/

/-- Octet `i mod hLen` of `Hash(mgfSeed || C)`, where `C` is `⌊i / hLen⌋` in four octets. -/
def MGF1.octet (Hash : Standards.Hash) (mgfSeed : Bytes) (h : mgfSeed.length + 4 < Hash.max) (i : ℕ) : Byte :=
  (Hash (mgfSeed ++ (bytesBE (n := 4) (.ofNat _ (i / Hash.L))).toList) (by bound))[i % Hash.L]'(
    Nat.mod_lt _ Hash.sizes.1)

theorem MGF1.T_eq (Hash : Standards.Hash) (mgfSeed : Bytes) (h) {n : ℕ} (hn : n ≤ 2 ^ 32) :
    ∃ T, MGF1.T Hash mgfSeed h n = some T ∧ ∀ i (hi : i < Hash.L * n), T[i] = octet Hash mgfSeed h i := by
  induction n with
  | zero => exact ⟨_, rfl, by simp⟩
  | succ n ih =>
    obtain ⟨T, e, hT⟩ := ih (by omega)
    refine ⟨_, by simp [MGF1.T, e, I2OSP, show ¬4294967296 ≤ n by omega]; rfl, fun i hi => ?_⟩
    rw [Vector.getElem_append]; split
    · exact hT ..
    · have : i / Hash.L = n := Nat.div_eq_of_lt_le (by rw [mul_comm]; omega) (by rwa [mul_comm])
      have := Nat.div_add_mod i Hash.L
      simp only [*, octet, BitVec.ofNatLT_eq_ofNat]; congr 1; subst_vars; omega

/-- MGF1 refuses only the lengths beyond the two limits. -/
theorem MGF1_eq_some {mgfSeed : Bytes} {maskLen : ℕ} {mask} : MGF1 Hash mgfSeed maskLen = some mask ↔
    maskLen ≤ 2 ^ 32 * Hash.L ∧ ∃ h : mgfSeed.length + 4 < Hash.max,
      ∀ i (hi : i < maskLen), mask[i] = MGF1.octet Hash mgfSeed h i := by
  have : NeZero Hash.L := ⟨Hash.sizes.1.ne'⟩
  simp only [MGF1, Option.ite_none_left_eq_some, Option.dite_none_left_eq_some, not_lt, gt_iff_lt]
  refine and_congr_right fun hm => ⟨fun ⟨h, e⟩ => ⟨by omega, ?_⟩, fun ⟨h, e⟩ => ⟨by omega, ?_⟩⟩ <;>
    obtain ⟨T, eT, hT⟩ := MGF1.T_eq Hash mgfSeed (by omega) (ceilDiv_le hm) <;>
    simp only [eT, Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.some.injEq] at *
  · subst e; simp [hT]
  · ext1; simp [hT, e]

theorem MGF1_isSome {mgfSeed : Bytes} {maskLen : ℕ} : (MGF1 Hash mgfSeed maskLen).isSome ↔
    maskLen ≤ 2 ^ 32 * Hash.L ∧ mgfSeed.length + 4 < Hash.max := by
  simp only [Option.isSome_iff_exists, MGF1_eq_some]
  exact ⟨fun ⟨_, h, h', _⟩ => ⟨h, h'⟩, fun ⟨h, h'⟩ => ⟨.ofFn (MGF1.octet Hash mgfSeed h' ·), h, h', by simp⟩⟩

/-! ## RSAES-OAEP -/

theorem dropWhile_zero {X : Bytes} : X.dropWhile (· = 0x00) = 0x01 :: M ↔ ∃ j, X = .replicate j 0x00 ++ 0x01 :: M := by
  refine ⟨fun h => ⟨(X.takeWhile (· = 0x00)).length, ?_⟩, ?_⟩
  · rw [← h, ← List.eq_replicate_of_mem fun a ha => by simpa using List.all_eq_true.1 List.all_takeWhile a ha,
      List.takeWhile_append_dropWhile]
  · rintro ⟨j, rfl⟩
    induction j <;> simp_all [List.replicate_succ]

theorem RSAES_OAEP_DECRYPT_eq_some (h : KeyPair P K) : RSAES_OAEP_DECRYPT Hash MGF K C L = some M ↔
    ∃ seed, (RSAES_OAEP_ENCRYPT Hash MGF P M L seed).map (·.toList) = some C := by
  obtain ⟨⟨n, hn⟩, e⟩ := P
  obtain rfl : K.n = n := h.n_eq
  simp only [RSAES_OAEP_DECRYPT, RSAES_OAEP_ENCRYPT, Option.dite_none_left_eq_some, Option.ite_none_left_eq_some,
    Option.bind_eq_bind, Option.bind_eq_some_iff, Option.map_eq_some_iff, Option.pure_def,
    I2OSP_eq_some, toList_octets, RSADP_eq_some h]
  constructor
  · rintro ⟨hL, hC, hk, _, e, EM, rfl, seedMask, h1, dbMask, h2, hm⟩
    split at hm <;> simp only [Option.ite_none_left_eq_some, not_or, not_not, Option.some.injEq, reduceCtorEq] at hm
    obtain ⟨⟨hH, hY⟩, hM⟩ := hm
    obtain rfl := hM.symm
    obtain ⟨j, hj⟩ := dropWhile_zero.1 ‹_›
    generalize_proofs at *
    generalize hDB : octets _ (EM.toList.drop _) _ ^^^ dbMask = DB at *
    have hl : DB.toList = _ := (List.take_append_drop Hash.L _).symm
    rw [hj, ← toList_first _ _ ‹_›, ← hH] at hl
    have len := congrArg List.length hl
    simp at len
    have this (hL h) : octets _ ((Hash L hL).toList ++
        List.replicate (k K.n - M.length - 2 * Hash.L - 2) 0 ++ [1] ++ M) h = DB :=
      Vector.toList_inj.1 (by rw [hl, show j = k K.n - M.length - 2 * Hash.L - 2 by omega]; simp)
    refine ⟨_, octets _ C (not_not.1 hC), ⟨hL, by omega, _, rfl, dbMask, h2, seedMask, ?_, _, ?_, rfl⟩, rfl⟩ <;>
      rw [this, ← hDB, xor_cancel]
    · exact h1
    · rw [xor_cancel, toList_octets, toList_octets, toList_first, ← e, ← List.drop_drop, List.append_assoc,
        List.take_append_drop, ← hY]
      congr 2; exact List.cons_getElem_drop_succ
  · rintro ⟨_, C, ⟨hL, hM, seed, rfl, dbMask, h2, seedMask, h1, _, e, rfl⟩, rfl⟩
    generalize_proofs at *
    generalize hDB : octets _ _ _ = DB at *
    let EM := octets (k K.n) ([0] ++ (seed ^^^ seedMask).toList ++ (DB ^^^ dbMask).toList) (by simp; omega)
    have e1 (h) : first Hash.L (EM.toList.drop 1) h = seed ^^^ seedMask := Vector.toList_inj.1 (by simp [EM])
    have e2 : EM.toList.drop (1 + Hash.L) = (DB ^^^ dbMask).toList := List.drop_left' (by simp; omega)
    have e3 (h) : octets _ (EM.toList.drop (1 + Hash.L)) h = DB ^^^ dbMask := Vector.toList_inj.1 e2
    refine ⟨hL, by simp, by omega, _, e, EM, rfl, seedMask, e2 ▸ h1, dbMask, by rwa [e1, xor_cancel], ?_⟩
    simp only [e3, xor_cancel, ← hDB, toList_octets, List.append_assoc, List.drop_left' Vector.length_toList,
      List.singleton_append, dropWhile_zero.2 ⟨_, rfl⟩]
    exact if_no (by simp [← Vector.toList_inj, EM, octets]) ..

/-- Encryption refuses only what step 1 refuses, if the generator and `MGF` do not fail. -/
theorem RSAES_OAEP_ENCRYPT_isSome {seed} (h : ∀ X n, X.length ≤ k P.n → n ≤ k P.n → (MGF X n).isSome) :
    (RSAES_OAEP_ENCRYPT Hash MGF P M L (some seed)).isSome ↔
      L.length < Hash.max ∧ M.length + 2 * Hash.L + 2 ≤ k P.n := by
  simp only [RSAES_OAEP_ENCRYPT, Option.bind_eq_bind, Option.bind_some]
  split_ifs <;> try exact iff_of_false nofun (by omega)
  refine iff_of_true ?_ (by omega)
  iterate 2 refine isSome_bind (h _ _ (by bound) (by omega)) fun _ => ?_
  exact RSAEP_I2OSP P (OS2IP_zero_lt P.n.2 (by bound))

/-! ## RSAES-PKCS1-v1_5 -/

theorem span_nonzero {X PS : Bytes} {y} : X.span (· ≠ 0x00) = (PS, y :: M) ↔ X = PS ++ 0x00 :: M ∧ 0x00 ∉ PS ∧ y = 0x00 := by
  induction X generalizing PS with
  | nil => simp
  | cons a X ih => by_cases a = 0x00 <;> cases PS <;> simp_all [List.span_eq_takeWhile_dropWhile] <;> grind

theorem RSAES_PKCS1_V1_5_DECRYPT_eq_some (h : KeyPair P K) : RSAES_PKCS1_V1_5_DECRYPT K C = some M ↔
    ∃ PS hPS, (RSAES_PKCS1_V1_5_ENCRYPT P M PS hPS).map (·.toList) = some C := by
  obtain ⟨⟨n, hn⟩, e⟩ := P
  obtain rfl : K.n = n := h.n_eq
  simp only [RSAES_PKCS1_V1_5_DECRYPT, RSAES_PKCS1_V1_5_ENCRYPT, Option.dite_none_left_eq_some,
    Option.bind_eq_bind, Option.bind_eq_some_iff, Option.map_eq_some_iff, Option.pure_def,
    I2OSP_eq_some, toList_octets, RSADP_eq_some h]
  constructor
  · rintro ⟨hC, _, e, EM, rfl, hm⟩
    split at hm <;> simp only [Option.ite_none_left_eq_some, not_or, not_not, Option.some.injEq, reduceCtorEq] at hm
    obtain ⟨⟨h0, h1, hPS⟩, hM⟩ := hm
    obtain rfl := hM.symm
    obtain ⟨hEM, hz, -⟩ := span_nonzero.1 ‹_›
    have len := congrArg List.length hEM
    simp at len
    rename_i PS _ _
    refine ⟨some (octets _ PS (by omega)), fun _ h => by cases h; exact hz ∘ Vector.mem_toList_iff.2,
      octets _ C (by omega), ⟨by omega, _, rfl, _, ?_, rfl⟩, rfl⟩
    rw [toList_octets, toList_octets, ← e, List.append_assoc, List.append_assoc, List.singleton_append, ← hEM, ← h0, ← h1]
    congr 2
    exact (congrArg _ (List.cons_getElem_drop_succ (l := EM.toList) (n := 1))).trans List.cons_getElem_drop_succ
  · rintro ⟨_, hPS, C, ⟨hM, PS, rfl, _, e, rfl⟩, rfl⟩
    refine ⟨by simp; omega, _, e, octets _ _ (by simp; omega), rfl, ?_⟩
    rw [span_nonzero.2 ⟨by simp; rfl, hPS _ rfl ∘ Vector.mem_toList_iff.1, rfl⟩]
    exact if_no (by simp [octets]; omega) ..

theorem RSAES_PKCS1_V1_5_ENCRYPT_isSome {PS hPS} :
    (RSAES_PKCS1_V1_5_ENCRYPT P M (some PS) hPS).isSome ↔ M.length + 11 ≤ k P.n := by
  simp only [RSAES_PKCS1_V1_5_ENCRYPT, Option.bind_eq_bind, Option.bind_some]
  split_ifs <;> first | exact iff_of_false nofun (by omega) |
    exact iff_of_true (RSAEP_I2OSP P (OS2IP_zero_lt P.n.2 (by bound))) (by omega)

end Standards.Rfc8017
