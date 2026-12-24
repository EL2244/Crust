import Theorems.Rfc8017.Encryption

/-! Sections 8 and 9. A signature is valid exactly if the signature operation can give it. -/
namespace Standards.Rfc8017
variable {Hash : Hash} {MGF : MGF} {P : PublicKey} {K : PrivateKey} {M S : Bytes} {sLen emBits : ℕ} {id : X690.OID}

/-! ## EMSA-PSS -/

/-- The check in step 3 is the bound on the input `emBits`. -/
theorem emLen_lt_iff {hLen : ℕ} : ceilDiv emBits 8 < hLen + sLen + 2 ↔ emBits < 8 * hLen + 8 * sLen + 9 := by
  unfold ceilDiv; omega

theorem getMsbD_clearLeft {n b : ℕ} (X : Vector Byte n) (h) (i j : ℕ) (hi : i < n) :
    (clearLeft b X h)[i].getMsbD j = if i = 0 ∧ j < b then false else X[i].getMsbD j := by
  simp only [clearLeft, Vector.getElem_set]; split
  · subst_vars
    rw [BitVec.getMsbD_and, BitVec.getMsbD_ushiftRight, show (0xff : Byte) = .allOnes 8 from rfl, BitVec.getMsbD_allOnes]
    by_cases hj : j < 8
    · by_cases j < b <;> simp [*, show j - b < 8 by omega]
    · simp [BitVec.getMsbD_of_ge _ _ (Nat.not_lt.1 hj)]
  · simp [show i ≠ 0 by omega]

theorem byte_ext {x y : Byte} (h : ∀ j, x.getMsbD j = y.getMsbD j) : x = y := BitVec.eq_of_getMsbD_eq fun j _ => h j

theorem clearLeft_eq_iff {n b : ℕ} {X : Vector Byte n} {h : 0 < n} {hb : b ≤ (bitsMsb X[0]).toList.length} :
    first b (bitsMsb X[0]).toList hb = zeros b ↔ clearLeft b X h = X := by
  simp at hb
  simp only [Vector.ext_iff, getElem_first, Vector.getElem_toList, getElem_bitsMsb, Vector.getElem_replicate, bit_zero]
  refine ⟨fun H i hi => byte_ext fun j => ?_, fun H j hj => ?_⟩
  · rw [getMsbD_clearLeft]; split
    · next h => obtain ⟨rfl, hj⟩ := h; simp [BitVec.getMsbD, ← H j hj, show j < 8 by omega, BitVec.getLsbD_eq_getElem, show 7 - j < 8 by omega]
    · rfl
  · have := getMsbD_clearLeft (b := b) X h 0 j h
    simpa [H, hj, BitVec.getMsbD, show j < 8 by omega, BitVec.getLsbD_eq_getElem, show 7 - j < 8 by omega] using this

theorem clearLeft_xor {n b : ℕ} (X Y : Vector Byte n) (h) :
    clearLeft b (clearLeft b (X ^^^ Y) h ^^^ Y) h = clearLeft b X h := by
  ext1; refine byte_ext fun j => ?_
  simp only [getMsbD_clearLeft, getElem_xor_bytes, BitVec.getMsbD_xor]; split <;> simp

theorem clearLeft_small {n b : ℕ} {X : Vector Byte n} {h : 0 < n} (hb : b ≤ 7) (hX : X[0] = 0 ∨ X[0] = 1) :
    clearLeft b X h = X := by
  have : ∀ b : Fin 8, ∀ x : Byte, x = 0 ∨ x = 1 → x &&& (0xff : Byte) >>> b.val = x := by decide +kernel
  rw [clearLeft, this ⟨b, by omega⟩ _ hX, Vector.set_getElem_self]

theorem split_at {n j a} {X : Vector Byte n} {h : j < n} (e : X[j] = a) :
    X.toList.take j ++ [a] ++ X.toList.drop (j + 1) = X.toList := by simp [← e, ← Vector.getElem_toList, h]

theorem getElem_of_split {n j a} {X : Vector Byte n} {A B : Bytes} (e : X.toList = A ++ [a] ++ B) (hj : A.length = j)
    {h : j < n} : X[j] = a := by
  rw [← Vector.getElem_toList (by simpa)]; simp [e, ← hj]

theorem ite_false {c : Prop} [Decidable c] {b : Bool} : (if c then false else b) = true ↔ ¬c ∧ b := by
  split <;> simp [*]
theorem dite_false {c : Prop} [Decidable c] {b : ¬c → Bool} : (if h : c then false else b h) = true ↔ ∃ h, b h := by
  split <;> simp [*]

theorem EMSA_PSS_VERIFY_iff {EM h} : EMSA_PSS_VERIFY Hash MGF sLen M emBits EM h ↔
    ∃ salt, EMSA_PSS_ENCODE Hash MGF sLen M emBits salt h = some EM := by
  simp only [EMSA_PSS_VERIFY, EMSA_PSS_ENCODE, Id.run, Id, Option.dite_none_left_eq_some, ite_false, dite_false,
    Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq, pure, not_not, ne_eq, clearLeft_eq_iff]
  constructor
  · rintro ⟨hM, hem, hbc, htop, hm⟩
    split at hm <;> simp only [ite_false, not_or, not_not, decide_eq_true_eq, reduceCtorEq] at hm
    rename_i dbMask hmask
    obtain ⟨⟨hPS, h01⟩, hH⟩ := hm
    generalize_proofs at *
    generalize hmDB : first (ceilDiv emBits 8 - Hash.L - 1) EM.toList _ = maskedDB at *
    generalize hDB : clearLeft _ (maskedDB ^^^ dbMask) _ = DB at *
    refine ⟨_, hM, hem, _, rfl, dbMask, by rwa [← hH], Vector.toList_inj.1 ?_⟩
    have eDB := split_at (j := ceilDiv emBits 8 - Hash.L - sLen - 2) h01
    rw [← toList_first _ _ (by bound), hPS, Vector.toList_replicate] at eDB
    have eEM := split_at hbc
    rw [List.drop_of_length_le (by bound), List.append_nil] at eEM
    rw [toList_octets, ← hH, show octets (ceilDiv emBits 8 - Hash.L - 1) _ _ = DB from Vector.toList_inj.1 (by
      rw [toList_octets, toList_octets]; refine .trans ?_ eDB; congr 3 <;> omega), ← hDB, clearLeft_xor, htop, ← hmDB,
      toList_first, toList_first, ← List.take_add, ← eEM]
    congr 2; omega
  · rintro ⟨_, hM, hem, salt, rfl, dbMask, hmask, e⟩
    replace e := (congrArg Vector.toList e).symm
    rw [toList_octets] at e
    generalize hH : Hash.hash (octets (8 + Hash.L + sLen) (_ ++ salt.toList) _).toList _ = H at e hmask
    generalize hDB : octets (ceilDiv emBits 8 - Hash.L - 1) _ _ = DB at e
    generalize hmDB : clearLeft _ (DB ^^^ dbMask) _ = maskedDB at e
    have eDB := (congrArg Vector.toList hDB).symm
    rw [toList_octets] at eDB
    have top (h) : clearLeft (8 * ceilDiv emBits 8 - emBits) DB h = DB := clearLeft_small (by simp [ceilDiv]; omega) <| by
      generalize ceilDiv emBits 8 - sLen - Hash.L - 2 = j at eDB
      cases j
      · exact .inr (getElem_of_split eDB rfl)
      · exact .inl (getElem_of_split (A := []) eDB rfl)
    have e1 (hl) : first _ EM.toList hl = maskedDB := Vector.toList_inj.1 (by simp [e])
    have e2 (hl) : first Hash.L (EM.toList.drop (ceilDiv emBits 8 - Hash.L - 1)) hl = H :=
      Vector.toList_inj.1 (by simp [e])
    simp only [e1, e2, hmask]
    refine ⟨hM, hem, getElem_of_split (B := []) (e.trans (List.append_nil _).symm) (by bound), ?_, ?_⟩
    · ext1; refine byte_ext fun j => ?_
      simp only [← hmDB, getMsbD_clearLeft]; split <;> rfl
    · simp only [← hmDB, clearLeft_xor, top, ite_false, not_or, not_not, decide_eq_true_eq]
      refine ⟨⟨Vector.toList_inj.1 ?_, getElem_of_split eDB (by bound)⟩, ?_⟩
      · simp [eDB, Nat.sub_right_comm _ sLen]
      · rw [← hH]; congr 3; rw [toList_octets, eDB, List.drop_left' (by bound)]

/-- The bit length of `OS2IP (EM)` is at most `emBits`. -/
theorem EMSA_PSS_ENCODE_lt {salt h EM} (e : EMSA_PSS_ENCODE Hash MGF sLen M emBits salt h = some EM) :
    OS2IP EM.toList < 2 ^ emBits := by
  simp only [EMSA_PSS_ENCODE, Option.dite_none_left_eq_some, Option.bind_eq_bind, Option.bind_eq_some_iff,
    Option.pure_def, Option.some.injEq] at e
  obtain ⟨-, hem, salt, -, dbMask, -, rfl⟩ := e
  rw [toList_octets]
  generalize _ ^^^ dbMask = X
  generalize Hash.hash (octets _ _ _).toList _ = H
  have hb : 8 * ceilDiv emBits 8 - emBits ≤ 7 ∧ emBits ≤ 8 * ceilDiv emBits 8 := by unfold ceilDiv; omega
  have byte : ∀ b : Fin 8, ∀ x : Byte, (x &&& (0xff : Byte) >>> b.val).toNat < 2 ^ (8 - b.val) := by decide +kernel
  have h0 := byte ⟨_, Nat.lt_succ_of_le hb.1⟩ (X[0]'(by omega))
  rw [← List.cons_getElem_drop_succ (l := _ ++ _) (n := 0) |>.trans List.drop_zero, OS2IP_cons]
  · refine (Nat.add_lt_add_left (OS2IP_lt _) _).trans_le ?_
    rw [← Nat.succ_mul, show 256 = 2 ^ 8 from rfl, ← pow_mul]
    refine (Nat.mul_le_mul_right _ (show _ ≤ 2 ^ (8 - (8 * ceilDiv emBits 8 - emBits)) from ?_)).trans ?_
    · simpa [clearLeft, List.getElem_append, show 0 < ceilDiv emBits 8 - Hash.L - 1 by omega] using h0
    · rw [← pow_add]; exact Nat.pow_le_pow_right two_pos (by simp; omega)
  · simp

/-- 9.1, note 1: the trailer field. -/
theorem EMSA_PSS_ENCODE_trailer {salt h EM} (e : EMSA_PSS_ENCODE Hash MGF sLen M emBits salt h = some EM) :
    EM.toList.getLast? = some 0xbc := by
  simp only [EMSA_PSS_ENCODE, Option.dite_none_left_eq_some, Option.bind_eq_bind, Option.bind_eq_some_iff,
    Option.pure_def, Option.some.injEq] at e
  obtain ⟨-, -, -, -, -, -, rfl⟩ := e
  simp

/-- 9.1, note 3: after steps 1 and 2, both operations need only `mHash`. -/
theorem EMSA_PSS_congr {M' hM hM' h} (e : Hash M hM = Hash M' hM') :
    (∀ salt, EMSA_PSS_ENCODE Hash MGF sLen M emBits salt h = EMSA_PSS_ENCODE Hash MGF sLen M' emBits salt h) ∧
    ∀ EM, EMSA_PSS_VERIFY Hash MGF sLen M emBits EM h = EMSA_PSS_VERIFY Hash MGF sLen M' emBits EM h := by
  simp only [EMSA_PSS_ENCODE, EMSA_PSS_VERIFY, hM, hM', not_true, ↓reduceDIte, e, implies_true, and_self]

theorem EMSA_PSS_ENCODE_isSome {salt h} (hMGF : ∀ X, X.length = Hash.L → (MGF X (ceilDiv emBits 8 - Hash.L - 1)).isSome) :
    (EMSA_PSS_ENCODE Hash MGF sLen M emBits (some salt) h).isSome ↔
      M.length < Hash.max ∧ 8 * Hash.L + 8 * sLen + 9 ≤ emBits := by
  have := emLen_lt_iff (emBits := emBits) (sLen := sLen) (hLen := Hash.L)
  simp only [EMSA_PSS_ENCODE, Option.bind_eq_bind, Option.bind_some]
  split_ifs <;> first | exact iff_of_false nofun (by omega) |
    exact iff_of_true (isSome_bind (hMGF _ (by simp)) fun _ => rfl) (by omega)

/-! ## RSASSA-PSS -/

theorem RSASSA_PSS_VERIFY_iff (hK : KeyPair P K) {h} : RSASSA_PSS_VERIFY Hash MGF sLen P M S h ↔
    ∃ salt, (RSASSA_PSS_SIGN Hash MGF sLen K M salt h).map (·.toList) = some S := by
  obtain ⟨⟨n, hn⟩, e⟩ := P
  obtain rfl : K.n = n := hK.n_eq
  simp only [RSASSA_PSS_VERIFY, RSASSA_PSS_SIGN, Id.run, Id, ite_false, Option.bind_eq_bind, Option.bind_eq_some_iff,
    Option.map_eq_some_iff, pure, I2OSP_eq_some, RSASP1_eq, RSAVP1_eq, RSADP_eq_some hK, ne_eq, not_not]
  constructor
  · rintro ⟨hS, hv⟩
    split at hv <;> try contradiction
    split at hv <;> try contradiction
    obtain ⟨salt, e⟩ := EMSA_PSS_VERIFY_iff.1 hv
    exact ⟨salt, octets _ S hS, ⟨_, e, OS2IP S, (I2OSP_eq_some.1 ‹_›).symm ▸ ‹RSAEP _ _ = _›, rfl⟩, rfl⟩
  · rintro ⟨salt, S, ⟨EM, e, _, es, rfl⟩, rfl⟩
    simp only [es, I2OSP_eq_some.2 rfl, Vector.length_toList, true_and]
    exact EMSA_PSS_VERIFY_iff.2 ⟨salt, e⟩

/-- With any key, signing fails only if encoding does. -/
theorem RSASSA_PSS_SIGN_isSome (hn : 0 < K.n) {salt h} : (RSASSA_PSS_SIGN Hash MGF sLen K M salt h).isSome ↔
    (EMSA_PSS_ENCODE Hash MGF sLen M (modBits K.n - 1) salt h).isSome := by
  unfold RSASSA_PSS_SIGN
  cases e : EMSA_PSS_ENCODE Hash MGF sLen M (modBits K.n - 1) salt h
  · rfl
  · exact iff_of_true (RSADP_I2OSP K ((EMSA_PSS_ENCODE_lt e).trans_le (modBits_spec hn).1)) rfl

/-! ## EMSA-PKCS1-v1_5 and RSASSA-PKCS1-v1_5 -/

theorem EMSA_PKCS1_v1_5_ENCODE_eq_some {emLen EM} : EMSA_PKCS1_v1_5_ENCODE Hash id M emLen = some EM ↔
    ∃ h T j, X690.encode (DigestInfo.mk ⟨id, some .null⟩ (Hash M h)) = some T ∧ 8 ≤ j ∧
      EM.toList = [0x00, 0x01] ++ .replicate j 0xff ++ [0x00] ++ T := by
  simp only [EMSA_PKCS1_v1_5_ENCODE, Option.dite_none_left_eq_some, Option.bind_eq_bind, Option.bind_eq_some_iff,
    Option.pure_def, Option.some.injEq, not_not, ← Vector.toList_inj, toList_octets]
  refine exists_congr fun h => exists_congr fun T => ⟨fun ⟨e, _, e'⟩ => ⟨_, e, by omega, e'.symm⟩, ?_⟩
  rintro ⟨j, e, hj, e'⟩
  have := congrArg List.length e'
  simp at this
  exact ⟨e, by omega, by rw [e', show emLen - T.length - 3 = j by omega]⟩

theorem RSASSA_PKCS1_V1_5_VERIFY_iff (hK : KeyPair P K) : RSASSA_PKCS1_V1_5_VERIFY Hash id P M S = some true ↔
    (RSASSA_PKCS1_V1_5_SIGN Hash id K M).map (·.toList) = some S := by
  obtain ⟨⟨n, hn⟩, e⟩ := P
  obtain rfl : K.n = n := hK.n_eq
  simp only [RSASSA_PKCS1_V1_5_VERIFY, RSASSA_PKCS1_V1_5_SIGN, Option.bind_eq_bind, Option.bind_eq_some_iff,
    Option.map_eq_some_iff, pure, I2OSP_eq_some, RSASP1_eq, RSAVP1_eq, RSADP_eq_some hK, ne_eq, ite_not]
  constructor
  · intro hv
    split at hv <;> try contradiction
    split at hv <;> try contradiction
    split at hv <;> try contradiction
    simp only [Option.bind_eq_some_iff, Option.some.injEq, decide_eq_true_eq, exists_eq_right'] at hv
    exact ⟨octets _ S ‹_›, ⟨_, hv, OS2IP S, (I2OSP_eq_some.1 ‹_›).symm ▸ ‹RSAEP _ _ = _›, rfl⟩, rfl⟩
  · rintro ⟨S, ⟨EM, e, _, es, rfl⟩, rfl⟩
    simp [es, I2OSP_eq_some.2 rfl, e]

/-- Verification gives an error only where encoding does, and step 2.c never refuses. -/
theorem RSASSA_PKCS1_V1_5_VERIFY_eq_none : RSASSA_PKCS1_V1_5_VERIFY Hash id P M S = none ↔
    S.length = k P.n ∧ OS2IP S < P.n ∧ EMSA_PKCS1_v1_5_ENCODE Hash id M (k P.n) = none := by
  obtain ⟨EM, e⟩ := I2OSP_k (Nat.mod_lt (OS2IP S ^ P.e.val) P.n.2)
  by_cases S.length = k P.n <;> by_cases OS2IP S < P.n <;>
    simp [RSASSA_PKCS1_V1_5_VERIFY, RSAVP1_eq, RSAEP_eq, *, Option.bind_eq_none_iff]
  exact Option.eq_none_iff_forall_ne_some.symm

theorem RSASSA_PKCS1_V1_5_SIGN_isSome (hn : 0 < K.n) : (RSASSA_PKCS1_V1_5_SIGN Hash id K M).isSome ↔
    (EMSA_PKCS1_v1_5_ENCODE Hash id M (k K.n)).isSome := by
  unfold RSASSA_PKCS1_V1_5_SIGN
  cases e : EMSA_PKCS1_v1_5_ENCODE Hash id M (k K.n)
  · rfl
  · obtain ⟨-, T, j, -, -, e⟩ := EMSA_PKCS1_v1_5_ENCODE_eq_some.1 e
    exact iff_of_true (RSADP_I2OSP K (e ▸ OS2IP_zero_lt hn (by simpa using (congrArg List.length e).symm))) rfl

end Standards.Rfc8017
