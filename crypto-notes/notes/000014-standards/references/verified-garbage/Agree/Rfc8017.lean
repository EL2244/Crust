import Agree.Fips180
import Agree.Fips202
import Agree.Rfc8017.Primitives
import VerifiedGarbage.Spec.RsaOaep
import VerifiedGarbage.Spec.RsaPkcs1Enc
import VerifiedGarbage.Spec.RsaPkcs1Sig
import VerifiedGarbage.Spec.RsaPss

/-! RFC 8017, sections 7 to 9 and B.2. The outside signature schemes take the hash value of the message. -/
namespace Agree.Rfc8017
open Standards Standards.Rfc8017 Standards.Fips180 Standards.Fips202 VG.Spec

/-! ## Hash functions and MGF1 -/

/-- `H'` is `H` wherever `H` is defined. -/
structure Same (H' : Mgf1.Hash) (H : Hash) : Prop where
  len : H'.len = H.L
  hash : ∀ m h, H'.hash m = (H m h).toList

theorem same_sha1 : Same Mgf1.sha1 SHA1.bytes := ⟨rfl, Fips180.sha1⟩
theorem same_sha224 : Same Mgf1.sha224 SHA224.bytes := ⟨rfl, Fips180.sha224⟩
theorem same_sha256 : Same Mgf1.sha256 SHA256.bytes := ⟨rfl, Fips180.sha256⟩
theorem same_sha384 : Same Mgf1.sha384 SHA384.bytes := ⟨rfl, Fips180.sha384⟩
theorem same_sha512 : Same Mgf1.sha512 SHA512.bytes := ⟨rfl, Fips180.sha512⟩
theorem same_sha512_224 : Same Mgf1.sha512_224 SHA512_224.bytes := ⟨rfl, Fips180.sha512_224⟩
theorem same_sha512_256 : Same Mgf1.sha512_256 SHA512_256.bytes := ⟨rfl, Fips180.sha512_256⟩
theorem same_sha3_224 (max h) : Same Mgf1.sha3_224 (SHA3_224.bytes max h) := ⟨rfl, fun m _ => Fips202.sha3_224 m⟩
theorem same_sha3_256 (max h) : Same Mgf1.sha3_256 (SHA3_256.bytes max h) := ⟨rfl, fun m _ => Fips202.sha3_256 m⟩
theorem same_sha3_384 (max h) : Same Mgf1.sha3_384 (SHA3_384.bytes max h) := ⟨rfl, fun m _ => Fips202.sha3_384 m⟩
theorem same_sha3_512 (max h) : Same Mgf1.sha3_512 (SHA3_512.bytes max h) := ⟨rfl, fun m _ => Fips202.sha3_512 m⟩

variable {H' G' : Mgf1.Hash} {H G : Hash} {nB eB dB pB qB dPB dQB qInvB M L : Bytes} {P : PublicKey} {K : SecondForm}

theorem toList_xor {n : ℕ} (X Y : Vector Byte n) : (X ^^^ Y).toList = Mgf1.xorBytes X.toList Y.toList :=
  Vector.toList_zipWith

/-- Every seed and length that the text admits. The outside function has no limits. -/
theorem mgf1 (same : Same G' G) {seed : Bytes} {n : ℕ} {mask} (e : MGF1 G seed n = some mask) :
    Mgf1.mgf1 G' seed n = mask.toList := by
  have blocks (h) (n T) (e : MGF1.T G seed h n = some T) :
      ((List.range n).flatMap fun i => G'.hash (seed ++ Rsa.i2osp i 4)) = T.toList := by
    induction n with
    | zero => cases e; rfl
    | succ n ih =>
      simp only [MGF1.T, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at e
      obtain ⟨T, eT, C, eC, rfl⟩ := e
      simp [List.range_succ, ih T eT, i2osp eC, ← same.hash]
  simp only [MGF1, Option.ite_none_left_eq_some, Option.dite_none_left_eq_some, Option.bind_eq_bind,
    Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at e
  obtain ⟨-, _, T, eT, rfl⟩ := e
  rw [toList_first, ← blocks _ _ T eT, Mgf1.mgf1, same.len, ceilDiv, Nat.add_sub_assoc G.sizes.1]

/-- A hash function that takes 1028 octets serves for every modulus within the limits. -/
theorem Public.takes (h : Public nB eB P) (hG : 1028 < G.max) : (MGF1 G).Takes (k P.n) :=
  MGF1_takes (by have := h.modulus; simp only [k, ceilDiv]; omega)

theorem Public.takes' (h : Public nB eB P) (hG : 1028 < G.max) : (MGF1 G).Takes (ceilDiv (modBits P.n - 1) 8) :=
  MGF1_takes (by have := h.modulus; simp only [ceilDiv]; omega)

theorem length_mgf1 (same : Same G' G) {l} (takes : (MGF1 G).Takes l) {X : Bytes} {n} (hX : X.length ≤ l) (hn : n ≤ l) :
    (Mgf1.mgf1 G' X n).length = n := by
  obtain ⟨_, e⟩ := Option.isSome_iff_exists.1 (takes X n hX hn); simp [mgf1 same e]

theorem MGF1_eq (same : Same G' G) {l} (takes : (MGF1 G).Takes l) {X : Bytes} {n} (hX : X.length ≤ l) (hn : n ≤ l) :
    MGF1 G X n = some (octets n (Mgf1.mgf1 G' X n) (length_mgf1 same takes hX hn)) := by
  obtain ⟨_, e⟩ := Option.isSome_iff_exists.1 (takes X n hX hn)
  exact e.trans (congrArg some (Vector.toList_inj.1 (mgf1 same e).symm))

theorem Matches.bind {theirs : Rsa.Outcome} {ours} (h : Matches P K theirs ours) {f : Bytes → Rsa.Outcome} {g result}
    (hf : ∀ X, ours = some X → f X = (g X).elim .invalid .ok) (e : result = ours.bind g) :
    Matches P K (match theirs with | .ok X => f X | .invalid => .invalid | .fault => .fault) result := by
  obtain rfl | ⟨rfl, h⟩ := h
  · cases ours
    · exact .inl (e ▸ rfl)
    · exact .inl (e ▸ hf _ rfl)
  · exact .inr ⟨rfl, h⟩

/-! ## RSAES-OAEP -/

section
variable (hH : Same H' H) (hG : Same G' G) (large : 1028 < G.max)
include hH hG large

/-- Every key that the outside function takes, message, seed, and label within the limit of `H`. -/
theorem oaep_encrypt (h : Public nB eB P) (hL : L.length < H.max) (seed : Vector Byte H.L) :
    RsaOaep.encrypt H' G' nB eB L M seed.toList =
      (RSAES_OAEP_ENCRYPT H (MGF1 G) P M L (some seed)).map (·.toList) := by
  simp only [RsaOaep.encrypt, RsaOaep.encode, RSAES_OAEP_ENCRYPT, h.length, hH.len, hL, not_true, dite_false,
    Option.bind_eq_bind, Option.bind_some]
  split_ifs with h1 h2 h2 <;> try first | rfl | (simp at h1; omega)
  simp (disch := bound) only [MGF1_eq hG (h.takes large), Option.bind_some]
  simp [hH.hash _ hL, RsaOaep.zeros, publicOpChecked h, toList_xor]

/-- Every key that the outside function takes, ciphertext, and label within the limit of `H`. -/
theorem oaep_decrypt (h : Private nB eB pB qB dPB dQB qInvB P K) (hL : L.length < H.max) (C : Bytes) :
    Matches P K (RsaOaep.decrypt H' G' nB eB pB qB dPB dQB qInvB L C)
      (RSAES_OAEP_DECRYPT H (MGF1 G) (.second K) C L) := by
  have takes := h.n_eq ▸ h.takes large
  simp only [RsaOaep.decrypt, RSAES_OAEP_DECRYPT, h.length, ← h.n_eq, hL, not_true, dite_false]
  split
  · exact .inl rfl
  refine (privateChecked_matches h C).bind (g := RsaOaep.decode H' G' L) (fun X _ => by split <;> simp [*]) ?_
  cases RSADP (.second K) (OS2IP C)
  · simp
  simp only [Option.bind_eq_bind, Option.bind_some]
  cases I2OSP _ _
  · simp
  simp only [Option.bind_some, Option.map_some, RsaOaep.decode, Vector.length_toList, hH.len]
  split
  · rfl
  simp (disch := bound) only [MGF1_eq hG takes, Option.bind_some]
  simp only [ne_eq, ← Vector.toList_inj, toList_xor, toList_octets, toList_first, hH.hash _ hL, Nat.add_comm 1]
  rw [show (fun x : Byte => x == 0) = (fun x => decide (x = 0)) from rfl, List.take_one, List.head?_eq_getElem?,
    Vector.getElem?_toList, Vector.getElem?_eq_getElem (by omega)]
  generalize List.dropWhile .. = X
  split
  · simp only [← not_and_or, ite_not, Option.toList_some, List.cons.injEq, and_true]
    exact if_congr (and_comm.trans (and_congr_right' eq_comm)) rfl rfl
  · split <;> simp_all

end

/-! ## RSAES-PKCS1-v1_5 -/

/-- Every key that the outside function takes, message and padding string. -/
theorem pkcs1_encrypt (h : Public nB eB P) (PS : Vector Byte (k P.n - M.length - 3)) (hPS) :
    RsaPkcs1Enc.encrypt nB eB M PS.toList = (RSAES_PKCS1_V1_5_ENCRYPT P M (some PS) hPS).map (·.toList) := by
  have : PS.toList.all (· != 0) := List.all_eq_true.2 fun x hx => bne_iff_ne.2 fun e => hPS PS rfl
    (by simpa [e] using hx)
  simp only [RsaPkcs1Enc.encrypt, RSAES_PKCS1_V1_5_ENCRYPT, h.length, this, Vector.length_toList, and_true]
  split_ifs <;> try first | rfl | omega
  simp [publicOpChecked h, RsaPkcs1Enc.encode]

/-- The outside checks of an encoded message are those of step 3 in 7.2.2. -/
theorem implicitDecode {a b : Byte} {X : Bytes} (C : Bytes) : RsaPkcs1Enc.implicitDecode dB C (a :: b :: X) =
    match X.span (· ≠ 0x00) with
    | (PS, _ :: M) =>
      if a ≠ 0x00 ∨ b ≠ 0x02 ∨ PS.length < 8 then RsaPkcs1Enc.alternative (X.length + 2) dB C else M
    | _ => RsaPkcs1Enc.alternative (X.length + 2) dB C := by
  split
  · obtain ⟨rfl, hPS, -⟩ := span_nonzero.1 ‹_›
    rename_i PS _ M _
    have : RsaPkcs1Enc.separator (a :: b :: (PS ++ 0x00 :: M)) = some (PS.length + 2) := by
      have : PS.findIdx? (· == 0#8) = none := by simpa using fun x hx e => hPS (by subst e; exact hx)
      simp [RsaPkcs1Enc.separator, List.findIdx?_append, List.findIdx?_cons, this]
    simp only [RsaPkcs1Enc.implicitDecode, RsaPkcs1Enc.valid, RsaPkcs1Enc.msgLength, RsaPkcs1Enc.lastN, this]
    rw [show _ - (_ - _ - 1) = PS.length + 1 + 2 by bound]
    rw [← ite_not]
    exact if_congr (by simp; grind) (by simp) (by simp)
  · rename_i h
    have : RsaPkcs1Enc.separator (a :: b :: X) = none := by
      simp only [RsaPkcs1Enc.separator, List.drop_succ_cons, List.drop_zero, Option.map_eq_none_iff,
        List.findIdx?_eq_none_iff, beq_eq_false_iff_ne]
      rintro _ hx rfl
      obtain ⟨PS, M, e, hPS⟩ := List.eq_append_cons_of_mem hx
      exact h _ _ _ (span_nonzero.2 ⟨e, hPS, rfl⟩)
    simp [RsaPkcs1Enc.implicitDecode, RsaPkcs1Enc.valid, this]

/-- Every key that the outside function takes, and every ciphertext. Where step 3 refuses the encoded message, the
outside function gives a message derived from `dB` and the ciphertext. -/
theorem pkcs1_decrypt (h : Private nB eB pB qB dPB dQB qInvB P K) (C : Bytes) :
    Matches P K (RsaPkcs1Enc.decrypt nB eB dB pB qB dPB dQB qInvB C)
      (if C.length = k P.n ∧ OS2IP C < P.n
        then some ((RSAES_PKCS1_V1_5_DECRYPT (.second K) C).getD (RsaPkcs1Enc.alternative (k P.n) dB C))
        else RSAES_PKCS1_V1_5_DECRYPT (.second K) C) := by
  have hk : 11 ≤ k P.n := by have := h.modulus; simp only [k, ceilDiv]; omega
  simp only [RsaPkcs1Enc.decrypt, RsaPkcs1Enc.decryptWith, RSAES_PKCS1_V1_5_DECRYPT, h.length, ← h.n_eq] at hk ⊢
  by_cases hC : C.length = k (PrivateKey.second K).n
  swap
  · exact .inl (by simp [hC])
  rw [if_yes ⟨hC, hk⟩, dif_no (by omega)]
  refine (privateChecked_matches h C).bind (g := fun X => some (RsaPkcs1Enc.implicitDecode dB C X)) (fun _ _ => rfl) ?_
  split
  · obtain ⟨EM, e⟩ := Option.isSome_iff_exists.1 (RSADP_I2OSP (.second K) ‹_ ∧ _›.2)
    obtain ⟨m, e, e'⟩ := Option.bind_eq_some_iff.1 e
    simp only [e, e', Option.bind_eq_bind, Option.bind_some, Option.map_some]
    have : EM.toList = EM[0] :: EM[1] :: EM.toList.drop 2 := by
      rw [← Vector.getElem_toList (by bound), ← Vector.getElem_toList (by bound), ← List.drop_eq_getElem_cons,
        ← List.drop_eq_getElem_cons]; rfl
    conv_rhs => rw [this, implicitDecode, show (_ : Bytes).length + 2 = k (PrivateKey.second K).n by bound]
    generalize List.span .. = X
    obtain ⟨PS, _ | _⟩ := X
    · rfl
    · dsimp only; split <;> rfl
  · rw [show RSADP _ (OS2IP C) = none from if_yes (by simp_all) ..]; rfl

/-! ## EMSA-PSS and RSASSA-PSS -/

theorem toList_clearLeft {n b : ℕ} (X : Vector Byte n) (h) : (clearLeft b X h).toList = RsaPss.clearTop b X.toList := by
  obtain ⟨⟨_ | _⟩, rfl⟩ := X
  · simp at h
  · rfl

theorem length_clearTop (b : ℕ) (X : Bytes) : (RsaPss.clearTop b X).length = X.length := by cases X <;> rfl

theorem OS2IP_zeros (j : ℕ) (X : Bytes) : OS2IP (RsaPss.zeros j ++ X) = OS2IP X := by
  induction j <;> simp_all [RsaPss.zeros, List.replicate_succ, OS2IP_cons]

theorem dropWhile_iff {D salt : Bytes} {j : ℕ} (hj : j < D.length) :
    D.dropWhile (· == 0) = 0x01 :: salt ∧ D.length = j + 1 + salt.length ↔
      D.take j = .replicate j 0x00 ∧ D[j] = 0x01 ∧ salt = D.drop (j + 1) := by
  rw [show (fun x : Byte => x == 0) = (fun x => decide (x = 0)) from rfl, dropWhile_zero]
  refine ⟨fun ⟨⟨i, e⟩, l⟩ => ?_, fun ⟨e, e', s⟩ => ⟨⟨j, ?_⟩, by simp [s]; omega⟩⟩
  · obtain rfl : i = j := by simp [e] at l; omega
    simp [e, ← List.drop_drop]
  · rw [← e, ← e', s, ← List.drop_eq_getElem_cons, List.take_append_drop]

section
variable (hH : Same H' H) (hG : Same G' G) (hM : M.length < H.max) {sLen emBits : ℕ}
include hH hG

/-- Every message within the limit of `H`, salt, and length for which MGF1 gives masks. -/
theorem pss_encode (takes : (MGF1 G).Takes (ceilDiv emBits 8)) (salt : Vector Byte sLen) (hs) :
    RsaPss.encode H' G' (H M hM).toList salt.toList emBits =
      (EMSA_PSS_ENCODE H (MGF1 G) sLen M emBits (some salt) hs).map (·.toList) := by
  simp only [RsaPss.encode, EMSA_PSS_ENCODE, show RsaPss.emLength emBits = ceilDiv emBits 8 from rfl, hH.len, hM,
    not_true, dite_false, Option.bind_eq_bind, Option.bind_some, Vector.length_toList, ne_eq, false_or]
  split
  · rfl
  simp (disch := bound) only [MGF1_eq hG takes, Option.bind_some]
  simp [← hH.hash, toList_clearLeft, toList_xor, RsaPss.zeros]

/-- The same, with every encoded message. -/
theorem pss_verifyEncoding (takes : (MGF1 G).Takes (ceilDiv emBits 8)) (EM : Vector Byte (ceilDiv emBits 8)) (hs) :
    RsaPss.verifyEncoding H' G' (H M hM).toList EM.toList emBits (some sLen) =
      EMSA_PSS_VERIFY H (MGF1 G) sLen M emBits EM hs := by
  rw [Bool.eq_iff_iff]
  simp only [RsaPss.verifyEncoding, EMSA_PSS_VERIFY, show RsaPss.emLength emBits = ceilDiv emBits 8 from rfl, hH.len,
    hM,
    not_true, Vector.length_toList, ne_eq, false_or, Option.getD_some, Id.run, Id, pure,
    Standards.Rfc8017.ite_false, Standards.Rfc8017.dite_false, clearLeft_eq_iff, not_not, not_false_eq_true]
  by_cases hem : ceilDiv emBits 8 < H.L + sLen + 2
  · simp [hem]
  simp (disch := bound) only [MGF1_eq hG takes, hem, not_false_eq_true, true_and, exists_true_left]
  refine and_congr (by simp [List.getLast?_eq_getElem?, show ceilDiv emBits 8 - 1 < ceilDiv emBits 8 by omega])
    (and_congr (by rw [← Vector.toList_inj, toList_clearLeft, toList_first]) ?_)
  generalize_proofs
  generalize hDB : clearLeft _ (_ ^^^ _) _ = DB at *
  rw [show RsaPss.clearTop .. = DB.toList by rw [← hDB, toList_clearLeft, toList_xor]; rfl]
  have key {salt} := dropWhile_iff (D := DB.toList) (salt := salt) (j := ceilDiv emBits 8 - H.L - sLen - 2) (by bound)
  simp only [Standards.Rfc8017.ite_false, not_or, not_not, decide_eq_true_eq, ← Vector.toList_inj, ← hH.hash,
    toList_first,
    toList_octets, Vector.toList_replicate, Vector.length_toList, Vector.getElem_toList] at key ⊢
  rw [show ceilDiv emBits 8 - H.L - 1 - sLen = ceilDiv emBits 8 - H.L - sLen - 2 + 1 by omega]
  refine ⟨fun h => ?_, fun ⟨⟨h1, h2⟩, h3⟩ => ?_⟩
  · split at h <;> simp only [Bool.and_eq_true, Option.all_some, beq_iff_eq, reduceCtorEq] at h
    obtain ⟨h1, h2, rfl⟩ := key.1 ⟨‹_›, by omega⟩
    exact ⟨⟨h1, h2⟩, h.2.symm⟩
  · obtain ⟨e, l⟩ := key.2 ⟨h1, h2, rfl⟩
    simp only [e]
    exact Bool.and_eq_true_iff.2 ⟨beq_iff_eq.2 (by omega), beq_iff_eq.2 h3.symm⟩

/-- Without an expected length, the outside function accepts what the text accepts for some length of the salt. -/
theorem pss_verifyEncoding_none (takes : (MGF1 G).Takes (ceilDiv emBits 8)) (EM : Vector Byte (ceilDiv emBits 8))
    (hmax : 8 + ceilDiv emBits 8 ≤ H.max) : RsaPss.verifyEncoding H' G' (H M hM).toList EM.toList emBits none ↔
      ∃ sLen hs, EMSA_PSS_VERIFY H (MGF1 G) sLen M emBits EM hs := by
  simp only [← pss_verifyEncoding hH hG hM takes, RsaPss.verifyEncoding, Standards.Rfc8017.ite_false, not_or,
    exists_prop,
    show RsaPss.emLength emBits = ceilDiv emBits 8 from rfl, hH.len, Option.getD_some, Option.getD_none]
  refine ⟨fun ⟨⟨h0, h1, h2⟩, h3, h4, h⟩ => ?_, fun ⟨_, _, ⟨h0, h1, h2⟩, h3, h4, h⟩ => ⟨⟨h0, h1, by omega⟩, h3, h4,
    ?_⟩⟩ <;>
    split at h <;> simp only [Bool.and_eq_true, reduceCtorEq] at h
  · rename_i salt e
    have : salt.length + 1 ≤ ceilDiv emBits 8 - H.L - 1 := by
      refine (e ▸ (List.dropWhile_sublist _).length_le :).trans ?_
      rw [length_clearTop]; simp [Mgf1.xorBytes]
    exact ⟨salt.length, by omega, ⟨h0, h1, by omega⟩, h3, h4, by simpa using h.2⟩
  · simpa using h.2

variable (large : 1028 < G.max)
include large

theorem pss_encodeK (h : Public nB eB P) (salt : Vector Byte sLen) (hs) :
    (RsaPss.encodeK H' G' nB (H M hM).toList salt.toList).map OS2IP =
      (EMSA_PSS_ENCODE H (MGF1 G) sLen M (modBits P.n - 1) (some salt) hs).map (OS2IP ·.toList) := by
  rw [RsaPss.encodeK, os2ip, h.n, show RsaPss.bitLength = modBits from rfl,
    pss_encode hH hG hM (h.takes' large) salt hs]
  simp [Function.comp_def, OS2IP_zeros]

/-- Every key that the outside function takes, message within the limit of `H`, and salt. -/
theorem pss_sign (h : Private nB eB pB qB dPB dQB qInvB P K) (salt : Vector Byte sLen) (hs) :
    Matches P K (RsaPss.sign H' G' nB eB pB qB dPB dQB qInvB (H M hM).toList salt.toList)
      ((RSASSA_PSS_SIGN H (MGF1 G) sLen (.second K) M (some salt) hs).map (·.toList)) := by
  have := pss_encodeK hH hG hM large h.toPublic salt hs
  simp only [RsaPss.sign, RSASSA_PSS_SIGN, RSASP1_eq]
  rw [← h.n_eq] at this
  generalize EMSA_PSS_ENCODE .. = ours at *
  generalize RsaPss.encodeK .. = theirs at *
  cases ours <;> cases theirs <;> simp only [Option.map_some, Option.map_none, reduceCtorEq, Option.some.injEq] at this
  · exact .inl rfl
  · simpa [← this] using privateChecked_matches h _

omit hH hG large in
theorem pss_verify_iff (h : Public nB eB P) {D S : Bytes} {o} : RsaPss.verify H' G' nB eB D S o ↔ S.length = k P.n ∧
    ∃ m EM, RSAEP P (OS2IP S) = some m ∧ I2OSP m (ceilDiv (modBits P.n - 1) 8) = some EM ∧
      RsaPss.verifyEncoding H' G' D EM.toList (modBits P.n - 1) o := by
  have hl : ceilDiv (modBits P.n - 1) 8 ≤ k P.n := by simp only [k, ceilDiv]; omega
  simp only [RsaPss.verify, publicOpChecked h, os2ip, h.n, h.length, Bool.and_eq_true, beq_iff_eq, I2OSP_eq_some,
    show RsaPss.bitLength = modBits from rfl, show ∀ b, RsaPss.emLength b = ceilDiv b 8 from fun _ => rfl]
  refine and_congr_right fun _ => ?_
  cases e : RSAEP P (OS2IP S)
  · simp
  obtain ⟨X, e⟩ := I2OSP_k (RSAEP_lt e).2
  simp only [e, Option.bind_some, Option.map_some, Bool.and_eq_true, beq_iff_eq]
  rw [I2OSP_eq_some] at e
  refine ⟨fun ⟨z, v⟩ => ⟨_, octets _ (X.toList.drop (k P.n - ceilDiv (modBits P.n - 1) 8)), rfl, ?_, v⟩, ?_⟩
  · rw [toList_octets, ← OS2IP_zeros, ← z, List.take_append_drop, e]
  · rintro ⟨_, EM, ⟨⟩, e', v⟩
    rw [OS2IP_inj (by simp [RsaPss.zeros, hl])
      (e.trans ((OS2IP_zeros (k P.n - ceilDiv (modBits P.n - 1) 8) _).trans e').symm)]
    simpa [RsaPss.zeros] using v

omit hH hG large in
theorem RSASSA_PSS_VERIFY_eq {MGF} {S : Bytes} {hs} : RSASSA_PSS_VERIFY H MGF sLen P M S hs ↔ S.length = k P.n ∧
    ∃ m EM, RSAEP P (OS2IP S) = some m ∧ I2OSP m (ceilDiv (modBits P.n - 1) 8) = some EM ∧
      EMSA_PSS_VERIFY H MGF sLen M (modBits P.n - 1) EM hs := by
  simp only [RSASSA_PSS_VERIFY, RSAVP1_eq, Id.run, Id, pure, Standards.Rfc8017.ite_false, ne_eq, not_not]
  cases RSAEP P (OS2IP S)
  · simp
  · dsimp only; cases e : I2OSP .. <;> simp [e]

/-- Every key that the outside function takes, message within the limit of `H`, signature and length of the salt. -/
theorem pss_verify (h : Public nB eB P) (S : Bytes) (hs) :
    RsaPss.verify H' G' nB eB (H M hM).toList S (some sLen) = RSASSA_PSS_VERIFY H (MGF1 G) sLen P M S hs := by
  rw [Bool.eq_iff_iff]
  simp only [pss_verify_iff h, RSASSA_PSS_VERIFY_eq, pss_verifyEncoding hH hG hM (h.takes' large) _ hs]

/-- The same without an expected length. -/
theorem pss_verify_none (h : Public nB eB P) (S : Bytes) (hmax : 1032 ≤ H.max) :
    RsaPss.verify H' G' nB eB (H M hM).toList S none ↔ ∃ sLen hs, RSASSA_PSS_VERIFY H (MGF1 G) sLen P M S hs := by
  have : 8 + ceilDiv (modBits P.n - 1) 8 ≤ H.max := by have := h.modulus; simp only [ceilDiv]; omega
  simp only [pss_verify_iff h, RSASSA_PSS_VERIFY_eq, pss_verifyEncoding_none hH hG hM (h.takes' large) _ this]
  exact ⟨fun ⟨a, _, _, b, c, _, hs, d⟩ => ⟨_, hs, a, _, _, b, c, d⟩,
    fun ⟨_, hs, a, _, _, b, c, d⟩ => ⟨a, _, _, b, c, _, hs, d⟩⟩

end

/-! ## EMSA-PKCS1-v1_5 and RSASSA-PKCS1-v1_5 -/

/-- The identifiers of B.1, and those of the SHA-3 functions in the same arc. -/
def oid : RsaPkcs1Sig.Hash → X690.OID
  | .md5 => id_md5 | .sha1 => id_sha1 | .sha224 => id_sha224 | .sha256 => id_sha256 | .sha384 => id_sha384
  | .sha512 => id_sha512 | .sha512_224 => id_sha512_224 | .sha512_256 => id_sha512_256
  | .sha3_224 => [2, 16, 840, 1, 101, 3, 4, 2, 7] | .sha3_256 => [2, 16, 840, 1, 101, 3, 4, 2, 8]
  | .sha3_384 => [2, 16, 840, 1, 101, 3, 4, 2, 9] | .sha3_512 => [2, 16, 840, 1, 101, 3, 4, 2, 10]

/-- Every hash value of the length that goes with the name. -/
theorem digestInfo (name : RsaPkcs1Sig.Hash) {D : Bytes} (hD : D.length = name.len) :
    X690.encode (DigestInfo.mk ⟨oid name, some .null⟩ D) = some (RsaPkcs1Sig.digestInfo name D) := by
  obtain ⟨C, hC, h, e⟩ : ∃ C ∈ X690.oidContents (oid name), C.length + name.len + 8 ≤ 127 ∧
      name.prefix = [0x30, .ofNat 8 (C.length + name.len + 8), 0x30, .ofNat 8 (C.length + 4), 0x06,
        .ofNat 8 C.length] ++
        C ++ [0x05, 0x00, 0x04, .ofNat 8 name.len] := by
    cases name <;> decide +kernel
  rw [encode_DigestInfo hC (hD ▸ h), hD, RsaPkcs1Sig.digestInfo, e]

section
variable {name : RsaPkcs1Sig.Hash} (hH : H.L = name.len) (hM : M.length < H.max)
include hH

/-- Every hash function whose values have the length that goes with the name, every message within its limit, and
every length. -/
theorem pkcs1_encode (emLen : ℕ) : RsaPkcs1Sig.encode name (H M hM).toList emLen =
    (EMSA_PKCS1_v1_5_ENCODE H (oid name) M emLen).map (·.toList) := by
  simp only [RsaPkcs1Sig.encode, EMSA_PKCS1_v1_5_ENCODE, hM, not_true, dite_false,
    digestInfo name (Vector.length_toList.trans hH),
    Option.bind_eq_bind, Option.bind_some, Vector.length_toList, hH, ne_eq, false_or]
  split <;> rfl

/-- The same functions and messages, with every key that the outside function takes. -/
theorem pkcs1_sign (h : Private nB eB pB qB dPB dQB qInvB P K) :
    Matches P K (RsaPkcs1Sig.sign nB eB pB qB dPB dQB qInvB name (H M hM).toList)
      ((RSASSA_PKCS1_V1_5_SIGN H (oid name) (.second K) M).map (·.toList)) := by
  simp only [RsaPkcs1Sig.sign, RSASSA_PKCS1_V1_5_SIGN, RSASP1_eq, pkcs1_encode hH hM, h.length, ← h.n_eq]
  cases EMSA_PKCS1_v1_5_ENCODE ..
  · exact .inl rfl
  · simpa using privateChecked_matches h _

/-- The same, with every signature. The outside function does not tell an error from an invalid signature. -/
theorem pkcs1_verify (h : Public nB eB P) (S : Bytes) : RsaPkcs1Sig.verify nB eB name (H M hM).toList S =
    (RSASSA_PKCS1_V1_5_VERIFY H (oid name) P M S).getD false := by
  simp only [RsaPkcs1Sig.verify, RSASSA_PKCS1_V1_5_VERIFY, RSAVP1_eq, pkcs1_encode hH hM, publicOpChecked h, h.length]
  by_cases hS : S.length = k P.n <;> simp only [hS, ne_eq, not_true, not_false_eq_true, ite_true, ite_false]
  · cases RSAEP ..
    · rfl
    · dsimp only [Option.bind_some]
      cases I2OSP .. <;> cases EMSA_PKCS1_v1_5_ENCODE .. <;> simp [Bool.beq_eq_decide_eq, Vector.toList_inj]
  · rfl

omit hH in
theorem unpad_iff {EM T : Bytes} : RsaPkcs1Sig.unpad EM = some T ↔
    ∃ j, 8 ≤ j ∧ EM = [0x00, 0x01] ++ .replicate j 0xff ++ [0x00] ++ T := by
  refine ⟨fun h => ?_, ?_⟩
  · unfold RsaPkcs1Sig.unpad at h
    split at h <;> try split at h
    all_goals simp only [Option.ite_none_right_eq_some, Option.some.injEq, reduceCtorEq] at h
    obtain ⟨⟨rfl, rfl, rfl, hj⟩, rfl⟩ := h
    refine ⟨_, hj, ?_⟩
    rw [← List.eq_replicate_of_mem fun a ha => eq_of_beq (List.all_eq_true.1 List.all_takeWhile a ha)]
    simpa using (‹_ = _ :: _› ▸ List.takeWhile_append_dropWhile).symm
  · rintro ⟨j, hj, rfl⟩
    simp [RsaPkcs1Sig.unpad, hj]

/-- The outside function recovers the hash value of `M` exactly from the valid signatures of `M`. -/
theorem pkcs1_recover (h : Public nB eB P) (S : Bytes) : RsaPkcs1Sig.recover nB eB name S = some (H M hM).toList ↔
    RSASSA_PKCS1_V1_5_VERIFY H (oid name) P M S = some true := by
  refine .trans ?_ (show _ ↔ _ by simpa [Option.getD_eq_iff] using Bool.eq_iff_iff.1 (pkcs1_verify hH hM h S))
  have hD : (H M hM).toList.length = name.len := by simp [hH]
  generalize (H M hM).toList = D at *
  simp only [RsaPkcs1Sig.recover, RsaPkcs1Sig.verify, publicOpChecked h, h.length]
  split_ifs
  swap
  · simp
  cases (RSAEP ..).bind _ <;> simp only [Option.map_some, Option.map_none, reduceCtorEq]
  rename_i EM
  simp only [RsaPkcs1Sig.encode, RsaPkcs1Sig.digestInfo, hD, ne_eq, not_true, false_or]
  refine ⟨fun e => ?_, fun e => ?_⟩
  · split at e <;> simp only [Option.ite_none_right_eq_some, Option.some.injEq, reduceCtorEq] at e
    rename_i T _
    obtain ⟨j, hj, e'⟩ := unpad_iff.1 ‹_›
    rw [← List.take_append_drop name.prefix.length T, e.1.2, e.2] at e'
    have := congrArg List.length e'
    rw [if_no (by bound), e', show _ - _ - 3 = j by bound]
    simp
  · split_ifs at e
    rw [beq_iff_eq] at e
    simp [unpad_iff.2 ⟨_, by omega, e⟩, hD]

end

/-! ## Other keys -/

/-- The outside schemes refuse every public key beyond their limits. -/
theorem refused_public (h : ¬∃ P, Public nB eB P) (X : Bytes) (o name) :
    RsaOaep.encrypt H' G' nB eB L M X = none ∧ RsaPkcs1Enc.encrypt nB eB M X = none ∧
    RsaPss.verify H' G' nB eB M X o = false ∧ RsaPkcs1Sig.verify nB eB name M X = false ∧
    RsaPkcs1Sig.recover nB eB name X = none := by
  simp [RsaOaep.encrypt, RsaPkcs1Enc.encrypt, RsaPss.verify, RsaPkcs1Sig.verify, RsaPkcs1Sig.recover,
    publicOpChecked_none h]

/-- The same for private keys whose components are positive. -/
theorem refused_private (h : ¬∃ P K, Private nB eB pB qB dPB dQB qInvB P K)
    (pos : 0 < OS2IP dPB ∧ 0 < OS2IP dQB ∧ 0 < OS2IP qInvB) (X : Bytes) (name) :
    RsaOaep.decrypt H' G' nB eB pB qB dPB dQB qInvB L X = .invalid ∧
    RsaPkcs1Enc.decrypt nB eB dB pB qB dPB dQB qInvB X = .invalid ∧
    RsaPss.sign H' G' nB eB pB qB dPB dQB qInvB M X = .invalid ∧
    RsaPkcs1Sig.sign nB eB pB qB dPB dQB qInvB name M = .invalid := by
  simp only [RsaOaep.decrypt, RsaPkcs1Enc.decrypt, RsaPkcs1Enc.decryptWith, RsaPss.sign, RsaPkcs1Sig.sign,
    privateChecked_invalid h pos, ite_self, true_and]
  constructor <;> split <;> rfl

end Agree.Rfc8017
