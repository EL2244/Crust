import Standards.Rfc5116.Lemmas
import Theorems.Rfc9605.Compound

/-! Sections 4.4 and 4.5: nonces, decryption, the use of keys, and the cipher suites. -/
namespace Standards.Rfc9605
open Rfc5869 (HKDF_Extract HKDF_Expand)
open Rfc8032 (ascii)
variable {suite : CipherSuite}

/-! ## Keys and nonces -/

private theorem bytesBE_inj {n : ℕ} {x y : BitVec (8 * n)} (h : (bytesBE x).toList = bytesBE y) : x = y :=
  BitVec.eq_of_toNat_eq (by rw [← natOfBytesBE_bytesBE, h, natOfBytesBE_bytesBE])

def label (s : String) (KID : BitVec 64) (cipher_suite : BitVec 16) : Bytes :=
  ascii s ++ bytesBE (n := 8) KID ++ bytesBE (n := 2) cipher_suite

/-- The key, the salt and the next `base_key` of 5.1 are expanded from one secret. -/
theorem expanded (base_key : BaseKey suite) : ∃ sframe_secret,
    (∀ KID, ∃ h₁ h₂ h₃ h₄, derive_key_salt suite KID base_key =
      (HKDF_Expand suite.Hash sframe_secret (label "SFrame 1.0 Secret key " KID suite.cipher_suite) _ h₁ h₂,
       HKDF_Expand suite.Hash sframe_secret (label "SFrame 1.0 Secret salt " KID suite.cipher_suite) _ h₃ h₄)) ∧
    ∃ h₁ h₂, (ratchet base_key).1 = HKDF_Expand suite.Hash sframe_secret (ascii "SFrame 1.0 Ratchet") suite.Nh h₁ h₂ :=
  ⟨_, fun _ => ⟨_, _, _, _, rfl⟩, by simp [CipherSuite.Nh]; omega, _, rfl⟩

/-- A label determines its purpose, the KID and the cipher suite. -/
theorem labels_inj {s s' : String} (hs : s ∈ ["SFrame 1.0 Secret key ", "SFrame 1.0 Secret salt "])
    (hs' : s' ∈ ["SFrame 1.0 Secret key ", "SFrame 1.0 Secret salt "]) {KID KID' : BitVec 64} {c c' : BitVec 16}
    (e : label s KID c = label s' KID' c') : s = s' ∧ KID = KID' ∧ c = c' := by
  obtain ⟨e, e₂⟩ := List.append_inj' e (by simp)
  obtain ⟨e, e₁⟩ := List.append_inj' e (by simp)
  refine ⟨?_, bytesBE_inj e₁, bytesBE_inj e₂⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs hs'
  rcases hs with rfl | rfl <;> rcases hs' with rfl | rfl <;> simp [ascii] at e ⊢

theorem label_ne_ratchet {s : String} (hs : s ∈ ["SFrame 1.0 Secret key ", "SFrame 1.0 Secret salt "]) (KID c) :
    label s KID c ≠ ascii "SFrame 1.0 Ratchet" := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl <;> simp [label, ascii]

theorem nonce_eq {n : ℕ} (salt : Vector Byte n) (CTR : ℕ) (h) :
    natOfBytesBE (salt ^^^ encode_big_endian CTR n h) = natOfBytesBE salt ^^^ CTR := by
  conv_rhs => rw [← natOfBytesBE_encode CTR n h]
  refine Nat.eq_of_testBit_eq fun i => ?_
  simp only [Nat.testBit_xor, natOfBytesBE, ← natOfBitsLsb_bitsOfBytesLsb, testBit_natOfBitsLsb, getElem?_bitsOfBytesLsb]
  by_cases i / 8 < n <;> simp [*]

theorem nonce_inj (salt : Vector Byte suite.AEAD.Nn) {CTR CTR' : BitVec 64}
    (e : salt ^^^ encode_big_endian CTR.toNat _ (CTR_fits suite CTR) =
      salt ^^^ encode_big_endian CTR'.toNat _ (CTR_fits suite CTR')) : CTR = CTR' := by
  have := congrArg (natOfBytesBE ·.toList) e
  simp only [nonce_eq] at this
  exact BitVec.eq_of_toNat_eq (by simpa [← Nat.xor_assoc] using congrArg (natOfBytesBE salt ^^^ ·) this)

/-! ## Encryption and decryption -/

/-- The algorithm decrypts what it encrypts, and nothing else. -/
class AEAD.Correct (A : AEAD) : Prop where
  Decrypt_eq_some {key nonce aad ct pt} :
    A.Decrypt key nonce aad ct = some pt ↔ (A.Encrypt key nonce aad pt).map Vector.toList = some ct

variable {key_store : KeyStore suite} {CTR KID : BitVec 64} {metadata pt ct : Bytes}

/-- Encryption, with the nonce as the words describe it. -/
theorem encrypt_eq_some : encrypt key_store CTR KID metadata pt = some ct ↔
    ∃ key salt c, key_store KID = some (key, salt) ∧ ct = encode_sframe_header CTR KID ++ c ∧
      (suite.AEAD.Encrypt key (bytesBE (.ofNat _ (natOfBytesBE salt ^^^ CTR.toNat)))
        (encode_sframe_header CTR KID ++ metadata) pt).map Vector.toList = some c := by
  have (salt : Vector Byte suite.AEAD.Nn) : bytesBE (.ofNat _ (natOfBytesBE salt ^^^ CTR.toNat)) =
      salt ^^^ encode_big_endian CTR.toNat _ (CTR_fits suite CTR) := by
    rw [← nonce_eq _ _ (CTR_fits suite CTR)]
    exact Vector.toList_inj.1 (bitsOfBytesMsb_inj (by
      rw [bitsOfBytesMsb_bytesBE, ← natOfBitsMsb_bitsOfBytesMsb]
      exact congrArg Vector.toList (bitsMsb_ofNat_natOfBitsMsb ⟨(bitsOfBytesMsb _).toArray, by simp⟩)))
  simp only [encrypt, this, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.map_eq_some_iff, Option.pure_def,
    Option.some.injEq, Prod.exists]
  exact ⟨fun ⟨_, _, e, _, e', h⟩ => ⟨_, _, _, e, h.symm, _, e', rfl⟩,
    fun ⟨_, _, _, e, h, _, e', h'⟩ => ⟨_, _, e, _, e', by rw [h, h']⟩⟩

private theorem encrypt_some (h : encrypt key_store CTR KID metadata pt = some ct) :
    ∃ c : Vector Byte (pt.length + suite.AEAD.Nt), ct = encode_sframe_header CTR KID ++ c := by
  simp only [encrypt, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
  obtain ⟨_, -, c, -, rfl⟩ := h
  exact ⟨c, rfl⟩

theorem length_encrypt (h : encrypt key_store CTR KID metadata pt = some ct) :
    ct.length = pt.length + (1 + (compact CTR).2.2.length + (compact KID).2.2.length + suite.AEAD.Nt) := by
  obtain ⟨c, rfl⟩ := encrypt_some h
  simp +arith [encode_sframe_header]

/-- A ciphertext with a header of minimal length decrypts to the plaintext of which it is the encryption. -/
theorem decrypt_eq_some [c : suite.AEAD.Correct] (rest : Bytes) :
    decrypt key_store metadata (encode_sframe_header CTR KID ++ rest) = some pt ↔
      encrypt key_store CTR KID metadata pt = some (encode_sframe_header CTR KID ++ rest) := by
  simp [decrypt, encrypt, parse_encode, Option.bind_eq_some_iff, c.Decrypt_eq_some]

theorem decrypt_encrypt [suite.AEAD.Correct] (h : encrypt key_store CTR KID metadata pt = some ct) :
    decrypt key_store metadata ct = some pt := by
  obtain ⟨c, rfl⟩ := encrypt_some h
  exact (decrypt_eq_some _).2 h

/-! ## Key selection -/

namespace Client
variable {client client' receiver : Client suite}

theorem encrypt_eq_some : client.encrypt KID metadata pt = some (ct, client') ↔
    ∃ base_key, ∃ CTR : BitVec 64, client KID = some (.encryption base_key CTR.toNat) ∧
      Rfc9605.encrypt (fun KID => some (derive_key_salt suite KID base_key)) CTR KID metadata pt = some ct ∧
      client' = Function.update client KID (some (.encryption base_key (CTR.toNat + 1))) := by
  have update (x) : (fun k => if k = KID then x else client k) = Function.update client KID x := by
    funext k; simp [Function.update_apply]
  simp only [Client.encrypt, update]
  constructor
  · intro h
    rcases e : client KID with _ | ⟨base_key, next⟩ | _ <;> simp [e, Option.bind_eq_some_iff] at h
    obtain ⟨⟨lt, h⟩, rfl⟩ := h
    exact ⟨_, .ofNatLT next lt, rfl, h, rfl⟩
  · rintro ⟨base_key, CTR, e, h, rfl⟩
    simp [e, CTR.isLt, h]

theorem decrypt_encrypt [suite.AEAD.Correct] {base_key next} (hS : client KID = some (.encryption base_key next))
    (hR : receiver KID = some (.decryption base_key)) (h : client.encrypt KID metadata pt = some (ct, client')) :
    receiver.decrypt metadata ct = some pt := by
  obtain ⟨_, CTR, e, h, -⟩ := encrypt_eq_some.1 h
  cases hS.symm.trans e
  unfold Client.decrypt
  refine Rfc9605.decrypt_encrypt (CTR := CTR) (KID := KID) ?_
  simpa [Rfc9605.encrypt, hR] using h

/-- Only a key that is marked for decryption decrypts. -/
theorem decrypt_some (h : receiver.decrypt metadata ct = some pt) :
    ∃ KID rest base_key, parse_ciphertext ct = some (KID, rest) ∧ receiver KID = some (.decryption base_key) := by
  simp only [Client.decrypt, Rfc9605.decrypt, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨⟨KID, rest⟩, e, _, ⟨_ | base_key, e', h⟩, -⟩ := h
  · cases h
  · exact ⟨KID, rest, base_key, e, e'⟩

/-- The ciphertexts for a sequence of requests. A request that is refused leaves the client as it was. -/
def encryptAll (client : Client suite) : List (BitVec 64 × Bytes × Bytes) → List Bytes
  | [] => []
  | (KID, metadata, pt) :: rest =>
    match client.encrypt KID metadata pt with
    | some (ct, client) => ct :: encryptAll client rest
    | none => encryptAll client rest

/-- No combination of KID and CTR is used twice. -/
theorem no_reuse (requests) :
    ((client.encryptAll requests).map fun ct => (parse_ciphertext ct).map fun (KID, CTR, _) => (KID, CTR)).Nodup := by
  suffices _ ∧ ∀ ct ∈ client.encryptAll requests, ∃ KID CTR rest base_key next,
      ct = encode_sframe_header CTR KID ++ rest ∧ client KID = some (.encryption base_key next) ∧ next ≤ CTR.toNat from
    this.1
  fun_induction encryptAll client requests with
  | case1 => simp
  | case3 _ _ _ _ _ _ ih => exact ih
  | case2 client KID _ _ _ ct _ h ih =>
    obtain ⟨base_key, CTR, e, h', rfl⟩ := encrypt_eq_some.1 h
    obtain ⟨c, rfl⟩ := encrypt_some h'
    refine ⟨List.nodup_cons.2 ⟨fun mem => ?_, ih.1⟩, List.forall_mem_cons.2 ⟨⟨_, _, _, _, _, rfl, e, le_rfl⟩, ?_⟩⟩
    · obtain ⟨_, mem, same⟩ := List.mem_map.1 mem
      obtain ⟨_, _, _, _, _, rfl, e', le⟩ := ih.2 _ mem
      simp only [parse_encode, Option.map_some, Option.some.injEq, Prod.mk.injEq] at same
      obtain ⟨rfl, rfl⟩ := same
      simp at e'; omega
    · intro _ mem
      obtain ⟨k, _, _, _, _, rfl, e', le⟩ := ih.2 _ mem
      by_cases same : k = KID
      · subst same
        simp at e'
        exact ⟨_, _, _, _, _, rfl, e, by omega⟩
      · exact ⟨_, _, _, _, _, rfl, by simpa [same] using e', le⟩

end Client

/-! ## Cipher suites -/

theorem AEAD.correct_ofRfc5116 (X : Rfc5116.AEAD) (Nn Nt h) [X.Correct] (exact : X.Exact) :
    (AEAD.ofRfc5116 X Nn Nt h).Correct := ⟨fun {key nonce aad ct pt} => by
  simp only [Option.map_map, Option.map_eq_some_iff]
  refine ⟨fun e => ?_, fun ⟨_, e, e'⟩ => e' ▸ X.tryDecrypt_tryEncrypt _ _ _ _ e⟩
  unfold Rfc5116.AEAD.tryDecrypt at e
  split at e
  · obtain ⟨h, rfl⟩ := exact _ _ _ _ _ _ e
    exact ⟨_, dif_yes h .., rfl⟩
  · cases e⟩

theorem table1 : ([AES_128_CTR_HMAC_SHA256_80, AES_128_CTR_HMAC_SHA256_64, AES_128_CTR_HMAC_SHA256_32,
    AES_128_GCM_SHA256_128, AES_256_GCM_SHA512_128].map fun s => (s.Nh, s.AEAD.Nk, s.AEAD.Nn, s.AEAD.Nt, 8 * s.AEAD.Nt)) =
    [(32, 48, 12, 10, 80), (32, 48, 12, 8, 64), (32, 48, 12, 4, 32), (32, 16, 12, 16, 128), (64, 32, 12, 16, 128)] := rfl

theorem registry_correct {value} (h : registry value = some suite) :
    suite.cipher_suite = value ∧ suite.AEAD.Correct ∧ suite.AEAD.Nt ≤ 16 := by
  refine ⟨by simpa using List.find?_some h, ?_⟩
  have := List.mem_of_find?_eq_some h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at this
  rcases this with rfl | rfl | rfl | rfl | rfl <;> refine ⟨?_, by decide⟩
  iterate 3 exact ⟨Compound.Decrypt_eq_some ..⟩
  · exact AEAD.correct_ofRfc5116 _ _ _ (fun _ => rfl) (Rfc5116.registry_correct (id := 1) rfl).2
  · exact AEAD.correct_ofRfc5116 _ _ _ (fun _ => rfl) (Rfc5116.registry_correct (id := 2) rfl).2

/-- The output of `MLS.base_key` is a `BaseKey`. -/
theorem MLS.base_key_fits {value} (h : registry value = some suite) : suite.Hash.B + suite.AEAD.Nk < suite.Hash.max := by
  have := List.mem_of_find?_eq_some h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at this
  rcases this with rfl | rfl | rfl | rfl | rfl <;> decide

/-! ## Rates -/

def attacker_success_rate (attempts_per_second : ℚ) (Nt : ℕ) : ℚ := attempts_per_second / 2 ^ (8 * Nt)

theorem forgery_rate : attacker_success_rate (2 ^ 20) 4 = 1 / 2 ^ 12 := by norm_num [attacker_success_rate]

theorem overhead_le {value} (hs : registry value = some suite) (hK : KID.toNat < 2 ^ 16) (hC : CTR.toNat < 2 ^ 24)
    (h : encrypt key_store CTR KID metadata pt = some ct) : ct.length ≤ pt.length + 22 := by
  have le (x : BitVec 64) (n) (h : x.toNat < 2 ^ (8 * n)) : (compact x).2.2.length ≤ n := by
    unfold compact
    split
    · simp
    · next large => exact Vector.length_toList.trans_le ((minimum_isLeast x fun e => large (by rw [e]; decide)).2 h)
  have := le KID 2 hK; have := le CTR 3 hC; have := (registry_correct hs).2.2
  rw [length_encrypt h]; omega

def OverheadKbps (CTR KID TAG : ℕ) (CTPerSecond : ℚ) : ℚ := (1 + CTR + KID + TAG) * 8 * CTPerSecond / 1024

/-- `printed` is `x` to one decimal place. -/
def Rounds (x printed : ℚ) : Prop := |x - printed| ≤ 1 / 20

/-- The rows of Tables 4 to 6 and the total of Table 7: ciphertexts per second, base rate, overhead and percentage. -/
theorem tables : ∀ r ∈ ([(25 / 3, 8, 1.4, 17.9), (50, 32, 8.6, 26.9), (100, 128, 17.2, 13.4),
    (7.5, 45, 1.3, 2.9), (15, 200, 2.6, 1.3), (30, 400, 5.2, 1.3), (30, 1500, 5.2, 0.3), (60, 7200, 10.3, 0.1),
    (30, 200, 5.2, 2.6), (60, 400, 10.3, 2.6), (180, 1500, 30.9, 2.1), (780, 7200, 134.1, 1.9),
    (25 / 3 + 7.5 + 50 + 30, 8 + 45 + 32 + 1500, 16.5, 1.0)] : List (ℚ × ℚ × ℚ × ℚ)),
    Rounds (OverheadKbps 3 2 16 r.1) r.2.2.1 ∧ Rounds (100 * OverheadKbps 3 2 16 r.1 / r.2.1) r.2.2.2 := by
  simp only [List.forall_mem_cons, Rounds, OverheadKbps, abs_le]
  norm_num

/-- Two rates in Table 7 are whole numbers. -/
theorem table7 : |OverheadKbps 3 2 16 50 - 9| ≤ 1 / 2 ∧ |OverheadKbps 3 2 16 30 - 5| ≤ 1 / 2 := by
  norm_num [OverheadKbps, abs_le]

end Standards.Rfc9605
