import Theorems.Rfc9605
import Theorems.Rfc9605Second

/-! The two texts of RFC 9605 agree. -/
namespace Standards.Rfc9605Second.Agree
open Rfc9605 (CipherSuite Stored encode_big_endian)

theorem encode_big_endian (x n h) : encode_big_endian x n h = bytesBE (.ofNat (8 * n) x) := by
  rw [Rfc9605.encode_big_endian, BitVec.ofNatLT_eq_ofNat]

/-! ## 4.3 SFrame header -/

theorem compact (x : BitVec 64) : Rfc9605.compact x =
    ((Compact.of x).half.extractLsb' 3 1, (Compact.of x).half.extractLsb' 0 3, (Compact.of x).appended) := by
  have fields : ∀ (a : BitVec 1) (k : BitVec 3), (a ++ k).extractLsb' 3 1 = a ∧ (a ++ k).extractLsb' 0 3 = k := by decide
  unfold Rfc9605.compact Compact.of
  by_cases h : x.toNat < 8
  · simp only [h, show x.toNat ≤ 7 by omega, ↓reduceDIte, Compact.half, fields]; rfl
  · simp only [h, show ¬x.toNat ≤ 7 by omega, ↓reduceDIte, Compact.half, fields, encode_big_endian, BitVec.ofNat_toNat]
    rfl

theorem minimum {x : BitVec 64} (h : 8 ≤ x.toNat) : Rfc9605.minimum x = (Compact.of x).appended.length := by
  simp [Compact.of, show ¬x.toNat < 8 by omega, Compact.appended, Rfc9605.minimum]

theorem header (KID CTR : BitVec 64) : Rfc9605.encode_sframe_header CTR KID = (Header.of KID CTR).bytes := by
  have join : ∀ a b : BitVec 4,
    a.extractLsb' 3 1 ++ a.extractLsb' 0 3 ++ b.extractLsb' 3 1 ++ b.extractLsb' 0 3 = a ++ b := by decide
  simp only [Rfc9605.encode_sframe_header, compact, join]; rfl

theorem read (half : BitVec 4) (X : Bytes) : Rfc9605.parse_compact (half.extractLsb' 3 1) (half.extractLsb' 0 3) X =
    (Compact.read half X).map fun (c, rest) => (c.value, rest) := by
  have : ∀ h : BitVec 4, (h.extractLsb' 3 1 = 0 ↔ (!h.msb) = true) ∧ h.extractLsb' 0 3 = h.setWidth 3 := by decide
  simp only [Rfc9605.parse_compact, Compact.read, this]
  split
  · simp [Compact.value, ← BitVec.ofNat_toNat]
  · split <;> rename_i h
    · erw [dif_yes h]; simp [Compact.value]
    · erw [dif_no h]; rfl

theorem split (X : Bytes) : Rfc9605.parse_ciphertext X =
    (split X).map fun (H, rest) => (H.KID.value, H.CTR.value, H.bytes, rest) := by
  have fields : ∀ c : Byte, c.extractLsb' 7 1 = (c.extractLsb' 4 4).extractLsb' 3 1 ∧
    c.extractLsb' 4 3 = (c.extractLsb' 4 4).extractLsb' 0 3 ∧ c.extractLsb' 3 1 = (c.extractLsb' 0 4).extractLsb' 3 1 ∧
    c.extractLsb' 0 3 = (c.extractLsb' 0 4).extractLsb' 0 3 := by decide
  have join : ∀ c : Byte, c.extractLsb' 4 4 ++ c.extractLsb' 0 4 = c := by decide
  rcases X with _ | ⟨c, X⟩
  · rfl
  simp only [Rfc9605.parse_ciphertext, Rfc9605Second.split]
  rw [(fields c).1, (fields c).2.1, (fields c).2.2.1, (fields c).2.2.2]
  simp only [read]
  rcases e : Compact.read _ X with _ | ⟨K, Y⟩
  · rfl
  rcases e' : Compact.read (c.extractLsb' 0 4) Y with _ | ⟨C, Z⟩
  · simp [e']
  obtain ⟨hK, rfl⟩ := Compact.read_eq_some.1 e
  obtain ⟨hC, rfl⟩ := Compact.read_eq_some.1 e'
  simp [e', Header.bytes, ← hK, ← hC, join, ← Nat.add_assoc, List.take_append, List.take_of_length_le]

/-! ## 4.4 Encryption schema -/

/-- The first text has the lengths in the structure. -/
abbrev aead {Nk Nn Nt} (A : AEAD Nk Nn Nt) : Rfc9605.AEAD := ⟨Nk, Nn, Nt, A.Encrypt, A.Decrypt⟩

abbrev suite (S : Suite) : CipherSuite := ⟨S.value, S.Hash, aead S.AEAD, S.sizes⟩

theorem suite_bijective : suite.Bijective :=
  Function.bijective_iff_has_inverse.2
    ⟨fun s => ⟨s.cipher_suite, s.Hash, ⟨s.AEAD.Encrypt, s.AEAD.Decrypt⟩, s.sizes⟩, fun _ => rfl, fun _ => rfl⟩

variable {S : Suite}

theorem derive_key_salt (base_key : BaseKey S) (KID : BitVec 64) :
    Rfc9605.derive_key_salt (suite S) KID base_key = (sframe_key base_key KID, sframe_salt base_key KID) := by
  have : (bytesBE (n := 10) (KID ++ S.value)).toList = (bytesBE (n := 8) KID).toList ++ bytesBE (n := 2) S.value :=
    bitsOfBytesMsb_inj (by
      simp only [bitsOfBytesMsb_append, bitsOfBytesMsb_bytesBE]; exact (congrArg _ (bitsMsb_append ..)).trans Vector.toList_append)
  simp only [Rfc9605.derive_key_salt, sframe_key, sframe_salt, derive, label, this, List.append_assoc]; rfl

theorem nonce (salt : Vector Byte S.Nn) (CTR : BitVec 64) (h) :
    salt ^^^ Rfc9605.encode_big_endian CTR.toNat S.Nn h = nonce salt CTR := by
  rw [nonce_eq, encode_big_endian, BitVec.ofNat_toNat]

/-- The store of the first text holds what is derived from the base key. -/
theorem encrypt {store : Rfc9605.KeyStore (suite S)} {base_key : BaseKey S} {KID}
    (h : store KID = Rfc9605.derive_key_salt (suite S) KID base_key) (CTR metadata plaintext) :
    Rfc9605.encrypt store CTR KID metadata plaintext = encrypt base_key KID CTR metadata plaintext := by
  simp only [Rfc9605.encrypt, h, derive_key_salt, header, nonce, Rfc9605Second.encrypt, keyed, Header.of,
    Compact.value_of, Option.bind_eq_bind, Option.bind_some]
  cases S.AEAD.Encrypt .. <;> rfl

def stored : Entry S → Stored (suite S)
  | .sending base_key next => .encryption base_key next
  | .receiving base_key => .decryption base_key

def client (c : Client S) : Rfc9605.Client (suite S) := fun KID => (c KID).map stored

/-- The first text has any natural number for the next CTR. -/
theorem exists_client (c : Rfc9605.Client (suite S)) :
    (∃ c', client c' = c) ↔ ∀ KID b next, c KID = some (.encryption b next) → next ≤ 2 ^ 64 := by
  refine ⟨?_, fun h => ⟨fun KID => (c KID).map fun | .encryption b n => .sending b (.ofNat _ n) | .decryption b => .receiving b,
    funext fun KID => ?_⟩⟩
  · rintro ⟨c, rfl⟩ KID b next e
    obtain ⟨⟨_, n⟩ | _, -, ⟨⟩⟩ := Option.map_eq_some_iff.1 e
    omega
  · dsimp only [client]
    rcases e : c KID with _ | ⟨b, n⟩ | b
    · rfl
    · exact congrArg (some <| Stored.encryption b ·) (Nat.mod_eq_of_lt (Nat.lt_succ_of_le (h _ _ _ e)))
    · rfl

theorem send (c : Client S) (KID metadata plaintext) : (client c).encrypt KID metadata plaintext =
    (c.send KID metadata plaintext).toOption.map fun (X, c) => (X, client c) := by
  simp only [Rfc9605.Client.encrypt, Client.send, client]
  rcases c KID with _ | ⟨b, n⟩ | b <;> try rfl
  simp only [Option.map_some, stored, Option.bind_eq_bind, Option.bind_some]
  split <;> [rw [encrypt (base_key := b) rfl]; rfl]
  cases Rfc9605Second.encrypt .. <;> [rfl; skip]
  simp only [Option.bind_some, Except.toOption, Option.map_some, Option.pure_def]
  congr 2; ext1 k; simp only [client, Client.set]; split <;> rfl

/-- The first text accepts headers that are not minimal, and has one value for all failures. -/
theorem decrypt (c : Client S) (metadata X) : (client c).decrypt metadata X = (c.decrypt false metadata X).toOption := by
  simp only [Rfc9605.Client.decrypt, Rfc9605.decrypt, split, Client.decrypt, client]
  rcases Rfc9605Second.split X with _ | ⟨H, ct⟩ <;> [rfl; skip]
  simp only [Option.map_some, Option.bind_eq_bind, Option.bind_some]
  rcases c H.KID.value with _ | ⟨b, n⟩ | b <;> try rfl
  simp only [Option.map_some, stored, Option.bind_some, derive_key_salt, nonce, keyed]
  cases S.AEAD.Decrypt .. <;> rfl

/-! ## 4.5 Cipher suites -/

theorem ofRfc5116 (X h) : Rfc9605.AEAD.ofRfc5116 X 12 16 h = aead (.ofRfc5116 X h) := rfl

section
open Rfc9605.Compound Sp80038a
variable (P : Compound) (nonce : Vector Byte 12)

theorem counterBlocks {l h} (hl : l ≤ 128 * 2 ^ 32) (j hj) :
    ((counterBlocks (nonce ++ bytesBE (n := 4) 0) l h)[j]'hj).toList = bitsOfBytesMsb (counterBlock nonce j) := by
  have := counterBlocks_eq nonce h hl (j + 1) (by omega)
  rw [counterBlock, bitsOfBytesMsb_bytesBE, ← bitsMsb_natOfBitsMsb (Rfc9605.Compound.counterBlocks ..)[j]]
  exact congrArg (fun x => (bitsMsb (.ofNat 128 x)).toList) this

theorem AES_CTR {Nka} (AES : _ → Vector Byte Nka → _) (key X h) :
    AES_CTR.Encrypt AES key (nonce ++ bytesBE (n := 4) 0) X h = CTR_mode (AES · key) nonce X ∧
    AES_CTR.Decrypt AES key (nonce ++ bytesBE (n := 4) 0) X h = CTR_mode (AES · key) nonce X := by
  refine (and_iff_left_of_imp fun e => e).2 (Vector.toList_inj.1 (bitsOfBytesMsb_inj ?_))
  simp only [AES_CTR.Encrypt]
  split
  · rw [bitsOfBytesMsb_bytesOfBitsMsb, CTR_mode_eq _ _ _ _ _ (counterBlocks nonce (by simp at *; omega))]; rfl
  · obtain rfl : X = [] := by simp_all
    simp [Vector.toList_eq_nil_iff.2 rfl]

theorem derive_subkeys (key) : derive_subkeys P.Hash key = (P.enc_key key, P.auth_key key) := by
  ext i hi <;> simp [Rfc9605.Compound.derive_subkeys, Compound.enc_key, Compound.auth_key]

/-- The first text checks the bounds on `Nt` with the lengths. -/
theorem takes (a c : ℕ) : AES_CTR.Length c ∧ TagLengths P.Hash P.Nt a c ↔ P.Takes a c := by
  have := P.sizes
  simp only [AES_CTR.Length, TagLengths, Compound.Takes]; omega

theorem tag (key aad ct h h') : compute_tag P.Hash P.Nt key nonce aad ct h = P.tag key nonce aad ct h' := by
  have (x y z : BitVec 64) : bytesBE (n := 24) (x ++ y ++ z) = bytesBE (n := 8) x ++ bytesBE (n := 8) y ++ bytesBE (n := 8) z :=
    Vector.toList_inj.1 (bitsOfBytesMsb_inj (by
      simp only [Vector.toList_append, bitsOfBytesMsb_append, bitsOfBytesMsb_bytesBE]
      simp only [← Vector.toList_append, ← bitsMsb_append]))
  simp only [compute_tag, Compound.tag, this, truncate, Rfc9605.encode_big_endian]

theorem compound : toAEAD (fun block key => P.AES key block) P.Hash P.Nt = aead P.AEAD := by
  have enc (key nonce aad pt) :
      Encrypt (fun block key => P.AES key block) P.Hash P.Nt key nonce aad pt = P.AEAD.Encrypt key nonce aad pt := by
    simp only [Encrypt, Compound.AEAD, takes, derive_subkeys]
    split <;> [skip; rfl]
    simp only [(AES_CTR ..).1]; rw [tag]
  refine congrArg₂ (Rfc9605.AEAD.mk _ _ _) ?_ ?_ <;> funext key nonce aad X
  · exact enc ..
  · exact Option.ext fun pt => by rw [Decrypt_eq_some, P.Decrypt_eq_some, enc]

end

theorem table1 :
    Rfc9605.AES_128_CTR_HMAC_SHA256_80 = suite AES_128_CTR_HMAC_SHA256_80 ∧
    Rfc9605.AES_128_CTR_HMAC_SHA256_64 = suite AES_128_CTR_HMAC_SHA256_64 ∧
    Rfc9605.AES_128_CTR_HMAC_SHA256_32 = suite AES_128_CTR_HMAC_SHA256_32 ∧
    Rfc9605.AES_128_GCM_SHA256_128 = suite AES_128_GCM_SHA256_128 ∧
    Rfc9605.AES_256_GCM_SHA512_128 = suite AES_256_GCM_SHA512_128 := by
  have mk {v H A A' h h'} (e : A = A') : CipherSuite.mk v H A h = .mk v H A' h' := by subst e; rfl
  exact ⟨mk (compound (AES_128_CTR_HMAC_SHA256 10)), mk (compound (AES_128_CTR_HMAC_SHA256 8)),
    mk (compound (AES_128_CTR_HMAC_SHA256 4)), rfl, rfl⟩

theorem registry (value) : Rfc9605.registry value = (registry value).map suite := by
  simp only [Rfc9605.registry, table1]
  exact List.find?_map (f := suite) (l := [_, _, _, _, _])

/-! ## 5 Key management, 7.5, appendix B -/

theorem ratchet (base_key : BaseKey S) : Rfc9605.ratchet (suite := suite S) base_key = ratchet base_key := rfl

theorem senderKID (R generation step h) :
    Rfc9605.SenderKeys.KID R generation step h = senderKID R (.ofNatLT generation h.2) step h.1 :=
  BitVec.eq_of_toNat_eq (by rw [toNat_senderKID]; rfl)

theorem mlsBaseKey (C secret) :
    Rfc9605.MLS.base_key (suite S) C secret = mlsBaseKey S C secret := rfl

/-- The first text keeps a list. -/
def epochs (E : ℕ) (l : Rfc9605.MLS.Epochs (suite S)) : Epochs E (ℕ × BaseKey S) :=
  fun low => l.find? (BitVec.ofNat E ·.1 = low)

theorem introduce (E l epoch base_key) :
    epochs (S := S) E (l.introduce E epoch base_key) = (epochs E l).introduce epoch (epoch, base_key) := by
  funext low
  simp only [epochs, Rfc9605.MLS.Epochs.introduce, Epochs.introduce, List.find?_cons, List.find?_filter]
  by_cases h : low = .ofNat E epoch
  · simp [h]
  · simp only [h, Ne.symm h, decide_false, ↓reduceIte]
    congr 1; funext x
    by_cases e : .ofNat E x.1 = low <;> simp [e]
    simpa [← e, BitVec.toNat_eq, Nat.one_shiftLeft] using h

theorem select (E l KID) : l.select E KID = (epochs (S := S) E l).find KID := by
  simp [epochs, Rfc9605.MLS.Epochs.select, Epochs.find, BitVec.toNat_eq, Nat.one_shiftLeft]

theorem indexBits (group_size) : Rfc9605.MLS.S group_size = indexBits group_size :=
  (Rfc9605.MLS.S_isLeast _).unique (isLeast_indexBits _)

theorem mlsKID (S E context index epoch h) : Rfc9605.MLS.KID S E context index epoch h =
    mlsKID S E (.ofNatLT context h.2.1) (.ofNatLT index h.2.2) epoch h.1 :=
  BitVec.eq_of_toNat_eq (by rw [toNat_mlsKID]; rfl)

theorem attacker_success_rate : @Rfc9605.attacker_success_rate = @attacker_success_rate := rfl

theorem OverheadKbps : @Rfc9605.OverheadKbps = @OverheadKbps := rfl

end Standards.Rfc9605Second.Agree
