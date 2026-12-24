import Standards.Rfc8017.Kernel
import Standards.Rfc8017.Lemmas
import Theorems.Rfc8017.Keys
import Theorems.Rfc8017.Signature

/-! Each scheme succeeds on the inputs that the text allows, and its second operation undoes or accepts the
result of the first. -/
namespace Standards.Rfc8017
variable {Hash : Hash} {MGF : MGF} {P : PublicKey} {K : PrivateKey} {M L : Bytes} {sLen : ℕ} {id : X690.OID}

/-- `MGF` takes all seeds and masks of up to `k` octets. -/
def MGF.Takes (MGF : Rfc8017.MGF) (k : ℕ) : Prop := ∀ X n, X.length ≤ k → n ≤ k → (MGF X n).isSome

theorem MGF1_takes {k : ℕ} (h : k ≤ 2 ^ 32 ∧ k + 4 < Hash.max) : (MGF1 Hash).Takes k := fun _ _ _ _ =>
  MGF1_isSome.2 ⟨by have := Nat.mul_le_mul_left (2 ^ 32) Hash.sizes.1; omega, by omega⟩

theorem RSAES_OAEP_correct (h : KeyPair P K) (hMGF : MGF.Takes (k P.n)) (hL : L.length < Hash.max)
    (hM : M.length + 2 * Hash.L + 2 ≤ k P.n) (seed) : ∃ C, RSAES_OAEP_ENCRYPT Hash MGF P M L (some seed) = some C ∧
      RSAES_OAEP_DECRYPT Hash MGF K C L = some M := by
  obtain ⟨C, e⟩ := Option.isSome_iff_exists.1 ((RSAES_OAEP_ENCRYPT_isSome hMGF).2 ⟨hL, hM⟩)
  exact ⟨C, e, (RSAES_OAEP_DECRYPT_eq_some h).2 ⟨_, congrArg _ e⟩⟩

theorem RSAES_PKCS1_V1_5_correct (h : KeyPair P K) (hM : M.length + 11 ≤ k P.n) (PS hPS) :
    ∃ C, RSAES_PKCS1_V1_5_ENCRYPT P M (some PS) hPS = some C ∧ RSAES_PKCS1_V1_5_DECRYPT K C = some M := by
  obtain ⟨C, e⟩ := Option.isSome_iff_exists.1 (RSAES_PKCS1_V1_5_ENCRYPT_isSome.2 hM)
  exact ⟨C, e, (RSAES_PKCS1_V1_5_DECRYPT_eq_some h).2 ⟨_, _, congrArg _ e⟩⟩

theorem RSASSA_PSS_correct (h : KeyPair P K) (hMGF : MGF.Takes (k P.n)) (hM : M.length < Hash.max)
    (hn : 8 * Hash.L + 8 * sLen + 9 ≤ modBits P.n - 1) (salt hs) :
    ∃ S, RSASSA_PSS_SIGN Hash MGF sLen K M (some salt) hs = some S ∧ RSASSA_PSS_VERIFY Hash MGF sLen P M S hs := by
  rw [← h.n_eq] at hMGF hn
  obtain ⟨S, e⟩ := Option.isSome_iff_exists.1 ((RSASSA_PSS_SIGN_isSome (h.n_eq ▸ P.n.2)).2
    ((EMSA_PSS_ENCODE_isSome fun X hX => hMGF X _ (by simp [k, ceilDiv]; omega) (by simp [k, ceilDiv]; omega)).2 ⟨hM, hn⟩))
  exact ⟨S, e, (RSASSA_PSS_VERIFY_iff h).2 ⟨_, congrArg _ e⟩⟩

theorem RSASSA_PKCS1_V1_5_correct (h : KeyPair P K) (hM : M.length < Hash.max) {T}
    (hT : X690.encode (DigestInfo.mk ⟨id, some .null⟩ (Hash M hM)) = some T) (hk : T.length + 11 ≤ k P.n) :
    ∃ S, RSASSA_PKCS1_V1_5_SIGN Hash id K M = some S ∧ RSASSA_PKCS1_V1_5_VERIFY Hash id P M S = some true := by
  rw [← h.n_eq] at hk
  obtain ⟨S, e⟩ := Option.isSome_iff_exists.1 ((RSASSA_PKCS1_V1_5_SIGN_isSome (h.n_eq ▸ P.n.2)).2
    (Option.isSome_iff_exists.2 ⟨octets _ _ (by simp; omega), EMSA_PKCS1_v1_5_ENCODE_eq_some.2
      ⟨hM, T, k K.n - T.length - 3, hT, by omega, rfl⟩⟩))
  exact ⟨S, e, (RSASSA_PKCS1_V1_5_VERIFY_iff h).2 (congrArg _ e)⟩

/-- The bounds on the outputs of 7.1.2 and 7.2.2. -/
theorem length_decrypted (h : KeyPair P K) {C} :
    (RSAES_OAEP_DECRYPT Hash MGF K C L = some M → M.length + 2 * Hash.L + 2 ≤ k P.n) ∧
    (RSAES_PKCS1_V1_5_DECRYPT K C = some M → M.length + 11 ≤ k P.n) := by
  simp only [RSAES_OAEP_DECRYPT_eq_some h, RSAES_PKCS1_V1_5_DECRYPT_eq_some h, RSAES_OAEP_ENCRYPT,
    RSAES_PKCS1_V1_5_ENCRYPT, Option.map_eq_some_iff, Option.dite_none_left_eq_some]
  exact ⟨fun ⟨_, _, ⟨_, _, _⟩, _⟩ => by omega, fun ⟨_, _, _, ⟨_, _⟩, _⟩ => by omega⟩

/-- 7.2.1, step 2.a: the length of `PS`. `EMSA_PKCS1_v1_5_ENCODE_eq_some` has the same bound for 9.2. -/
theorem length_PS {PS hPS C} (e : RSAES_PKCS1_V1_5_ENCRYPT P M (some PS) hPS = some C) : 8 ≤ PS.toList.length := by
  have := RSAES_PKCS1_V1_5_ENCRYPT_isSome.1 (Option.isSome_of_eq_some e)
  simp; omega

/-- With a hash function of B.1 and its identifier, only the two errors of 9.2 occur, for the `tLen` of note 1. -/
theorem EMSA_PKCS1_v1_5_ENCODE_isSome {p} (hp : p ∈ prefixes) (hL : Hash.L = p.2.1) {emLen} :
    (EMSA_PKCS1_v1_5_ENCODE Hash p.1 M emLen).isSome ↔ M.length < Hash.max ∧ p.2.2.length + Hash.L + 11 ≤ emLen := by
  have T (h) := encode_prefixes p hp (Hash M h) (by simpa)
  by_cases h : M.length < Hash.max <;> simp [EMSA_PKCS1_v1_5_ENCODE, h, T]

/-- The key of `witness` meets the hypotheses of the four theorems on the schemes, with SHA-256. -/
theorem witness_schemes : let H := Fips180.SHA256.bytes; ∃ P K, KeyPair P K ∧ (MGF1 H).Takes (k P.n) ∧
    54 + 2 * H.L + 2 ≤ k P.n ∧ 8 * H.L + 8 * 32 + 9 ≤ modBits P.n - 1 ∧ 8 + H.L + 32 < H.max ∧
    ∀ M hM, ∃ T, X690.encode (DigestInfo.mk ⟨id_sha256, some .null⟩ (H M hM)) = some T ∧ T.length + 11 ≤ k P.n := by
  obtain ⟨P, -, K, -, h, -, e⟩ := witness
  have : k P.n = 120 := by rw [k, e]; rfl
  refine ⟨P, _, h, MGF1_takes (by rw [this]; decide), by rw [this]; decide, by rw [e]; decide, by decide, fun M hM => ?_⟩
  exact ⟨_, encode_prefixes prefixes[4] (List.getElem_mem _) _ (by simp; rfl), by simp [this, prefixes]⟩

end Standards.Rfc8017
