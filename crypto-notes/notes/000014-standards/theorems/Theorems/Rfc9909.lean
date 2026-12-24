import Standards.Rfc9909
import Theorems.Fips205
import Theorems.Pkix

/-! What RFC 9909 asserts. -/
namespace Standards.Rfc9909
open X690 Pkix KeyFormat
open Fips205 hiding PublicKey

/-- 7. -/
theorem privateKey_eq_some [ParameterSet] (X : Bytes) (SK : Fips205.PrivateKey) :
    privateKey X = some SK ↔ X = SK.bytes := by
  constructor
  · unfold privateKey; split <;> rintro ⟨⟩
    apply List.ext_getElem (by simp [*]); intro i _ _
    simp [PrivateKey.bytes, Vector.getElem_append]; grind
  · rintro rfl
    rw [privateKey, dif_yes (by simp)]
    obtain ⟨a, b, c, d⟩ := SK
    dsimp only; congr <;> ext1 i hi <;> simp [PrivateKey.bytes, Vector.getElem_append] <;> grind

instance : LawfulFormat Algorithm where
  mem_set a := by rcases a with c | c <;> cases c <;> simp [KeyFormat.set, Combination.all]
  id_inj a b := by
    have : (KeyFormat.set.map fun a : Algorithm => (pk a).id).Nodup := by decide +kernel
    have mem (a : Algorithm) : a ∈ KeyFormat.set := by
      rcases a with c | c <;> cases c <;> simp [KeyFormat.set, Combination.all]
    exact List.inj_on_of_nodup_map this (mem a) (mem b)
  read_eq_some a X SK := (@privateKey_eq_some a.parameters X SK).trans (by simp [write, eq_comm])

theorem publicKey_eq_some (X : Bytes) (P : PublicKey Algorithm) :
    decode X >>= SubjectPublicKeyInfo.publicKey Algorithm = some P ↔ encode P.subjectPublicKeyInfo = some X :=
  decode_publicKey_iff X P

theorem keyPackage_eq_some (X : Bytes) (K : KeyPackage Algorithm) :
    decode X >>= OneAsymmetricKey.keyPackage Algorithm = some K ↔ K.oneAsymmetricKey >>= encode = some X :=
  decode_keyPackage_iff X K

/-- 7: the consistent packages hold a generated key and, if any, its public key. -/
theorem consistent_iff (K : KeyPackage Algorithm) : let _ := K.algorithm.parameters
    consistent K ↔ ∃ x y z, K.privateKey = (slh_keygen_internal x y z).1 ∧
      ∀ pk ∈ K.publicKey, pk = (slh_keygen_internal x y z).2.bytes := by
  let _ := K.algorithm.parameters
  have inj {a b : Fips205.PrivateKey} (h : a.bytes.toList = b.bytes.toList) : a = b :=
    Option.some.inj (((privateKey_eq_some _ a).2 rfl).symm.trans ((privateKey_eq_some _ b).2 h))
  simp only [consistent, Option.any_eq_true, PrivateKeyCheck_eq_some, Option.all_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨SK, ⟨e, h⟩, pk⟩
    exact ⟨_, _, _, (inj e).trans h, fun p hp => (pk p hp).trans (congrArg (·.PK.bytes) h)⟩
  · rintro ⟨x, y, z, e, pk⟩
    exact ⟨(slh_keygen_internal x y z).1, ⟨e ▸ rfl, rfl⟩, pk⟩

/-- 6: the rule says that the bits are among those of the object. -/
theorem keyUsage_iff (a : Algorithm) (cA : Bool) (u : KeyUsage) :
    keyUsage cA u ↔ u.hasOnly (pk a).keyUsage ∧ u.conforms cA := by
  revert u; rw [KeyUsage.forall]; simp only [pk, Algorithm.pk]; decide +revert +kernel

theorem table1 : ∀ mode ∈ [Algorithm.pure, .hash], Combination.all.map (fun c => let _ := (mode c).parameters;
      [(1 + k * (1 + a) + h + d * len) * n, size (mode c), 4 * n]) =
    [[7856, 32, 64], [17088, 32, 64], [16224, 48, 96], [35664, 48, 96], [29792, 64, 128], [49856, 64, 128],
     [7856, 32, 64], [17088, 32, 64], [16224, 48, 96], [35664, 48, 96], [29792, 64, 128], [49856, 64, 128]] := by
  decide +kernel

/-- 9. -/
theorem preHash_length (c : Combination) (M : Bytes) (h) : let n := (Algorithm.hash c).parameters.n
    (c.preHash.switch M h).2.length = if n = 24 then 64 else 2 * n := by
  cases c <;> simp only [Combination.preHash, PreHash.switch, Vector.length_toList] <;> decide

private theorem takes_iff {s : Rfc8017.AlgorithmIdentifier} {a : Algorithm} :
    takes SignatureAlgorithms s (absent (pk a).id) ↔ s = absent (pk a).id := by
  rw [takes, decide_eq_true_eq]
  simp only [SignatureAlgorithms, Algorithm.sa, List.mem_map]
  exact ⟨by rintro ⟨_, ⟨b, -, rfl⟩, rfl, _, h, e⟩; simp at h; rw [e, h]; rfl,
    fun e => ⟨_, ⟨a, LawfulFormat.mem_set a, rfl⟩, e, _, .head _, rfl⟩⟩

private theorem raw [ParameterSet] {a : Algorithm} {x y z M variant SIG}
    (h : a.sign M (slh_keygen_internal x y z).1 variant = some SIG) : a.verify M SIG (slh_keygen_internal x y z).2 := by
  cases a <;> simp only [Algorithm.sign, Algorithm.verify] at h ⊢ <;> repeat' split at h
  all_goals first | cases h | skip
  · rw [dif_yes ‹_›]; exact slh_verify_slh_sign (rfl : slh_keygen (some x) (some y) (some z) = _) h
  · rw [dif_yes ‹_›, dif_yes ‹_›]; exact hash_slh_verify_hash_slh_sign (rfl : slh_keygen (some x) (some y) (some z) = _) h

/-- 4: what is accepted in each mode. -/
theorem Algorithm.of_verify [ParameterSet] {c M SIG PK} :
    ((pure c).verify M SIG PK → ∃ h, slh_verify M SIG [] PK h) ∧
    ((hash c).verify M SIG PK → ∃ h h', hash_slh_verify M SIG [] c.preHash PK h h') := by
  constructor <;> intro h <;> simp only [verify] at h <;> repeat' split at h
  all_goals first | cases h | skip
  · exact ⟨_, h⟩
  · exact ⟨_, _, h⟩

/-- 4: a signature is accepted under the public key. -/
theorem verify_sign {a : Algorithm} {x y z attributes publicKey toBeSigned variant S}
    (h : sign ⟨a, (@slh_keygen_internal a.parameters x y z).1, attributes, publicKey⟩ toBeSigned variant = some S) :
    verify ⟨a, @PublicKey.bytes a.parameters (@slh_keygen_internal a.parameters x y z).2⟩ S := by
  simp only [sign, bind, pure, Option.bind_eq_some_iff, Option.some.injEq] at h
  obtain ⟨M, hM, SIG, h, rfl⟩ := h
  obtain ⟨σ, hσ, e⟩ := octets_div SIG
  have key := (@PublicKeyCheck_eq_some a.parameters _ (@slh_keygen_internal a.parameters x y z).2).2 rfl
  have := @raw a.parameters _ _ _ _ _ _ _ h
  generalize @slh_keygen_internal a.parameters x y z = pair at *
  simp only [verify, PublicKey.subjectPublicKeyInfo, KeyPackage.identifier, takes_iff, hM, hσ, e, key, this]
  rfl

/-- 4: what is accepted. -/
theorem of_verify {P S} (h : verify P S) : let _ := P.algorithm.parameters
    ∃ M SIG PK, S.toBeSigned.encode = some M ∧ S.signature = bitsOfBytesMsb SIG ∧ PublicKeyCheck P.key = some PK ∧
      P.algorithm.verify M SIG PK := by
  simp only [verify] at h
  repeat' split at h
  all_goals first | cases h | skip
  exact ⟨_, _, _, ‹_›, (octets_eq_some.1 ‹_›).symm, ‹_›, h⟩

/-- 8: a key signs under its own identifier only, so that the two modes stay apart. -/
theorem verify_takes {P S} (h : verify P S) : S.algorithmIdentifier = P.subjectPublicKeyInfo.algorithm := by
  by_contra t
  simp [verify, PublicKey.subjectPublicKeyInfo, takes_iff] at h t
  simp [t] at h

end Standards.Rfc9909
