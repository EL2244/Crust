import Standards.Rfc9180
import Theorems.Basic

/-! Sections 3 to 6: with correct primitives, the sender and the recipient set up the same context, and each message
that is sealed opens. -/
namespace Standards.Rfc9180
open Rfc8017 (OS2IP)
open Rfc8032 (ascii)

theorem OS2IP_I2OSP (n w : ℕ) (h) : OS2IP (I2OSP n w h) = n := by
  simp [I2OSP, Rfc8017.I2OSP, Nat.not_le.2 h, OS2IP, natOfBytesBE_bytesBE]

theorem examples : ([0x01] ++ [0x02, 0x03] ++ [0x04, 0x05, 0x06] : Bytes) = bytesBE (n := 6) 0x010203040506 ∧
    (bytesBE (n := 2) 0xF0F0 ^^^ bytesBE 0x1234) = bytesBE 0xE2C4 := by decide +kernel

/-! ## What the primitives are to do -/

class KEM.Correct (K : KEM) : Prop where
  Decap_Encap {skR pkR r shared_secret enc} : K.pk skR = some pkR → K.Encap pkR r = some (shared_secret, enc) →
    K.Decap enc skR = some shared_secret

class KEM.AuthCorrect (K : KEM) [K.Auth] : Prop where
  AuthDecap_AuthEncap {skR pkR skS pkS r shared_secret enc} : K.pk skR = some pkR → K.pk skS = some pkS →
    AuthEncap pkR skS r = some (shared_secret, enc) → AuthDecap enc skR pkS = some shared_secret

class AEAD.Correct (A : AEAD) : Prop where
  Open_Seal {key nonce aad pt ct} : A.Seal key nonce aad pt = some ct → A.Open key nonce aad ct = some pt

class Group.Correct (G : Group) : Prop where
  DH_comm {skX pkX skY pkY} : G.pk skX = some pkX → G.pk skY = some pkY → G.DH skX pkY = G.DH skY pkX
  Deserialize_Serialize {skX pkX} : G.pk skX = some pkX → G.DeserializePublicKey (G.SerializePublicKey pkX) = some pkX

class DHKEM.Correct (D : DHKEM) : Prop extends D.toGroup.Correct where
  pk_GenerateKeyPair {r skX pkX} : D.GenerateKeyPair r = some (skX, pkX) → D.pk skX = some pkX
  pk_DeriveKeyPair {ikm h skX pkX} : D.DeriveKeyPair ikm h = some (skX, pkX) → D.pk skX = some pkX

/-- The private key passes the check of 7.1.2. -/
def Group.Nonzero (G : Group) (skX : G.PrivateKey) : Prop :=
  (G.DeserializePrivateKey (G.SerializePrivateKey skX)).isSome

/-- A private key computes the same after it is serialized and read back, and keys that pass the check do not fail. -/
class Group.KeysCorrect (G : Group) : Prop where
  same {skX skX'} : G.DeserializePrivateKey (G.SerializePrivateKey skX) = some skX' →
    G.pk skX' = G.pk skX ∧ G.DH skX' = G.DH skX
  again {skXm skX} : G.DeserializePrivateKey skXm = some skX →
    G.DeserializePrivateKey (G.SerializePrivateKey skX) = some skX
  pk_isSome {skX} : G.Nonzero skX → (G.pk skX).isSome
  DH_isSome {skX skY pkY} : G.Nonzero skX → G.Nonzero skY → G.pk skY = some pkY → (G.DH skX pkY).isSome

namespace DHKEM
variable (D : DHKEM)

/-! Each public key input passes through `DH`, and the KEM adds no failure of its own. -/

theorem Encap_isSome (pkR r) : (D.Encap pkR r).isSome ↔
    ∃ skE pkE, D.GenerateKeyPair r = some (skE, pkE) ∧ (D.DH skE pkR).isSome := by
  simp [Encap, Option.isSome_iff_exists, Option.bind_eq_some_iff]

theorem Decap_isSome (enc skR) : (D.Decap enc skR).isSome ↔
    ∃ pkE, D.DeserializePublicKey enc = some pkE ∧ (D.DH skR pkE).isSome ∧ (D.pk skR).isSome := by
  simp [Decap, Option.isSome_iff_exists, Option.bind_eq_some_iff]

theorem AuthEncap_isSome (pkR skS r) : (D.AuthEncap pkR skS r).isSome ↔
    ∃ skE pkE, D.GenerateKeyPair r = some (skE, pkE) ∧ (D.DH skE pkR).isSome ∧ (D.DH skS pkR).isSome ∧
      (D.pk skS).isSome := by
  simp [AuthEncap, Option.isSome_iff_exists, Option.bind_eq_some_iff]

theorem AuthDecap_isSome (enc skR pkS) : (D.AuthDecap enc skR pkS).isSome ↔
    ∃ pkE, D.DeserializePublicKey enc = some pkE ∧ (D.DH skR pkE).isSome ∧ (D.DH skR pkS).isSome ∧
      (D.pk skR).isSome := by
  simp [AuthDecap, Option.isSome_iff_exists, Option.bind_eq_some_iff]

/-- Encapsulation succeeds if the private keys pass the check of 7.1.2. -/
theorem Encap_succeeds [c : D.toGroup.KeysCorrect] {skR pkR r skE pkE} (hR : D.pk skR = some pkR) (nR : D.Nonzero skR)
    (hE : D.GenerateKeyPair r = some (skE, pkE)) (nE : D.Nonzero skE) :
    (D.Encap pkR r).isSome ∧ ∀ skS, D.Nonzero skS → (D.AuthEncap pkR skS r).isSome :=
  ⟨(D.Encap_isSome ..).2 ⟨_, _, hE, c.DH_isSome nE nR hR⟩, fun _ nS =>
    (D.AuthEncap_isSome ..).2 ⟨_, _, hE, c.DH_isSome nE nR hR, c.DH_isSome nS nR hR, c.pk_isSome nS⟩⟩

variable [c : D.Correct]

theorem Decap_Encap : D.toKEM.Correct := ⟨fun {skR pkR r ss enc} (hR : D.pk skR = _) (h : D.Encap pkR r = _) => by
  simp only [Encap, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨⟨skE, pkE⟩, hE, dh, hdh, rfl, rfl⟩ := h
  have hE := c.pk_GenerateKeyPair hE
  simp [Decap, c.Deserialize_Serialize hE, c.DH_comm hR hE, hdh, hR]⟩

theorem AuthDecap_AuthEncap : D.toKEM.AuthCorrect :=
  ⟨fun {skR pkR skS pkS r ss enc} (hR : D.pk skR = _) (hS : D.pk skS = _) (h : D.AuthEncap pkR skS r = _) => by
    simp only [AuthEncap, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.mk.injEq,
      hS] at h
    obtain ⟨⟨skE, pkE⟩, hE, dh, hdh, dh', hdh', _, rfl, rfl, rfl⟩ := h
    have hE := c.pk_GenerateKeyPair hE
    show D.AuthDecap .. = _
    simp [AuthDecap, c.Deserialize_Serialize hE, c.DH_comm hR hE, c.DH_comm hR hS, hdh, hdh', hR]⟩

instance : D.toKEM.Correct := D.Decap_Encap
instance : D.toKEM.AuthCorrect := D.AuthDecap_AuthEncap

end DHKEM

/-! ## The key schedule -/

/-- In the four modes, both inputs appear in the modes with a PSK, and neither in the others. -/
theorem VerifyPSKInputs_iff (psk psk_id : Bytes) :
    (∀ mode ∈ [mode_base, mode_auth], VerifyPSKInputs mode psk psk_id = some () ↔ psk = [] ∧ psk_id = []) ∧
    (∀ mode ∈ [mode_psk, mode_auth_psk], VerifyPSKInputs mode psk psk_id = some () ↔ psk ≠ [] ∧ psk_id ≠ []) := by
  cases psk <;> cases psk_id <;> simp [VerifyPSKInputs, mode_base, mode_psk, mode_auth, mode_auth_psk]

variable {C : Ciphersuite} {ROLE : Role}

theorem KeySchedule_eq_none_iff (mode shared_secret info psk psk_id h) :
    KeySchedule C ROLE mode shared_secret info psk psk_id h = none ↔ VerifyPSKInputs mode psk psk_id = none := by
  unfold KeySchedule; cases VerifyPSKInputs mode psk psk_id <;> simp

/-- The outputs are expanded from the serialized structure, and the sequence number is 0. -/
theorem KeySchedule_serialize {mode shared_secret info psk psk_id h x}
    (e : KeySchedule C ROLE mode shared_secret info psk psk_id h = some x) :
    let context := KeyScheduleContext.serialize (C := C)
      ⟨mode, LabeledExtract C.KDF C.suite_id [] (ascii "psk_id_hash") psk_id,
        LabeledExtract C.KDF C.suite_id [] (ascii "info_hash") info⟩
    let secret := LabeledExtract C.KDF C.suite_id shared_secret (ascii "secret") psk (by have := C.sizes; simp; omega)
    (∃ h, x.key = LabeledExpand C.KDF C.suite_id secret (ascii "key") context _ h) ∧
    (∃ h, x.base_nonce = LabeledExpand C.KDF C.suite_id secret (ascii "base_nonce") context _ h) ∧
    (∃ h, x.exporter_secret = LabeledExpand C.KDF C.suite_id secret (ascii "exp") context _ h) ∧ x.seq = 0 := by
  have := C.sizes
  simp only [KeySchedule, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at e
  obtain ⟨-, -, rfl⟩ := e
  simp [KeyScheduleContext.serialize, -Vector.append_assoc]; omega

/-- The two contexts hold the same values. -/
def Context.Matches (s : ContextS C) (r : ContextR C) : Prop :=
  s.key = r.key ∧ s.base_nonce = r.base_nonce ∧ s.seq = r.seq ∧ s.exporter_secret = r.exporter_secret

theorem KeySchedule_roles {mode shared_secret info psk psk_id h s}
    (e : KeySchedule C .S mode shared_secret info psk psk_id h = some s) :
    ∃ r, KeySchedule C .R mode shared_secret info psk psk_id h = some r ∧ s.Matches r := by
  simp only [KeySchedule, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at e ⊢
  obtain ⟨_, v, rfl⟩ := e
  exact ⟨_, ⟨_, v, rfl⟩, rfl, rfl, rfl, rfl⟩

/-- If the sender's setup succeeds, so does the recipient's on its `enc`, with a context that matches. -/
def Agree (S : SetupS C) (R : Vector Byte C.KEM.Nenc → SetupR C) : Prop :=
  ∀ enc s, S = some (enc, s) → ∃ r, R enc = some r ∧ s.Matches r

section
variable {skR skS : C.KEM.PrivateKey} {pkR pkS : C.KEM.PublicKey} (hR : C.KEM.pk skR = some pkR)
  (hS : C.KEM.pk skS = some pkS) {info psk psk_id : Bytes} {random : C.KEM.EncapRandom}

private theorem agree {E : Option (Vector Byte C.KEM.Nsecret × Vector Byte C.KEM.Nenc)}
    {D : Vector Byte C.KEM.Nenc → Option _} {mode h} (c : ∀ {ss enc}, E = some (ss, enc) → D enc = some ss) :
    Agree (do let (ss, enc) ← E; return (enc, ← KeySchedule C .S mode ss info psk psk_id h))
      (fun enc => do KeySchedule C .R mode (← D enc) info psk psk_id h) := fun enc s e => by
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at e
  obtain ⟨⟨ss, _⟩, hE, _, hs, rfl, rfl⟩ := e
  simpa [c hE] using KeySchedule_roles hs

include hR

theorem SetupBase_agree [c : C.KEM.Correct] (h) :
    Agree (SetupBaseS C pkR info random h) (SetupBaseR C · skR info h) := agree (c.Decap_Encap hR)

theorem SetupPSK_agree [c : C.KEM.Correct] (h) :
    Agree (SetupPSKS C pkR info psk psk_id random h) (SetupPSKR C · skR info psk psk_id h) := agree (c.Decap_Encap hR)

include hS
variable [C.KEM.Auth] [c : C.KEM.AuthCorrect]

theorem SetupAuth_agree (h) : Agree (SetupAuthS C pkR info skS random h) (SetupAuthR C · skR info pkS h) :=
  agree (c.AuthDecap_AuthEncap hR hS)

theorem SetupAuthPSK_agree (h) :
    Agree (SetupAuthPSKS C pkR info psk psk_id skS random h) (SetupAuthPSKR C · skR info psk psk_id pkS h) :=
  agree (c.AuthDecap_AuthEncap hR hS)

end

/-! ## Encryption and decryption -/

theorem ComputeNonce_injective (x : Context C ROLE) : x.ComputeNonce.Injective := fun a b e => by
  have : I2OSP a C.AEAD.Nn = I2OSP b C.AEAD.Nn := by
    ext1 i hi
    have := congrArg (·[i]) e
    simpa [Context.ComputeNonce, getElem_xor_bytes] using this
  exact Fin.ext (by rw [← OS2IP_I2OSP a _ a.2, this, OS2IP_I2OSP])

/-- The sequence number rises by one and nothing else changes. -/
theorem IncrementSeq_eq_some {x y : Context C ROLE} : x.IncrementSeq = some y ↔
    y.seq.val = x.seq + 1 ∧ y.key = x.key ∧ y.base_nonce = x.base_nonce ∧ y.exporter_secret = x.exporter_secret := by
  obtain ⟨_, _, ⟨_, h⟩, _⟩ := y
  simp only [Context.IncrementSeq, Nat.one_shiftLeft, Nat.pow_mul, Nat.reducePow]
  split <;> simp [eq_comm, and_left_comm]; omega

/-- It fails at the greatest number of `Nn` bytes. -/
theorem IncrementSeq_eq_none {x : Context C ROLE} : x.IncrementSeq = none ↔ x.seq.val + 1 = 256 ^ C.AEAD.Nn := by
  have := x.seq.2
  simp only [Context.IncrementSeq, Nat.one_shiftLeft, Nat.pow_mul, Nat.reducePow]
  split <;> simp <;> omega

theorem ContextS.Seal_eq_none {s : ContextS C} {aad pt} : s.Seal aad pt = none ↔
    C.AEAD.Seal s.key (s.ComputeNonce s.seq) aad pt = none ∨ s.seq.val + 1 = 256 ^ C.AEAD.Nn := by
  rw [ContextS.Seal, ← IncrementSeq_eq_none]
  cases C.AEAD.Seal .. <;> cases s.IncrementSeq <;> simp

theorem ContextR.Open_eq_none {r : ContextR C} {aad ct} : r.Open aad ct = none ↔
    C.AEAD.Open r.key (r.ComputeNonce r.seq) aad ct = none ∨ r.seq.val + 1 = 256 ^ C.AEAD.Nn := by
  rw [ContextR.Open, ← IncrementSeq_eq_none]
  cases C.AEAD.Open .. <;> cases r.IncrementSeq <;> simp

/-- The step from one state of the sender's context to the next. -/
def Seals (x y : ContextS C) : Prop := ∃ aad pt ct, x.Seal aad pt = some (ct, y)

/-- No nonce is used twice. -/
theorem nonces_distinct {x y : ContextS C} (h : Relation.TransGen Seals x y) :
    x.ComputeNonce x.seq ≠ y.ComputeNonce y.seq := by
  have step {x y : ContextS C} (h : Seals x y) : x.seq < y.seq ∧ y.base_nonce = x.base_nonce := by
    obtain ⟨_, _, _, h⟩ := h
    simp only [ContextS.Seal, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq,
      Prod.mk.injEq] at h
    obtain ⟨_, -, _, h, -, rfl⟩ := h
    have := IncrementSeq_eq_some.1 h
    exact ⟨by omega, this.2.2.1⟩
  have : x.seq < y.seq ∧ y.base_nonce = x.base_nonce := by
    induction h with
    | single h => exact step h
    | tail _ h ih => exact ⟨ih.1.trans (step h).1, (step h).2.trans ih.2⟩
  intro e
  exact this.1.ne (ComputeNonce_injective x (by rw [e, Context.ComputeNonce, Context.ComputeNonce, this.2]))

variable [c : C.AEAD.Correct]

theorem ContextR.Open_Seal {s s' : ContextS C} {r : ContextR C} (m : s.Matches r) {aad pt ct}
    (h : s.Seal aad pt = some (ct, s')) : ∃ r', r.Open aad ct = some (pt, r') ∧ s'.Matches r' := by
  simp only [ContextS.Seal, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq,
    Prod.mk.injEq] at h
  obtain ⟨_, h, _, hs, rfl, rfl⟩ := h
  obtain ⟨_, _, _, _⟩ := s
  obtain ⟨_, _, _, _⟩ := r
  obtain ⟨rfl, rfl, rfl, rfl⟩ := m
  obtain ⟨h₁, h₂, h₃, h₄⟩ := IncrementSeq_eq_some.1 hs
  refine ⟨⟨_, _, _, _⟩, ?_, rfl, rfl, rfl, rfl⟩
  simp only [ContextR.Open, Option.bind_eq_bind, Option.bind_eq_some_iff]
  exact ⟨_, c.Open_Seal h, _, IncrementSeq_eq_some.2 ⟨h₁, h₂, h₃, h₄⟩, rfl⟩

/-- A sequence of pairs `(aad, pt)` is sealed in turn, and the pairs `(aad, ct)` are opened in turn. -/
def sealAll (s : ContextS C) : List (Bytes × Bytes) → Option (List (Bytes × Bytes))
  | [] => some []
  | (aad, pt) :: rest => do
    let (ct, s) ← s.Seal aad pt
    return (aad, ct.toList) :: (← sealAll s rest)

def openAll (r : ContextR C) : List (Bytes × Bytes) → Option (List (Bytes × Bytes))
  | [] => some []
  | (aad, ct) :: rest => do
    let (pt, r) ← r.Open aad ct
    return (aad, pt) :: (← openAll r rest)

theorem openAll_sealAll {s : ContextS C} {r : ContextR C} (m : s.Matches r) {pts cts} (h : sealAll s pts = some cts) :
    openAll r cts = some pts := by
  induction pts generalizing s r cts with
  | nil => cases h; rfl
  | cons _ _ ih =>
    simp only [sealAll, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨_, h, _, hs, rfl⟩ := h
    obtain ⟨_, e, m⟩ := ContextR.Open_Seal m h
    simp [openAll, e, ih m hs]

omit c

theorem Export_eq {s : ContextS C} {r : ContextR C} (m : s.Matches r) (exporter_context L h) :
    s.Export exporter_context L h = r.Export exporter_context L h := by
  simp only [Context.Export, m.2.2.2]

/-- An export uses neither the key nor the nonce. -/
theorem Export_with (x : Context C ROLE) (key base_nonce seq exporter_context L h) :
    Context.Export (ROLE := ROLE) { x with key, base_nonce, seq } exporter_context L h = x.Export exporter_context L h := rfl

/-! ## Single-shot APIs -/

theorem Open_Seal [C.AEAD.Correct] {S R} (a : Agree (C := C) S R) {aad pt enc ct} (h : Seal S aad pt = some (enc, ct)) :
    Open (R enc) aad ct = some pt := by
  simp only [Seal, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨_, rfl, _, h, rfl, rfl⟩ := h
  obtain ⟨_, e, m⟩ := a _ _ rfl
  obtain ⟨_, e', -⟩ := ContextR.Open_Seal m h
  simp [Open, e, e']

theorem ReceiveExport_SendExport {S R} (a : Agree (C := C) S R) {exporter_context L h enc exported}
    (e : SendExport S exporter_context L h = some (enc, exported)) :
    ReceiveExport (R enc) exporter_context L h = some exported := by
  simp only [SendExport, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq,
    Prod.mk.injEq] at e
  obtain ⟨_, rfl, rfl, rfl⟩ := e
  obtain ⟨_, e, m⟩ := a _ _ rfl
  simp [ReceiveExport, e, Export_eq m]

theorem SealAuthPSK_eq [C.KEM.Auth] (pkR info aad pt psk psk_id skS random h) :
    SealAuthPSK C pkR info aad pt psk psk_id skS random h =
      Seal (SetupAuthPSKS C pkR info psk psk_id skS random h) aad pt := rfl

theorem OpenAuthPSK_eq [C.KEM.Auth] (enc skR info aad ct psk psk_id pkS h) :
    OpenAuthPSK C enc skR info aad ct psk psk_id pkS h = Open (SetupAuthPSKR C enc skR info psk psk_id pkS h) aad ct := rfl

/-! ## Domain separation -/

theorem suite_id_starts (C : Ciphersuite) (kem_id : BitVec 16) :
    ascii "KEM" <+: KEM.suite_id kem_id ∧ ascii "HPKE" <+: C.suite_id :=
  ⟨⟨_, ((Vector.toList_append (xs := first 3 (ascii "KEM")) (ys := I2OSP kem_id.toNat 2)).trans rfl).symm⟩, _,
    ((Vector.toList_append (m := 8) (n := 2)).trans (by simp only [Vector.toList_append, List.append_assoc]; rfl)).symm⟩

theorem suite_id_prefix_free (kem_id : BitVec 16) :
    ¬(KEM.suite_id kem_id).toList <+: C.suite_id ∧ ¬C.suite_id.toList <+: KEM.suite_id kem_id := by
  obtain ⟨⟨_, hK⟩, _, hC⟩ := suite_id_starts C kem_id
  simp [← hK, ← hC, ascii]

theorem suite_id_identifies :
    KEM.suite_id.Injective ∧ ∀ C C' : Ciphersuite, C.suite_id = C'.suite_id →
      C.KEM.kem_id = C'.KEM.kem_id ∧ C.KDF.kdf_id = C'.KDF.kdf_id ∧ C.AEAD.aead_id = C'.AEAD.aead_id := by
  have id {a b : BitVec 16} {h h'} (e : I2OSP a.toNat 2 h = I2OSP b.toNat 2 h') : a = b :=
    BitVec.eq_of_toNat_eq (by rw [← OS2IP_I2OSP _ _ h, e, OS2IP_I2OSP])
  refine ⟨fun _ _ e => id (Vector.append_inj_right (m := 2) (n := 3) e), fun _ _ e => ?_⟩
  obtain ⟨e, e₃⟩ := Vector.append_inj (m := 2) (n := 8) e
  obtain ⟨e, e₂⟩ := Vector.append_inj (m := 2) (n := 6) e
  exact ⟨id (Vector.append_inj_right (m := 2) (n := 4) e), id e₂, id e₃⟩

/-- A KDF with any other values, `E` and `X`, on the strings that carry `suite_id`. -/
abbrev KDF.altered (K : KDF) (suite_id : Bytes) (E : Bytes → Bytes → Vector Byte K.Nh)
    (X : Vector Byte K.Nh → Bytes → (L : ℕ) → Vector Byte L) : KDF :=
  { K with
    Extract salt ikm h := if ascii "HPKE-v1" ++ suite_id <+: ikm then E salt ikm else K.Extract salt ikm h
    Expand prk info L h := if ascii "HPKE-v1" ++ suite_id <+: info.drop 2 then X prk info L else K.Expand prk info L h }

section
variable (K : KDF) {s s' : Bytes} (E X)

/-- The labeled functions see the change under the same `suite_id`. -/
theorem altered_same : (∀ salt label ikm h,
      LabeledExtract (K.altered s E X) s salt label ikm h = E salt (ascii "HPKE-v1" ++ s ++ label ++ ikm)) ∧
    ∀ prk label info L h, LabeledExpand (K.altered s E X) s prk label info L h =
      X prk ((I2OSP L 2 (h.2.trans_lt K.max_L_lt)).toList ++ ascii "HPKE-v1" ++ s ++ label ++ info) L := by
  simp [LabeledExtract, LabeledExpand, List.drop_left']

/-- They do not see it under one of which neither is a prefix of the other. -/
theorem altered_other (free : ¬s <+: s' ∧ ¬s' <+: s) :
    (∀ salt label ikm h, LabeledExtract (K.altered s E X) s' salt label ikm h = LabeledExtract K s' salt label ikm h) ∧
    ∀ prk label info L h,
      LabeledExpand (K.altered s E X) s' prk label info L h = LabeledExpand K s' prk label info L h := by
  have (x : Bytes) : ¬s <+: s' ++ x := fun p =>
    (List.prefix_or_prefix_of_prefix p (List.prefix_append ..)).elim free.1 free.2
  simp [LabeledExtract, LabeledExpand, List.drop_left', this]

end

/-- The key schedule and the export do not depend on the values of the KDF in the domain of a KEM. -/
theorem separated_from_KEM (kem_id E X) :
    let C' : Ciphersuite := ⟨C.KEM, C.KDF.altered (KEM.suite_id kem_id) E X, C.AEAD, C.sizes⟩
    let move (x : Context C ROLE) : Context C' ROLE := ⟨x.key, x.base_nonce, x.seq, x.exporter_secret⟩
    (∀ mode shared_secret info psk psk_id h, KeySchedule C' ROLE mode shared_secret info psk psk_id h =
      (KeySchedule C ROLE mode shared_secret info psk psk_id h).map move) ∧
    ∀ x exporter_context L h, (move x).Export exporter_context L h = x.Export exporter_context L h := by
  obtain ⟨a, b⟩ := altered_other C.KDF E X (suite_id_prefix_free (C := C) kem_id)
  intro C' move
  refine ⟨fun mode _ _ psk psk_id _ => ?_, fun _ _ _ _ => b ..⟩
  simp only [KeySchedule, show C'.suite_id = C.suite_id from rfl, C', a, b]
  cases VerifyPSKInputs mode psk psk_id <;> rfl

/-- The shared secret of DHKEM does not depend on the values of the KDF in the domain of a ciphersuite. -/
theorem separated_from_HPKE (D : DHKEM) (E X dh kem_context h) :
    { D with KDF := D.KDF.altered C.suite_id E X }.ExtractAndExpand dh kem_context h =
      D.ExtractAndExpand dh kem_context h := by
  obtain ⟨a, b⟩ := altered_other D.KDF E X (suite_id_prefix_free (C := C) D.kem_id).symm
  simp only [DHKEM.ExtractAndExpand, a, b]

end Standards.Rfc9180
