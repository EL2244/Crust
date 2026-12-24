import Theorems.Rfc9180.Algorithms
import Theorems.Rfc9458.Formats

/-! Section 4: the words and the pseudocode agree, and with correct primitives each side recovers the message of the
other. -/
namespace Standards.Rfc9458
open Rfc9180
variable {F : Strings} {C : Ciphersuite} {request response enc_request : Bytes}

private theorem encode_byte (b : Byte) (h) : encode 1 b.toNat h = #v[b] := by
  rw [encode_eq (n := 1)]; simp [bytesBE, bytesLE, Vector.toList_ofFn, ← Vector.toList_inj]

private theorem encode_zero (h) : (encode 1 0 h).toList = [0] := congrArg _ (encode_byte 0 h)

theorem encapsulateRequest_eq (config random h) : encapsulateRequest F C config request random h =
    (C.KEM.DeserializePublicKey config.public_key).bind
      (Pseudocode.encapsulateRequest F C config.key_id · request random h.1) := by
  simp only [encapsulateRequest, Pseudocode.encapsulateRequest, encode_byte, encode_zero, encode_eq (n := 2), h.2.1]
  rfl

theorem decapsulateRequest_eq_some {keys key x result} :
    decapsulateRequest F keys enc_request = some ⟨key, x, result⟩ ↔
      ∃ r, parse key.KEM.Nenc enc_request = some r ∧ keys r.key_id = some key ∧ r.kem_id = key.KEM.kem_id ∧
        key.willing.find? (fun x => x.KDF.kdf_id = r.kdf_id ∧ x.AEAD.aead_id = r.aead_id) = some x ∧
        Pseudocode.decapsulateRequest F x.suite key.skR enc_request x.admits = some result := by
  have head {n r} (h : parse n enc_request = some r) : enc_request.head? = some r.key_id := by rw [parse_eq_some.1 h]; rfl
  simp only [decapsulateRequest, Pseudocode.decapsulateRequest, encode_byte, encode_zero, encode_eq (n := 2)]
  constructor
  · intro h
    repeat' split at h
    all_goals cases h
    simp_all [head ‹_›]
  · rintro ⟨r, hr, hk, hi, hf, h⟩
    simp only [hr, Option.bind_eq_bind, Option.bind_some, Option.bind_eq_some_iff] at h
    obtain ⟨_, h₁, _, h₂, ⟨⟩⟩ := h
    simp_all [head hr]

theorem encapsulateResponse_eq (retained random h) :
    encapsulateResponse (C := C) F retained response random h =
      Pseudocode.encapsulateResponse F retained response random h := by
  simp only [encapsulateResponse, Pseudocode.encapsulateResponse, derive, Vector.toList_append]

theorem length_encapsulateRequest {config random h s}
    (e : encapsulateRequest F C config request random h = some (enc_request, s)) :
    enc_request.length = 7 + C.KEM.Nenc + (request.length + C.AEAD.Nt) := by
  simp only [encapsulateRequest, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq,
    Prod.mk.injEq] at e
  obtain ⟨_, -, _, -, _, -, rfl, -⟩ := e
  exact Vector.length_toList

/-- In the ciphersuite of Appendix A, for a request of 25 bytes and a response of 3 bytes. -/
theorem lengths : let C : Ciphersuite := { KEM := DHKEM_X25519.toKEM, KDF := HKDF_SHA256, AEAD := AES_128_GCM }
    7 + C.KEM.Nenc + (25 + C.AEAD.Nt) = 80 ∧ nonceLength C + (3 + C.AEAD.Nt) = 35 := ⟨rfl, rfl⟩

def Retained.Matches (s : Retained C .S) (r : Retained C .R) : Prop := s.enc = r.enc ∧ s.context.Matches r.context

variable [C.AEAD.Correct]

theorem decapsulate_encapsulateRequest [C.KEM.Correct] {skR pkR} (keys : C.KEM.pk skR = some pkR) {key_id random h s}
    (e : Pseudocode.encapsulateRequest F C key_id pkR request random h = some (enc_request, s)) :
    (∃ ct, parse C.KEM.Nenc enc_request = some ⟨key_id, C.KEM.kem_id, C.KDF.kdf_id, C.AEAD.aead_id, s.enc, ct⟩) ∧
    ∃ r, Pseudocode.decapsulateRequest F C skR enc_request h = some (request, r) ∧ s.Matches r := by
  simp only [Pseudocode.encapsulateRequest, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.some.injEq, Prod.mk.injEq, Vector.toList_append, ← List.append_assoc] at e
  obtain ⟨⟨enc, _⟩, setup, ⟨ct, _⟩, sealed, rfl, rfl⟩ := e
  obtain ⟨_, setup, m⟩ := SetupBase_agree keys _ _ _ setup
  beta_reduce at setup
  obtain ⟨_, opened, m⟩ := ContextR.Open_Seal m sealed
  refine (fun p : parse _ _ = some ⟨_, _, _, _, enc, ct⟩ => ⟨⟨_, p⟩, ⟨enc, _⟩, ?_, rfl, m⟩) (parse_eq_some.2 ?_)
  · simp only [encode_byte, encode_eq (n := 2), Vector.toList_append, List.append_assoc, List.cons_append]; rfl
  · simp only [Pseudocode.decapsulateRequest, p, Option.bind_eq_bind, Option.bind_some, setup, opened]; rfl

theorem decapsulate_encapsulateResponse {s r} (m : Retained.Matches (C := C) s r) {random h enc_response}
    (e : encapsulateResponse F r response random h = some enc_response) :
    decapsulateResponse F s enc_response h = some response := by
  simp only [encapsulateResponse, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at e
  obtain ⟨_, -, _, sealed, rfl⟩ := e
  simp only [decapsulateResponse, field_eq_some.2 Vector.toList_append, derive, m.1, Export_eq m.2]
  exact AEAD.Correct.Open_Seal sealed

/-- A gateway that holds the key of a configuration, and is willing to use the selected combination, recovers the
request, and the Client recovers every response to it. -/
theorem exchange {keys} {key : Key F} {x : Combination F key.KEM} [key.KEM.Correct] [x.suite.AEAD.Correct]
    {config : KeyConfig key.KEM.Npk} (holds : keys config.key_id = some key)
    (pair : key.KEM.DeserializePublicKey config.public_key = key.KEM.pk key.skR)
    (willing : key.willing.find? (fun y => y.KDF.kdf_id = x.KDF.kdf_id ∧ y.AEAD.aead_id = x.AEAD.aead_id) = some x)
    {random h s} (e : encapsulateRequest F x.suite config request random h = some (enc_request, s)) :
    ∃ r, decapsulateRequest F keys enc_request = some ⟨key, x, request, r⟩ ∧ ∀ response random enc_response,
      encapsulateResponse F r response random x.admits = some enc_response →
        decapsulateResponse F s enc_response x.admits = some response := by
  rw [encapsulateRequest_eq, Option.bind_eq_some_iff] at e
  obtain ⟨_, pk, e⟩ := e
  obtain ⟨⟨_, p⟩, r, e, m⟩ := decapsulate_encapsulateRequest (C := x.suite) (pair ▸ pk) e
  exact ⟨r, decapsulateRequest_eq_some.2 ⟨_, p, holds, rfl, willing, e⟩, fun _ _ _ => decapsulate_encapsulateResponse m⟩

/-- The algorithms of RFC 9180 admit both sets of strings, and meet the hypotheses of `exchange`. -/
theorem admits : ∀ D ∈ [DHKEM_P256, DHKEM_P384, DHKEM_P521, DHKEM_X25519, DHKEM_X448],
    ∀ K ∈ [HKDF_SHA256, HKDF_SHA384, HKDF_SHA512], ∀ A ∈ [AES_128_GCM, AES_256_GCM, ChaCha20Poly1305],
      ∀ F ∈ [bhttp, dns], D.toKEM.Correct ∧ A.Correct ∧ ∃ sizes, Admits ⟨D.toKEM, K, A, sizes⟩ F := by
  intro D hD K hK A hA F hF
  have : D.Correct := List.forall_iff_forall_mem.1 (show List.Forall _ [_, _, _, _, _] from correct_KEMs) D hD
  refine ⟨inferInstance, List.forall_iff_forall_mem.1 (show List.Forall _ [_, _, _] from correct_AEADs) A hA, ?_⟩
  clear this
  revert F; revert A; revert K; revert D
  simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  and_intros <;> exact ⟨by decide +kernel, by decide +kernel⟩

omit [C.AEAD.Correct]

/-! ## Labels and salts -/

def info (F : Strings) (hdr : Vector Byte 7) : Bytes := F.request ++ ([0] : Bytes) ++ hdr

theorem encapsulateRequest_info {config random h s}
    (e : encapsulateRequest F C config request random h = some (enc_request, s)) : ∃ hdr rest pkR sctxt h',
      enc_request = hdr.toList ++ rest ∧ SetupBaseS C pkR (info F hdr) random h' = some (s.enc, sctxt) := by
  simp only [encapsulateRequest, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq,
    Prod.mk.injEq] at e
  obtain ⟨_, -, _, setup, _, -, rfl, rfl⟩ := e
  exact ⟨_, _, _, _, _, by rw [Vector.toList_append, Vector.toList_append, List.append_assoc], setup⟩

theorem decapsulateRequest_info {keys key x r} (e : decapsulateRequest F keys enc_request = some ⟨key, x, request, r⟩) :
    ∃ hdr rest rctxt h', enc_request = hdr.toList ++ rest ∧
      SetupBaseR x.suite r.enc key.skR (info F hdr) h' = some rctxt := by
  obtain ⟨q, p, -, -, -, e⟩ := decapsulateRequest_eq_some.1 e
  simp only [Pseudocode.decapsulateRequest, p, Option.bind_eq_bind, Option.bind_some, Option.bind_eq_some_iff,
    Option.pure_def, Option.some.injEq, Prod.mk.injEq, encode_byte, encode_zero, encode_eq (n := 2)] at e
  obtain ⟨rctxt, setup, _, -, -, rfl⟩ := e
  refine ⟨#v[q.key_id] ++ bytesBE (n := 2) q.kem_id ++ bytesBE (n := 2) q.kdf_id ++ bytesBE (n := 2) q.aead_id,
    q.enc ++ q.ct, rctxt, ?_, ?_, ?_⟩
  · have := x.admits.1; simp [info, Lengths] at this ⊢; omega
  · simp only [parse_eq_some.1 p, Vector.toList_append, List.append_assoc, List.cons_append]; rfl
  · simpa only [info, Vector.toList_append, List.append_assoc] using setup

/-- The info string determines the label and the header. -/
theorem info_inj {F F' hdr hdr'} (e : info F hdr = info F' hdr') : F.request = F'.request ∧ hdr = hdr' :=
  have := List.append_inj' e (by simp)
  ⟨List.append_cancel_right this.1, Vector.toList_inj.1 this.2⟩

def salt {ROLE} (retained : Retained C ROLE) (response_nonce : Vector Byte (nonceLength C)) : Bytes :=
  retained.enc ++ response_nonce

/-- The nonce of a response enters the key and the nonce of the AEAD through the salt. -/
theorem derive_salt {ROLE} (retained : Retained C ROLE) (h) : ∃ secret, ∀ response_nonce, ∃ h₁ h₂ h₃,
    let prk := C.KDF.Extract (salt retained response_nonce) secret h₁
    derive F retained response_nonce h =
      (C.KDF.Expand prk (encode_str "key") _ h₂, C.KDF.Expand prk (encode_str "nonce") _ h₃) :=
  ⟨_, fun _ => ⟨_, _, _, rfl⟩⟩

/-- The salt determines `enc` and `response_nonce`. -/
theorem salt_inj {ROLE} {r r' : Retained C ROLE} {nonce nonce'} (e : salt r nonce = salt r' nonce') :
    r.enc = r'.enc ∧ nonce = nonce' :=
  (List.append_inj e (by simp)).imp Vector.toList_inj.1 Vector.toList_inj.1

end Standards.Rfc9458
