import Standards.Rfc9578.Lemmas
import Theorems.Rfc9497Second
import Theorems.Rfc9578Second.Mathematics

/-! The two texts of RFC 9578 define the same messages and steps. -/
namespace Standards.Rfc9578Second
open Rfc9497Second Rfc9497Second.Context Rfc9846 Mathematics

/-- The values of the first text in the types of the second. -/
abbrev TokenType.first : TokenType → Rfc9578.TokenType
  | voprf => Rfc9578.VOPRF.tokenType
  | blindRsa => Rfc9578.BlindRSA.tokenType

variable {t : TokenType} {T : Rfc9578.TokenType} {X : Bytes}

def ofChallenge (c : Rfc9578.TokenChallenge T) : TokenChallenge where
  tokenType := T.Value.toFin
  issuerName := ⟨⟨c.issuer_name, c.issuer_name.2.2⟩, List.length_pos_iff.1 c.issuer_name.2.1⟩
  redemptionContext := if h : c.redemption_context.val.length = 32 then some ⟨c.redemption_context.val.toArray, h⟩ else none
  originInfo := ⟨c.origin_info, c.origin_info.2.2⟩

def ofInput : {t : TokenType} → Rfc9578.AuthenticatorInput t.first → AuthenticatorInput t
  | .voprf, a | .blindRsa, a => ⟨a.nonce, a.challenge_digest, a.token_key_id⟩

def ofToken : {t : TokenType} → Rfc9578.Token t.first → Token t
  | .voprf, τ | .blindRsa, τ => ⟨ofInput τ.toAuthenticatorInput, τ.authenticator⟩

def ofKey (k : Rfc9578.TokenKey) : DirectoryKey := ⟨k.token_type.toNat, k.token_key, k.not_before⟩

namespace Agree

private theorem toOption_bind {ε α β} (x : Except ε α) (f : α → Except ε β) :
    (x >>= f).toOption = x.toOption.bind fun a => (f a).toOption := by cases x <;> rfl
private theorem toOption_map {ε α β} (x : Except ε α) (f : α → β) : (f <$> x).toOption = x.toOption.map f := by cases x <;> rfl
private theorem toOption_pure {ε α} (a : α) : (pure a : Except ε α).toOption = some a := rfl
private theorem toOption_mapError {ε ε' α} (x : Except ε α) (f : ε → ε') : (x.mapError f).toOption = x.toOption := by
  cases x <;> rfl
private theorem toOption_orFail {α} (f) (x : Option α) : (orFail f x).toOption = x := by cases x <;> rfl

theorem types : t.first = ⟨.ofNat 16 t.value, t.Nk, t.Nid⟩ := by cases t <;> rfl

theorem all {α} (r : Reader α) : decode r X = r.all X := Option.ext fun _ => decode_eq_some.trans all_eq_some.symm

private theorem all_map {α β} (f : α → β) (r : Reader α) : (f <$> r).all X = (r.all X).map f := by
  refine Option.ext fun _ => ?_
  simp [all_eq_some, map_eq_pure_bind, -bind_pure_comp, bind_eq_some, pure_eq_some]

theorem sha256 (x : Upto (2 ^ 61 - 1)) : Rfc9578.SHA256 x = some (sha256 x) := dif_yes (Nat.lt_succ_of_le x.property) ..

private theorem two (x : BitVec (8 * 2)) : (bytesBE x).toList = (twoBytes x.toNat x.isLt).val := by
  have := Rfc9497Second.Agree.twoBytes x.isLt
  rw [Rfc8017.I2OSP, dif_no (Nat.not_le.2 x.isLt)] at this
  exact Option.some.inj this

theorem bytes : (Rfc9578.token_type t.first).toList = t.bytes := by cases t <;> decide +kernel

theorem expect : Rfc9578.token_type.read t.first = t.expect := by
  refine funext fun X => Option.ext fun ⟨_, Y⟩ => Iff.trans ?_ expect_eq_some.symm
  simp only [Rfc9578.token_type.read, bind_eq_some, number_eq_some, ← bytes, guard]
  constructor
  · rintro ⟨_, _, rfl, h⟩
    split at h <;> cases h
    subst_vars; rfl
  · rintro rfl
    exact ⟨_, _, rfl, by rw [if_yes rfl]; rfl⟩

theorem encodeChallenge (c : Rfc9578.TokenChallenge T) : c.encode = (ofChallenge c).encode := by
  obtain ⟨name, ⟨context, hc⟩, origin, valid⟩ := c
  have frame {a} (x : Opaque a (2 ^ 16 - 1)) : x.encode = (framed ⟨x, x.2.2⟩).val := congrArg (· ++ x.val) (two _)
  simp only [Rfc9578.TokenChallenge.encode, frame, Rfc9578.token_type, two]
  refine congrArg₂ (· ++ ·) (congrArg₂ (· ++ ·) rfl ?_) rfl
  obtain e | e := valid
  · obtain rfl := List.length_eq_zero_iff.1 e; rfl
  · simp only [ofChallenge, dif_yes e]
    exact congrArg (· ++ context) ((bytesBE_one _).trans (congrArg (· :: []) (BitVec.eq_of_toNat_eq e)))

theorem matches_iff (c : Challenge) : Rfc9578.Matches t.first c ↔ Matches t c := by rw [Matches, ← bytes]

theorem matches_encode (c : Rfc9578.TokenChallenge t.first) : Matches t (ofChallenge c).encode := by
  rw [Matches, ← encodeChallenge, ← bytes, Rfc9578.TokenChallenge.encode, List.append_assoc, List.append_assoc]
  exact List.prefix_append ..

/-- The first text reads the challenges of one type at a time. -/
theorem readChallenge : (decode (Rfc9578.TokenChallenge.read T) X).map ofChallenge =
    (TokenChallenge.read.all X).filter (·.tokenType = T.Value.toFin) := by
  have read {c} : decode (Rfc9578.TokenChallenge.read T) X = some c ↔ X = c.encode := by
    simp only [decode_eq_some, Rfc9578.TokenChallenge.read, Rfc9578.token_type.read, bind_eq_some, number_eq_some,
      Opaque.read_eq_some, guard, Rfc9578.TokenChallenge.encode, Rfc9578.token_type]
    constructor
    · rintro ⟨_, _, ⟨_, _, rfl, h⟩, _, _, e, _, _, rfl, _, _, rfl, h'⟩
      split at h <;> cases h; split at h' <;> cases h'
      subst_vars; simp
    · rintro rfl
      exact ⟨(), _, ⟨_, _, by simp only [List.append_assoc]; rfl, by rw [if_yes rfl]; rfl⟩, _, _, rfl, _, _, rfl, _, _,
        (List.append_nil _).symm, by rw [dif_yes c.valid]; rfl⟩
  refine Option.ext fun c => ?_
  simp only [Option.map_eq_some_iff, read, Option.filter_eq_some_iff, all_eq_some, challenge_eq_some, List.append_nil,
    encodeChallenge, decide_eq_true_eq]
  refine ⟨by rintro ⟨c, rfl, rfl⟩; exact ⟨rfl, rfl⟩, ?_⟩
  obtain ⟨i, ⟨name, h⟩, context, origin⟩ := c
  rintro ⟨rfl, rfl⟩
  let c : Rfc9578.TokenChallenge T := ⟨⟨name, List.length_pos_iff.2 h, name.2⟩,
    ⟨context.elim [] (·.toList), by cases context <;> simp⟩, ⟨origin, by omega, origin.2⟩, by cases context <;> simp⟩
  have : ofChallenge c = ⟨T.Value.toFin, ⟨name, h⟩, context, origin⟩ := by
    cases context <;> simp [c, ofChallenge, Vector.toList]
  exact ⟨c, by rw [this], this⟩

theorem encodeInput (a : Rfc9578.AuthenticatorInput t.first) : a.encode.toList = (ofInput a).encode := by
  simp only [Rfc9578.AuthenticatorInput.encode, Vector.toList_append, bytes]; cases t <;> rfl

theorem encodeToken (τ : Rfc9578.Token t.first) : τ.encode.toList = (ofToken τ).encode := by
  simp only [Rfc9578.Token.encode, Vector.toList_append, encodeInput]; cases t <;> rfl

theorem readToken : ofToken <$> Rfc9578.Token.read t.first = Token.read t := by
  simp only [Rfc9578.Token.read, Token.read, expect, map_bind, map_pure]; cases t <;> rfl

theorem preferred (uri keys now) : (Rfc9578.preferredKey t.first keys now).map ofKey =
    Directory.preferred ⟨uri, keys.map ofKey⟩ t now := by
  rw [Directory.preferred, List.find?_map]
  refine congrArg (Option.map _ <| List.find? · keys) (funext fun k => ?_)
  exact decide_eq_decide.2 (and_congr_left' (by cases t <;> simp [ofKey, TokenType.value, ← BitVec.toNat_inj]))

theorem truncate : Rfc9578.truncate = truncate := funext fun x => (truncate_eq x).symm

theorem encodeRequest {N} (r : Rfc9578.TokenRequest t.first N) :
    r.encode.toList = TokenRequest.encode t ⟨r.truncated_token_key_id, r.blinded_msg⟩ := by
  simp only [Rfc9578.TokenRequest.encode, Vector.toList_append, bytes, TokenRequest.encode, List.append_assoc]; rfl

theorem readRequest {N r} : decode (Rfc9578.TokenRequest.read t.first N) X = some r ↔ X = r.encode.toList := by
  simp only [decode_eq_some, Rfc9578.TokenRequest.read, expect, bind_eq_some, pure_eq_some, expect_eq_some, number_eq_some,
    fixed_eq_some, bytesBE_one, TokenRequest.encode, encodeRequest]
  exact ⟨by rintro ⟨_, _, rfl, _, _, rfl, _, _, rfl, rfl, rfl⟩; simp,
    by rintro rfl; exact ⟨(), _, rfl, _, _, rfl, _, _, (List.append_nil _).symm, rfl, rfl⟩⟩

theorem validate {SK PK Key N} {id' : PK → _} {id : Key → _} {keys : List (SK × PK)} (f : SK × PK → Key)
    (h : ∀ k ∈ keys, id' k.2 = some (id (f k))) :
    ((decode (Rfc9578.TokenRequest.read t.first N) X).bind fun r =>
      (Rfc9578.findKey id' keys r.truncated_token_key_id).map fun k => (f k, r.blinded_msg.toList)) =
    (validate t N id (keys.map f) X).toOption := by
  have read {r} : decode (Rfc9578.TokenRequest.read t.first N) X = some r ↔
      X = TokenRequest.encode t ⟨r.truncated_token_key_id, r.blinded_msg⟩ := encodeRequest r ▸ readRequest
  have find (b) : (keys.map f).find? (fun k => Rfc9578Second.truncate (id k) = b) = (Rfc9578.findKey id' keys b).map f := by
    rw [List.find?_map, Rfc9578.findKey]
    refine congrArg _ (List.find?_congr fun k hk => ?_)
    simp [h k hk, truncate]
  simp only [Rfc9578Second.validate, find, Option.bind_eq_bind, toOption_orFail]
  rcases e : decode (Rfc9578.TokenRequest.read t.first N) X with _ | r
  · rcases e' : (TokenRequest.read t).all X with _ | ⟨b, msg⟩; · rfl
    have : msg.length ≠ N := fun l => by
      cases e.symm.trans (read (r := ⟨b, ⟨msg.toArray, l⟩⟩).2 (request_eq_some.1 e'))
    simp [guard, this]
  · rw [request_eq_some.2 (read.1 e)]
    cases e' : Rfc9578.findKey id' keys r.truncated_token_key_id <;> simp [e', guard]

namespace Private
open Rfc9578.VOPRF Rfc9578Second.Private Rfc9497Second.Agree Sp800186

def ofKeys (k : G.Scalar × G.Element) : Keys := ⟨k.1, ⟨k.2⟩⟩

private theorem h : Agrees G context.toSuite P384.OnCurve Points.mk (· ≠ 0) := P384.suite

private theorem string : Rfc9497.CreateContextString Rfc9497.modeVOPRF G.identifier = Context.string (S := G.Scalar) context :=
  contextString h

attribute [local irreducible] Context.deriveFrom Context.string Rfc9497.deriveKeyPair Suite.deserializeElement
  Context.deserializeProof Context.serializeProof Context.prove Sec1.pointToOctets Rfc9578Second.sha256
  Rfc9578Second.truncate Rfc9497.SerializeProof Rfc9497.GenerateProof Curve.mul

theorem generateKeys (random) : (Rfc9578.VOPRF.generateKeys random).map ofKeys =
    (Rfc9578Second.Private.generateKeys random).toOption := by
  rcases random with _ | seed; · rfl
  simp only [Rfc9578.VOPRF.generateKeys, string, Rfc9578Second.Private.generateKeys, toOption_bind,
    toOption_mapError, Option.bind_eq_bind, Option.bind_some]
  exact deriveFrom h ((exactly (n := 48) seed).within) (literal "PrivacyPass").within

private theorem serialize {A : G.Element} (n : A ≠ none) :
    ∃ v, G.SerializeElement A = some v ∧ v.toList = context.serializeElement ⟨A⟩ := by
  rcases A with _ | A; · cases n rfl
  exact ⟨_, rfl, List.take_of_length_le (Nat.le_of_eq ((Sec1.length_pointToOctets true (some A)).trans (by simp; decide +kernel)))⟩

theorem tokenKeyId {P : G.Element} (n : P ≠ none) : token_key_id P = some (tokenKeyId ⟨P⟩) := by
  obtain ⟨v, e, e'⟩ := serialize n
  simp only [token_key_id, e, Option.bind_eq_bind, Option.bind_some, e']
  exact sha256 (context.serializeElement ⟨P⟩).within

private theorem input (a : Rfc9578.AuthenticatorInput tokenType) :
    Rfc9578.VOPRF.input a = (ofInput (t := .voprf) a).encode :=
  Subtype.ext (encodeInput (t := .voprf) a)

private theorem nonzero {k : G.Scalar} {A : G.Element} (hA : P384.OnCurve A) (hk : k ≠ 0) (n : A ≠ none) :
    k • Points.mk A ≠ (0 : Element) := smul_ne_zero (T := P384) rfl hA hk fun e => n (Points.mk.inj e)

def ofStored (P : G.Element) (s : Stored) : Pending :=
  ⟨⟨P⟩, ofInput s.token_input, (ofInput (t := .voprf) s.token_input).encode, s.blind, ⟨s.blinded_element⟩⟩

theorem begin {P : G.Element} (n : P ≠ none) (challenge : Challenge) (random blind) :
    (request P challenge random blind).map (fun y => (y.1.encode.toList, ofStored P y.2)) =
      (begin ⟨P⟩ challenge random blind).toOption.map fun s => (s.request, s) := by
  rcases random with _ | nonce
  · simp only [request, tokenKeyId n]; rfl
  let a : Rfc9578.AuthenticatorInput tokenType := ⟨nonce, Rfc9578Second.sha256 challenge, Rfc9578Second.Private.tokenKeyId ⟨P⟩⟩
  have e : (Rfc9497.OPRF.Blind G context.string (ofInput (t := .voprf) a).encode blind).map
      (fun y => (⟨(ofInput (t := .voprf) a).encode, y.1, ⟨y.2⟩⟩ : Blinded Scalar Element)) =
      (context.blind (ofInput (t := .voprf) a).encode blind).toOption := (Rfc9497Second.Agree.blind h _ blind).1
  have ne {y} (e : (context.blind (ofInput (t := .voprf) a).encode blind).toOption = some y) : y.element ≠ 0 := by
    obtain ⟨A, -, hA, e'⟩ := h.toGroup (literal "HashToGroup-" ++ context.string).within (ofInput (t := .voprf) a).encode.within
    simp only [Context.blind, inputElement] at e
    split at e <;> cases e
    exact fun z => nonzero hA blind.2 (fun e => ‹¬_› (e'.symm.trans (congrArg _ e))) ((congrArg (blind.val • ·) e').trans z)
  simp only [request, tokenKeyId n, sha256, Option.bind_eq_bind, Option.bind_some, input, Rfc9578Second.Private.begin,
    tokenInput, toOption_bind, toOption_mapError, toOption_map, toOption_orFail, Option.map_some, Rfc9497.SetupVOPRFClient,
    string]
  change ((Rfc9497.OPRF.Blind G context.string (ofInput (t := .voprf) a).encode blind).bind _).map _ =
    ((context.blind (ofInput (t := .voprf) a).encode blind).toOption.bind _).map _
  rw [← e] at ne ⊢
  generalize Rfc9497.OPRF.Blind G context.string (ofInput (t := .voprf) a).encode blind = o at ne ⊢
  rcases o with _ | ⟨b, B⟩; · rfl
  obtain ⟨v, e, e'⟩ := serialize (A := B) fun e => ne rfl (congrArg Points.mk e)
  simp only [Option.bind_some, e, Option.map_some, Option.pure_def, toOption_pure, encodeRequest (t := .voprf), e', truncate]
  rfl

/-- The texts differ only if the proof needs the serialization of the identity. -/
theorem respond {keys : List (G.Scalar × G.Element)} (hk : ∀ k ∈ keys, P384.OnCurve k.2 ∧ k.2 ≠ none) (r) :
    (Rfc9578.VOPRF.respond keys X r).map (·.encode.toList) = (Rfc9578Second.Private.respond (keys.map ofKeys) X r).toOption ∨
    Rfc9578.VOPRF.respond keys X r = none ∧ ∃ k ∈ keys, ∃ B, context.deserializeElement (X.drop 3) = .ok B ∧
      ¬Proves (G := G) context (· ≠ 0) k.1 ⟨context.generator, ⟨k.2⟩, #v[B], #v[k.1 • B]⟩ r := by
  have v := validate (t := .voprf) (X := X) (N := G.Ne) (id := fun k : Keys => Rfc9578Second.Private.tokenKeyId k.pkS) ofKeys
    fun k h => tokenKeyId (hk k h).2
  simp only [Rfc9578.VOPRF.respond, Rfc9578Second.Private.respond, toOption_bind, toOption_mapError, Option.bind_eq_bind,
    Rfc9497.SetupVOPRFServer, string]
  erw [← v]
  rcases e : decode (Rfc9578.TokenRequest.read TokenType.voprf.first G.Ne) X with _ | q; · exact .inl rfl
  rcases e' : Rfc9578.findKey token_key_id keys q.truncated_token_key_id with _ | k
  · exact .inl (by simp only [Option.bind_some, e']; rfl)
  have mem := List.mem_of_find?_eq_some e'
  have ⟨d, valid⟩ := h.deserialize q.blinded_msg
  simp only [Option.bind_some, e', Option.map_some]
  erw [← d]
  rcases e'' : G.DeserializeElement q.blinded_msg with _ | B; · exact .inl rfl
  have b := VOPRF.blindEvaluate_one h (hk k mem).1 (valid B e'') k.1 r
  simp only [Option.bind_some]
  split at b
  · rename_i o
    obtain ⟨⟨D, c, s⟩, e, b⟩ := Option.map_eq_some_iff.1 b
    have ⟨b₁, b₂⟩ := Prod.mk.inj b
    obtain ⟨w, e₁, e₂⟩ := serialize (A := D) fun e =>
      (o.1.2 0).2 ((by simp [Context.VOPRF.blindEvaluate] : _ = _).trans (b₁.symm.trans (congrArg Points.mk e)))
    refine .inl ?_
    simp only [e, e₁, Option.bind_some, Option.pure_def, Option.map_some, TokenResponse.encode, Vector.toList_append, e₂]
    erw [serializeProof h ⟨c, s⟩, b₁, b₂]; rfl
  · refine .inr ⟨by rw [Option.map_eq_none_iff.1 b]; rfl, k, mem, ⟨B⟩, ?_, ‹_›⟩
    have : X = TokenRequest.encode .voprf ⟨q.truncated_token_key_id, q.blinded_msg⟩ := by
      rw [← encodeRequest]; exact readRequest.1 e
    rw [e''] at d
    rw [this]
    change context.deserializeElement q.blinded_msg.toList = _
    cases e : context.deserializeElement q.blinded_msg.toList <;> erw [e] at d <;> cases d
    rfl

/-- The texts differ only if the check of the proof needs the serialization of the identity. -/
theorem finalize {P : G.Element} {s : Stored} (hP : P384.OnCurve P) (hs : P384.OnCurve s.blinded_element) :
    (Rfc9578.VOPRF.finalize P s X).map (ofToken (t := .voprf)) = ((ofStored P s).finalize X).toOption ∨
    Rfc9578.VOPRF.finalize P s X = none ∧ ∃ D π, context.deserializeElement (X.take 49) = .ok D ∧
      context.deserializeProof (X.drop 49) = .ok π ∧
      ¬Checks (G := G) context (· ≠ 0) ⟨context.generator, ⟨P⟩, #v[⟨s.blinded_element⟩], #v[D]⟩ π := by
  have read : (decode TokenResponse.read X).map (fun r => (r.evaluate_msg, r.evaluate_proof)) =
      (Prod.mk <$> Rfc9578Second.bytes context.Ne <*> Rfc9578Second.bytes (context.Ns + context.Ns)).all X := by
    rw [all, ← all_map]
    simp only [TokenResponse.read, seq_eq_bind_map, map_eq_pure_bind, bind_assoc, pure_bind]
    rfl
  simp only [Rfc9578.VOPRF.finalize, Pending.finalize, toOption_bind, toOption_mapError, ← read,
    Option.bind_eq_bind, Rfc9497.SetupVOPRFClient, string, input]
  rcases e : decode TokenResponse.read X with _ | ⟨msg, proof⟩; · exact .inl rfl
  have : X = msg.toList ++ proof.toList := by
    simp only [decode_eq_some, TokenResponse.read, bind_eq_some, pure_eq_some, fixed_eq_some] at e
    obtain ⟨_, _, rfl, _, _, rfl, ⟨⟩, rfl⟩ := e; simp
  have valid := (h.deserialize msg).2
  have d : (G.DeserializeElement msg).map Points.mk = (context.deserializeElement msg.toList).toOption := (h.deserialize msg).1
  have p : Rfc9497.DeserializeProof G proof = (context.deserializeProof proof.toList).toOption.map fun π => (π.c, π.s) :=
    deserializeProof h proof
  simp only [Option.bind_some, Option.map_some, p]
  change _ = (context.deserializeElement msg.toList).toOption.bind (fun _ =>
    (context.deserializeProof proof.toList).toOption.bind _) ∨ _
  rcases e₁ : context.deserializeElement msg.toList with _ | D <;> rw [e₁] at d
  · exact .inl (by rw [Option.map_eq_none_iff.1 d]; rfl)
  obtain ⟨D, e₂, rfl⟩ := Option.map_eq_some_iff.1 d
  rcases e₃ : context.deserializeProof proof.toList with _ | π
  · exact .inl (by rw [e₂]; rfl)
  have f := VOPRF.finalize_one h (x := (ofStored P s).blinded) hP hs (valid D e₂) rfl π
  have n : D ≠ none := by
    rintro rfl
    simp only [Suite.deserializeElement] at e₁
    split at e₁ <;> [split at e₁ <;> [split at e₁; skip]; skip] <;> cases e₁
    exact ‹¬_› rfl
  have := nonzero (valid D e₂) (inv_ne_zero (G₀ := GF P384.n) s.blind.2) n
  rw [e₂]
  split at f
  · refine .inl ((congrArg (Option.map _ <| Option.bind · _) f).trans ?_)
    change _ = (Context.VOPRF.finalize (S := G.Scalar) context #v[(ofStored P s).blinded] #v[⟨D⟩] ⟨P⟩ π).toOption.bind _
    cases e₄ : Context.VOPRF.finalize (S := G.Scalar) context #v[(ofStored P s).blinded] #v[⟨D⟩] ⟨P⟩ π <;> erw [e₄] <;> rfl
  · refine .inr ⟨congrArg (Option.bind · _) f, ⟨D⟩, π, ?_, ?_, fun c => ‹¬_› (And.intro c this)⟩
    · rwa [‹X = _›, List.take_left' (by simp; rfl)]
    · rwa [‹X = _›, List.drop_left' (by simp; rfl)]

theorem valid {k : G.Scalar} (hk : k ≠ 0) (τ) : verify k τ = some true ↔ Valid k (ofToken τ) := by
  have e := OPRF.evaluate h k (ofInput (t := .voprf) τ.toAuthenticatorInput).encode
  obtain ⟨A, -, hA, e'⟩ := h.toGroup (literal "HashToGroup-" ++ context.string).within
    (ofInput (t := .voprf) τ.toAuthenticatorInput).encode.within
  simp only [verify, Rfc9497.SetupVOPRFServer, string, input, Option.bind_eq_bind, Option.pure_def]
  erw [e]
  split
  · have (y : Option (Vector Byte 48)) : (y.bind fun a => some (a == τ.authenticator)) = some true ↔ y = some τ.authenticator := by
      cases y <;> simp
    exact (this _).trans (Eq.congr_left Option.map_id')
  · have z : context.toGroup (ofInput (t := .voprf) τ.toAuthenticatorInput).encode.within = 0 := by_contra fun n =>
      ‹¬_› fun z => nonzero hA hk (fun e => n (e'.symm.trans (congrArg _ e))) ((congrArg (k • ·) e').trans z)
    refine iff_of_false nofun fun v => ?_
    simp only [Valid, Context.OPRF.evaluate, inputElement] at v
    erw [if_yes z] at v; cases v

end Private

namespace Public
open Rfc9578.BlindRSA Rfc9578Second.Public Rfc8017

/-- The second text asks for `e < n`. -/
def ofKey (P : IssuerPublicKey) (h : P.e.val < P.n) : Key := ⟨P, P.bits, h, P.null⟩

def ofVariant : Rfc9578.BlindRSA.Variant → Rfc9578Second.Public.Variant
  | .PSS => .pss
  | .PSSZERO => .pssZero

theorem parameters (V) : V.parameters = (ofVariant V).parameters := by cases V <;> rfl

variable {P : IssuerPublicKey} (h : P.e.val < P.n)

theorem encode : encoded_key P = some (ofKey P h).encode := by
  obtain ⟨x, hx, e⟩ := encode_eq (ofKey P h)
  exact (congrArg (Option.bind · _) hx).trans e

omit h in
theorem decode : ((decodeKey X).bind fun P => if h : _ then some (ofKey P h) else none) = Key.decode X := by
  refine Option.ext fun K => .trans ?_ key_eq_some.symm
  simp only [Option.bind_eq_some_iff, decodeKey_eq_some, Option.dite_none_right_eq_some, Option.some.injEq]
  exact ⟨by rintro ⟨P, e, h, rfl⟩; exact Option.some.inj ((encode h).symm.trans e),
    by rintro rfl; exact ⟨⟨K.pkI, K.bits, K.null⟩, encode K.small, K.small, rfl⟩⟩

theorem tokenKeyId : token_key_id P = some (ofKey P h).tokenKeyId := by
  simp only [token_key_id, encode h, Option.bind_eq_bind, Option.bind_some]
  exact sha256 (Upto.within ⟨_, (ofKey P h).length_encode⟩)

theorem begin (V) (challenge : Challenge) (random salt r) :
    (request V P challenge random salt r).map
      (fun y => (y.1.encode.toList, ⟨ofVariant V, ofKey P h, ofInput y.2.token_input, y.1.blinded_msg, y.2.blind_inv⟩)) =
    (begin (ofVariant V) (ofKey P h) challenge random (parameters V ▸ salt) r).toOption.map fun s => (s.request, s) := by
  rcases random with _ | nonce
  · simp only [request, tokenKeyId h]; rfl
  cases V <;>
  · simp only [request, tokenKeyId h, sha256, Option.bind_eq_bind, Option.bind_some, Rfc9578Second.Public.begin, tokenInput,
      toOption_bind, toOption_map, toOption_orFail, Option.map_some, encodeInput (t := .blindRsa), Option.map_bind,
      Function.comp_def, Option.pure_def, toOption_pure, encodeRequest (t := .blindRsa), truncate]
    rfl

theorem respond {keys : List (PrivateKey × IssuerPublicKey)} (f : PrivateKey × IssuerPublicKey → Key × PrivateKey)
    (hf : ∀ k ∈ keys, ∃ h, f k = (ofKey k.2 h, k.1)) :
    (Rfc9578.BlindRSA.respond keys X).map (·.toList) = (Rfc9578Second.Public.respond (keys.map f) X).toOption := by
  have v := validate (t := .blindRsa) (X := X) (N := 256) (id := fun k : Key × PrivateKey => k.1.tokenKeyId) f
    fun k hk => by obtain ⟨h, e⟩ := hf k hk; rw [e]; exact tokenKeyId h
  simp only [Rfc9578.BlindRSA.respond, Rfc9578Second.Public.respond, toOption_bind, toOption_orFail, Option.bind_eq_bind, ← v]
  change ((Rfc9846.decode (Rfc9578.TokenRequest.read TokenType.blindRsa.first 256) X).bind _).map _ = _
  rcases Rfc9846.decode (Rfc9578.TokenRequest.read TokenType.blindRsa.first 256) X with _ | q; · rfl
  simp only [Option.bind_some]
  rcases e : Rfc9578.findKey token_key_id keys q.truncated_token_key_id with _ | k; · rfl
  obtain ⟨h, e⟩ := hf k (List.mem_of_find?_eq_some e)
  simp only [Option.bind_some, Option.map_some, e, ofKey]
  cases Rfc9474.BlindSign .. <;> rfl

theorem finalize (V s msg) : (Rfc9578.BlindRSA.finalize V P s X).map (ofToken (t := .blindRsa)) =
    (Pending.finalize ⟨ofVariant V, ofKey P h, ofInput s.token_input, msg, s.blind_inv⟩ X).toOption := by
  simp only [Rfc9578.BlindRSA.finalize, Pending.finalize, toOption_bind, toOption_orFail, parameters,
    encodeInput (t := .blindRsa), Option.bind_eq_bind, toOption_pure]
  rcases e : (Rfc9578Second.bytes TokenType.blindRsa.Nk).all X with _ | y
  · have : X.length ≠ Rfc9474.modulus_len P := fun l => by
      cases e.symm.trans ((all_eq_some (a := ⟨X.toArray, l.trans (modulus_len_eq P)⟩)).2 (bytes_eq_some.2 (by simp)))
    simp [Rfc9474.Finalize, this]
  · obtain rfl := bytes_eq_some.1 (all_eq_some.1 e)
    simp only [List.append_nil, Option.bind_some, ofKey]
    cases Rfc9474.Finalize .. <;> rfl

theorem valid (τ) : verify P τ ↔ Valid (ofKey P h) (ofToken τ) := by
  simp only [verify, encodeInput (t := .blindRsa)]; rfl

end Public

/-- 6.4: the check as printed is that of the variant with a salt. -/
theorem validFor (K τ) : Public.Valid K τ ↔ Public.ValidFor .pss K τ := .rfl

end Agree
end Standards.Rfc9578Second
