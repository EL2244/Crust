import Standards.Rfc7515
import Theorems.Rfc4648

/-! The encodings and serializations can be reversed, and what is created validates. -/
namespace Standards.Rfc7515
open Rfc4648

/-! ## Encodings -/

theorem UTF8.decode_eq_some {X s} : UTF8.decode X = some s ↔ UTF8 s = X := by
  have : UTF8 s = X ↔ s.toByteArray = ⟨(X.map .ofBitVec).toArray⟩ := by
    rw [UTF8, ByteArray.ext_iff, ← Array.toList_inj]
    exact ⟨fun e => by simp [← e, Function.comp_def], fun e => by simp [e, Function.comp_def]⟩
  rw [this, decode, String.fromUTF8?]; split
  · simp [String.fromUTF8, ← String.toByteArray_inj, eq_comm]
  · exact ⟨nofun, fun e => absurd (e ▸ s.isValidUTF8) ‹_›⟩

/-- A string of ASCII characters. -/
def IsASCII (s : String) : Prop := ∀ c ∈ s.toList, c.toNat < 128

theorem ASCII_eq_UTF8 {s} (h : IsASCII s) : ASCII s = UTF8 s := by
  rw [UTF8, ← String.utf8Encode_toList, ASCII, Rfc8032.ascii]
  unfold IsASCII at h; generalize s.toList = l at h
  induction l with
  | nil => rfl
  | cons c l ih =>
    have := h c (by simp)
    rw [List.utf8Encode_cons, List.utf8Encode_singleton, List.map_cons, ih fun c hc => h c (by simp [hc])]
    simp [String.utf8EncodeChar, show c.toNat ≤ 127 by omega, show c.val.toNat = c.toNat from rfl]; rfl

theorem ASCII_inj {s t} (hs : IsASCII s) (ht : IsASCII t) (e : ASCII s = ASCII t) : s = t := by
  rw [ASCII_eq_UTF8 hs, ASCII_eq_UTF8 ht] at e
  exact Option.some.inj ((UTF8.decode_eq_some.2 e).symm.trans (UTF8.decode_eq_some.2 rfl))

private theorem form (X : Bytes) : (∀ c ∈ (BASE64URL X).toList, c ∈ base64url.alphabet.toList) ∧
    (BASE64URL X).length = ceilDiv (8 * X.length) 6 ∧
    (base64url.encode X).toList = (BASE64URL X).toList ++ base64url.padding (BASE64URL X).length := by
  obtain ⟨C, hC, l, e⟩ := base64url.encode_form X
  have : (BASE64URL X).toList = C := by rw [BASE64URL, e, valid.2.1.takeWhile hC, String.toList_ofList]
  rw [← String.length_toList, this]; exact ⟨hC, l, e⟩

/-- 2: the characters are URL-safe ASCII, and the empty sequence gives the empty string. -/
theorem BASE64URL_safe (X : Bytes) : ∀ c ∈ (BASE64URL X).toList, c.toNat < 128 ∧ (c.isAlphanum ∨ c = '-' ∨ c = '_') :=
  fun c h => (by decide +kernel : ∀ c ∈ base64url.alphabet.toList, c.toNat < 128 ∧ (c.isAlphanum ∨ c = '-' ∨ c = '_')) c
    ((form X).1 c h)

theorem BASE64URL_eq_empty {X} : BASE64URL X = "" ↔ X = [] :=
  ⟨fun e => by have := (form X).2.1; simp [e, ceilDiv] at this; exact List.length_eq_zero_iff.1 (by omega),
    fun e => by subst e; decide +kernel⟩

private theorem not_mem (X : Bytes) : '.' ∉ (BASE64URL X).toList ∧ '=' ∉ (BASE64URL X).toList :=
  ⟨fun h => absurd (BASE64URL_safe X _ h).2 (by decide), fun h => absurd (BASE64URL_safe X _ h).2 (by decide)⟩

private theorem toList_padding {n p} (h : padding n = some p) : p.toList = base64url.padding n := by
  unfold padding at h
  split at h <;> simp at h <;> subst h <;>
    [rw [Encoding.padding, show _ - n = 0 from ?_]; rw [Encoding.padding, show _ - n = 2 from ?_];
      rw [Encoding.padding, show _ - n = 1 from ?_]] <;> first | rfl | (simp [base64url, ceilDiv]; omega)

/-- C: the padding is a function of the length. -/
theorem padding_BASE64URL (X : Bytes) : ∃ p, padding (BASE64URL X).length = some p ∧ base64url.encode X = BASE64URL X ++ p := by
  have ⟨_, l, e⟩ := form X
  obtain ⟨p, h⟩ : ∃ p, padding (BASE64URL X).length = some p := by
    unfold padding; split <;> simp at *; simp [ceilDiv] at l; omega
  exact ⟨p, h, by rw [← String.toList_inj, String.toList_append, e, toList_padding h]⟩

@[simp] theorem BASE64URL.decode_eq_some {s X} : decode s = some X ↔ BASE64URL X = s := by
  simp only [decode, Option.bind_eq_bind, Option.bind_eq_some_iff, guard_eq_some, valid.2.1.decode_eq_some, exists_const]
  refine ⟨fun ⟨h, p, hp, e⟩ => ?_, fun e => e ▸ ⟨(not_mem X).2, padding_BASE64URL X⟩⟩
  rw [BASE64URL, e, String.toList_append, toList_padding hp, List.takeWhile_append_of_pos
    (by intro c hc; simp; rintro rfl; exact h hc), Encoding.padding, List.takeWhile_replicate]
  simp

theorem BASE64URL_inj {X Y} (e : BASE64URL X = BASE64URL Y) : X = Y :=
  Option.some.inj ((BASE64URL.decode_eq_some.2 rfl).symm.trans (BASE64URL.decode_eq_some.2 e.symm))

@[simp] theorem sized_eq_some {n X Y} : sized n X = some Y ↔ Y.toList = X := by
  unfold sized; split
  · subst n; simp [← Vector.toList_inj, eq_comm]
  · exact ⟨nofun, fun e => absurd (e ▸ Vector.length_toList) ‹_›⟩

/-- C: the example. -/
theorem example_C : BASE64URL [3, 236, 255, 224, 193] = "A-z_4ME" := by decide +kernel

/-! ## The parts of a compact serialization -/

theorem parts_append (a b : String) : parts (a ++ "." ++ b) = parts a ++ parts b := by
  simp [parts, List.splitOn_append_cons_self]

theorem parts_BASE64URL (X : Bytes) : parts (BASE64URL X) = [BASE64URL X] := by
  simp [parts, List.splitOn_eq_singleton (not_mem X).1]

theorem intercalate_parts {s p} (h : parts s = p) : s.toList = ['.'].intercalate (p.map (·.toList)) := by
  simp [← h, parts, Function.comp_def, List.intercalate_splitOn]

theorem parts_pos (s : String) : 0 < (parts s).length := by
  simpa [parts] using List.length_pos_iff.2 (List.splitOn_ne_nil '.' s.toList)

theorem parts_eq_singleton {s} (h : (parts s).length = 1) : parts s = [s] := by
  obtain ⟨t, e⟩ := List.length_eq_one_iff.1 h
  simpa [e, List.intercalate, String.toList_inj, eq_comm] using intercalate_parts e

theorem encodedHeader_eq (h : Option String) : encodedHeader h = BASE64URL (UTF8 (h.getD "")) := by
  cases h; exacts [by decide +kernel, rfl]

/-- 2: the JWS Signing Input is ASCII, and it determines the protected header and the payload. -/
theorem JWS_Signing_Input_ascii (h P) : IsASCII (encodedHeader h ++ "." ++ BASE64URL P) := by
  intro c hc
  simp only [encodedHeader_eq, String.toList_append, List.mem_append] at hc
  rcases hc with (hc | hc) | hc
  exacts [(BASE64URL_safe _ c hc).1, by simp at hc; subst hc; decide, (BASE64URL_safe _ c hc).1]

theorem JWS_Signing_Input_inj {h h' P P'} (e : JWS_Signing_Input h P = JWS_Signing_Input h' P') :
    h.getD "" = h'.getD "" ∧ P = P' := by
  have e := congrArg parts (ASCII_inj (JWS_Signing_Input_ascii h P) (JWS_Signing_Input_ascii h' P') e)
  simp only [parts_append, encodedHeader_eq, parts_BASE64URL, List.singleton_append, List.cons.injEq] at e
  exact ⟨Option.some.inj ((UTF8.decode_eq_some.2 rfl).symm.trans (UTF8.decode_eq_some.2 (BASE64URL_inj e.1).symm)),
    BASE64URL_inj e.2.1⟩

/-- 3.3. -/
theorem example_input : JWS_Signing_Input "{\"typ\":\"JWT\",\x0d\n \"alg\":\"HS256\"}"
    (UTF8 "{\"iss\":\"joe\",\x0d\n \"exp\":1300819380,\x0d\n \"http://example.com/is_root\":true}") =
    ASCII ("eyJ0eXAiOiJKV1QiLA0KICJhbGciOiJIUzI1NiJ9." ++
      "eyJpc3MiOiJqb2UiLA0KICJleHAiOjEzMDA4MTkzODAsDQogImh0dHA6Ly9leGFtcGxlLmNvbS9pc19yb290Ijp0cnVlfQ") := by
  decide +kernel

/-! ## Header Parameters -/

theorem mapM_map {α β} {f : β → Option α} {g : α → β} {l : List α} (h : ∀ a ∈ l, f (g a) = some a) :
    (l.map g).mapM f = some l := by
  induction l <;> simp_all

theorem mapM_eq_some {α β} {f : α → Option β} {l l'} : l.mapM f = some l' ↔ List.Forall₂ (f · = some ·) l l' := by
  induction l generalizing l' <;> cases l' <;> simp_all [Option.bind_eq_some_iff]

theorem string?_eq_some {v : Json} {s} : v.string? = some s ↔ v = .string s := by cases v <;> simp [Json.string?]

/-- 4.1.6: a value is read exactly if it is the value for a chain. -/
theorem x5c.chain_eq_some {v c} : chain v = some c ↔ ∃ h, x5c c h = v := by
  have (l : List Json) : l.mapM (fun v => v.string? >>= base64.decode true) = some c ↔
      c.map (fun DER => .string (base64.encode DER)) = l := by
    rw [mapM_eq_some]
    induction l generalizing c with
    | nil => cases c <;> simp
    | cons v l ih =>
      cases c; · simp
      rw [List.forall₂_cons, ih]; simp [Option.bind_eq_some_iff, string?_eq_some, valid.1.decode_eq_some, eq_comm (a := v)]
  cases v <;> simp [chain, x5c, Json.array?, Option.filter_eq_some_iff, and_comm, ← this]

/-- 4.1.1: the value is an ASCII string. -/
theorem ascii?_eq_some {v : Json} {s} : v.ascii? = some s ↔ v = .string s ∧ IsASCII s := by
  cases v <;> simp [Json.ascii?, Json.string?, Option.filter_eq_some_iff, IsASCII]

/-- 4.1.9: the short form stands for the media type. -/
theorem mediaType_shorten {m : String} (h : '/' ∈ m.toList) : mediaType (shorten m) = m := by
  unfold shorten mediaType; dsimp only; split
  · rename_i c
    obtain ⟨⟨r, e⟩, n⟩ := c
    have : m.toList.drop "application/".toList.length = r := by rw [← e, List.drop_left]
    rw [this] at n ⊢
    rw [String.toList_ofList, if_yes n, ← String.toList_inj, String.toList_append, ← e]; simp
  · simp

theorem example_typ : shorten "application/example" = "example" ∧
    shorten "application/example;part=\"1/2\"" = "application/example;part=\"1/2\"" := by
  decide +kernel

variable {I : Implementation} {V : Validator}

/-- 4.1.11: a listed extension that is not understood is refused. -/
theorem crit.process_eq_none {defined header unprotected names name} (h : crit header = some (some names))
    (hn : name ∈ names) (hd : name ∉ defined) (hu : ¬I.understands name header) :
    process I defined header unprotected = none := by
  rw [Option.eq_none_iff_forall_ne_some]
  simp only [process, h, Option.bind_eq_bind, Option.bind_some, Ne, guard_eq_some]
  simp; intro a; exact absurd (a name hn) (by simp [*])

/-- The recipient understands the critical extensions in a header. -/
def Implementation.Understands (I : Implementation) (header : Object) : Prop :=
  ∀ names, crit header = some (some names) → ∀ name ∈ names, I.understands name header

theorem crit.process_of_produce {defined header unprotected} (h : produce defined header unprotected = some ())
    (hu : I.Understands header) : process I defined header unprotected = some () := by
  simp only [produce, process, Option.bind_eq_bind, Option.bind_eq_some_iff, guard_eq_some] at *
  obtain ⟨_ | names, e, a⟩ := h <;> refine ⟨_, e, ?_⟩ <;> simp_all [Implementation.Understands]

/-! ## Serializations -/

theorem JWS.ofCompact_eq_some {s jws} : ofCompact s = some jws ↔ jws.compact = some s ∧ (parts s).length = 3 := by
  constructor
  · unfold ofCompact; split <;> simp only [Option.some.injEq, reduceCtorEq, false_imp_iff]
    rintro rfl
    rename_i h
    simp [compact, h, ← String.toList_inj, intercalate_parts h, List.intercalate]
  · unfold compact; split <;> simp only [Option.some.injEq, reduceCtorEq, false_and, false_imp_iff]
    rintro ⟨rfl, l⟩
    rename_i payload «protected» signature
    have := parts_pos payload; have := parts_pos «protected»; have := parts_pos signature
    simp only [parts_append, List.length_append] at l
    rw [ofCompact, parts_append, parts_append, parts_eq_singleton (by omega), parts_eq_singleton (s := payload) (by omega),
      parts_eq_singleton (s := signature) (by omega)]; rfl

/-- The names in each unprotected header are unique. -/
def JWS.Unique (jws : JWS) : Prop := ∀ s ∈ jws.signatures, s.header.names.Nodup

theorem withDefault_object {o : Object} (h : o.names.Nodup) :
    (nonEmptyObject o).elim (some []) Json.nonEmptyObject? = some o := by
  cases o <;> simp_all [nonEmptyObject, Json.nonEmptyObject?, Json.object?]

theorem withDefault_eq_some {v : Option Json} {o} (h : v.elim (some []) Json.nonEmptyObject? = some o) :
    v = nonEmptyObject o := by
  rcases v with _ | v <;> [cases h; cases v] <;>
    simp_all [nonEmptyObject, Json.nonEmptyObject?, Json.object?, Option.filter_eq_some_iff]

private theorem Signature.ofMembers_members {s : Signature} (h : s.header.names.Nodup) (payload : Option Json) :
    (Object.names (member "payload" payload ++ s.members)).Nodup ∧ "signatures" ∉ s.members.names ∧
      ofMembers (member "payload" payload ++ s.members) = some s := by
  obtain ⟨_ | p, _ | ⟨a, o⟩, σ⟩ := s <;> cases payload <;>
    simp_all [members, member, nonEmptyObject, ofMembers, Object.optional, Object.withDefault, Object.required,
      Object.names, List.lookup, Json.string?, Json.object?, Json.nonEmptyObject?, Option.filter]

theorem lookup_member (name other : String) (v : Option Json) :
    (member name v).lookup other = if other = name then v else none := by
  cases v <;> simp [member, List.lookup]; split <;> simp_all

theorem mapM_string?_eq_some {v : Option Json} {s} : v.mapM Json.string? = some s ↔ v = s.map .string := by
  cases v <;> cases s <;> simp [Option.mapM, string?_eq_some]

/-- 7.2.1: an element that is read has the members that are written for it, and possibly additional ones. -/
theorem Signature.lookup_members {o s} (h : ofMembers o = some s) :
    ∀ name ∈ ["protected", "header", "signature"], o.lookup name = s.members.lookup name := by
  simp only [ofMembers, Object.optional, Object.withDefault, Object.required, Option.bind_eq_bind, Option.bind_eq_some_iff,
    Option.pure_def, Option.some.injEq, mapM_string?_eq_some, string?_eq_some] at h
  obtain ⟨_, a, _, b, _, ⟨_, c, rfl⟩, rfl⟩ := h
  simp [members, List.lookup_append, lookup_member, a, c, withDefault_eq_some b, List.lookup]

theorem JWS.ofGeneral_general {jws : JWS} (h : jws.Unique) :
    (Json.object jws.general).object? >>= ofGeneral = some jws := by
  have := mapM_map (f := fun v => v.object? >>= Signature.ofMembers) (g := fun s => Json.object s.members)
    (l := jws.signatures) fun s hs => by
      have := Signature.ofMembers_members (h s hs) none
      simp_all [member, Json.object?]
  simp_all [general, ofGeneral, Json.object?, Object.names, Object.required, List.lookup, Json.string?, Json.array?]

theorem JWS.ofFlattened_flattened {jws : JWS} {o} (h : jws.Unique) (e : jws.flattened = some o) :
    (Json.object o).object? >>= ofFlattened = some jws := by
  unfold flattened at e; split at e <;> simp at e
  rename_i payload s; subst e
  have := Signature.ofMembers_members (h s (by simp)) (some (.string payload))
  simp_all [member, ofFlattened, Json.object?, Object.names, Object.required, Json.string?, guard]

/-- A text represents a JWS in a serialization. -/
def JWS.Represents (I : Implementation) (jws : JWS) (t : String) : Serialization → Prop
  | .compact => jws.compact = some t ∧ (parts t).length = 3
  | .general => I.parse t = some (.object jws.general)
  | .flattened => ∃ o, jws.flattened = some o ∧ I.parse t = some (.object o)

theorem members_bind {α t o} {f : Object → Option α} {x} (r : I.parse t = some (.object o))
    (e : (Json.object o).object? >>= f = some x) (empty : f [] = none) : I.members (some t) >>= f = some x := by
  cases o <;> simp_all [Implementation.members, Json.nonEmptyObject?, Json.object?, Option.bind_eq_some_iff]

/-- 7.2.2: the serializations are processed identically. -/
theorem validate_eq {jws : JWS} {t s} (h : jws.Unique) (r : jws.Represents I t s) :
    validate I V s t = jws.validate I V := by
  cases s <;> simp only [validate, JWS.Represents] at *
  · rw [JWS.ofCompact_eq_some.2 r]; rfl
  · rw [members_bind r (JWS.ofGeneral_general h) rfl]; rfl
  · obtain ⟨o, e, r⟩ := r
    rw [members_bind r (JWS.ofFlattened_flattened h e) rfl]; rfl

/-! ## Producing and consuming -/

theorem decode_header {p : Option String} {h} :
    (∃ o, p.mapM BASE64URL.decode = some o ∧ o.mapM UTF8.decode = some h) ↔ p = h.map (encodedHeader ∘ some) := by
  cases p <;> cases h <;> simp [Option.mapM, encodedHeader, UTF8.decode_eq_some]; exact eq_comm

/-- 5.2 and A.1.2: the headers pass steps 2 to 5, and the signature is validated against the substring that was
received. -/
theorem validateSignature_eq_some {P s b} : validateSignature I V P s = some b ↔ ∃ h members header,
    s.protected = h.map (encodedHeader ∘ some) ∧ I.members h = some members ∧ JOSE_Header members s.header = some header ∧
    crit.process I registered header s.header = some () ∧ (b ↔ ∃ a σ, alg header = some a ∧ BASE64URL σ = s.signature ∧
      V header a (ASCII (s.protected.getD "" ++ "." ++ BASE64URL P)) σ) := by
  simp only [validateSignature, Option.bind_eq_bind, Option.bind_eq_some_iff, ← decode_header, Option.pure_def,
    Option.some.injEq]
  have (o h j) (a : s.protected.mapM BASE64URL.decode = some o) (b' : o.mapM UTF8.decode = some h) :
      ((BASE64URL.decode s.signature).any fun σ => (alg j).any fun a => V j a (JWS_Signing_Input h P) σ) = b ↔
      (b ↔ ∃ a σ, alg j = some a ∧ BASE64URL σ = s.signature ∧
        V j a (ASCII (s.protected.getD "" ++ "." ++ BASE64URL P)) σ) := by
    rw [show JWS_Signing_Input h P = ASCII (s.protected.getD "" ++ "." ++ BASE64URL P) by
      rw [decode_header.1 ⟨o, a, b'⟩]; cases h <;> rfl, eq_comm, Bool.eq_iff_iff]
    simp only [Option.any_eq_true, BASE64URL.decode_eq_some]; grind
  constructor
  · rintro ⟨o, a, h, b, m, c, j, d, _, e, v⟩
    exact ⟨h, m, j, ⟨o, a, b⟩, c, d, e, (this o h j a b).1 v⟩
  · rintro ⟨h, m, j, ⟨o, a, b⟩, c, d, e, v⟩
    exact ⟨o, a, h, b, m, c, j, d, (), e, (this o h j a b).2 v⟩

/-- 5.2: the result has one entry for each signature, and one of them is a success. -/
theorem JWS.validate_eq_some {jws : JWS} {P l} : jws.validate I V = some (P, l) ↔ BASE64URL P = jws.payload ∧
    List.Forall₂ (validateSignature I V P · = some ·) jws.signatures l ∧ true ∈ l := by
  simp only [validate, Option.bind_eq_bind, Option.bind_eq_some_iff, BASE64URL.decode_eq_some, mapM_eq_some,
    guard_eq_some, Option.pure_def, Option.some.injEq, Prod.mk.injEq]; grind

/-- 4, 4.1.11 and E: in a valid JWS, no JOSE Header has duplicate names or an extension that is listed and not
understood. -/
theorem JWS.header_of_validate {jws : JWS} {x} (e : jws.validate I V = some x) : ∀ s ∈ jws.signatures, ∃ h members,
    s.protected = h.map (encodedHeader ∘ some) ∧ I.members h = some members ∧ (members ++ s.header).names.Nodup ∧
    ∀ names, crit (members ++ s.header) = some (some names) →
      ∀ name ∈ names, name ∈ registered ∨ I.understands name (members ++ s.header) := by
  intro s hs
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hs
  have all := (validate_eq_some.1 e).2.1
  obtain ⟨h, m, j, a, b, c, d, -⟩ := validateSignature_eq_some.1 (all.get hi (all.length_eq ▸ hi))
  simp only [JOSE_Header, Json.object?, Option.ite_none_right_eq_some, Option.some.injEq, List.get_eq_getElem] at a c d
  refine ⟨h, m, a, b, c.1, fun names hn name hname => by_contra fun n => ?_⟩
  rw [c.2] at hn n
  rw [crit.process_eq_none hn hname (not_or.1 n).1 (not_or.1 n).2] at d; cases d

theorem computeSignature_eq_some {P op s} : computeSignature I P op = some (some s) ↔ ∃ members header a σ,
    I.members op.JWS_Protected_Header = some members ∧ JOSE_Header members op.JWS_Unprotected_Header = some header ∧
    crit.produce registered header op.JWS_Unprotected_Header = some () ∧ alg header = some a ∧
    op.sign a (JWS_Signing_Input op.JWS_Protected_Header P) = some (some σ) ∧
    s = ⟨op.JWS_Protected_Header.map (encodedHeader ∘ some), op.JWS_Unprotected_Header, BASE64URL σ⟩ := by
  unfold computeSignature; split
  · rename_i a h
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h ⊢
    obtain ⟨m, hm, j, hj, _, c, ha⟩ := h
    constructor
    · rintro ⟨_ | σ, e, r⟩ <;> simp at r
      exact ⟨m, j, a, σ, hm, hj, c, ha, e, r.symm⟩
    · rintro ⟨m', j', a', σ, hm', hj', -, ha', e, rfl⟩
      obtain rfl : m = m' := by simp_all
      obtain rfl : j = j' := by simp_all
      obtain rfl : a = a' := by simp_all
      exact ⟨_, e, rfl⟩
  · rename_i h
    refine ⟨nofun, fun ⟨m, j, a, _, hm, hj, c, ha, _⟩ => (h a ?_).elim⟩
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff]
    exact ⟨m, hm, j, hj, (), c, ha⟩

/-- 7.2.1: the JWS Signature is the one that the compact serialization has for the same protected header. -/
theorem signature_eq_compact {P h u sign s s'} (e : computeSignature I P ⟨h, u, sign⟩ = some (some s))
    (e' : computeSignature I P ⟨h, [], sign⟩ = some (some s')) : s.signature = s'.signature := by
  obtain ⟨m, j, a, σ, hm, hj, -, ha, hσ, rfl⟩ := computeSignature_eq_some.1 e
  obtain ⟨m', j', a', σ', hm', hj', -, ha', hσ', rfl⟩ := computeSignature_eq_some.1 e'
  obtain rfl : m = m' := by simp_all
  simp only [JOSE_Header, Json.object?, Option.ite_none_right_eq_some, Option.some.injEq, List.append_nil] at hj hj'
  obtain rfl : a = a' := by
    simp only [alg, Object.required, ← hj.2, ← hj'.2, List.lookup_append] at ha ha'
    cases e : m.lookup "alg" <;> rw [e] at ha ha' <;> simp_all
  simp_all

/-- The recipient understands the header, and the validator accepts what the operation computes for its "alg". -/
def Operation.Accepted (op : Operation) (I : Implementation) (V : Validator) : Prop :=
  ∀ members header, I.members op.JWS_Protected_Header = some members →
    JOSE_Header members op.JWS_Unprotected_Header = some header →
    I.Understands header ∧ ∀ a ∈ alg header, ∀ M σ, op.sign a M = some (some σ) → V header a M σ

/-- 5.1 and 5.2: all validations succeed. The components have no periods, and their names are unique. -/
theorem validate_create {P ops jws} (e : create I P ops = some (some jws)) (ne : ops ≠ [])
    (h : ∀ op ∈ ops, op.Accepted I V) :
    jws.validate I V = some (P, .replicate ops.length true) ∧ jws.Unique ∧
      ∀ t, jws.compact = some t → (parts t).length = 3 := by
  simp only [create, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq,
    Option.map_eq_some_iff] at e
  obtain ⟨l, hl, ss, hs, rfl⟩ := e
  have all : List.Forall₂ (fun op s => computeSignature I P op = some (some s)) ops ss := by
    clear h ne
    induction ops generalizing l ss <;> cases l <;> cases ss <;> simp_all [Option.bind_eq_some_iff]
  have each (s) (hs : s ∈ ss) : validateSignature I V P s = some true ∧ s.header.names.Nodup ∧
      (parts s.signature).length = 1 ∧ ∀ p ∈ s.protected, (parts p).length = 1 := by
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hs
    have hi' := all.length_eq ▸ hi
    obtain ⟨m, j, a, σ, hm, hj, c, ha, hσ, e⟩ := computeSignature_eq_some.1 (all.get hi' hi)
    have ⟨u, v⟩ := h _ (List.get_mem ..) m j hm hj
    rw [List.get_eq_getElem] at e
    refine e ▸ ⟨validateSignature_eq_some.2 ⟨_, m, j, rfl, hm, hj, crit.process_of_produce c u,
      iff_of_true rfl ⟨a, σ, ha, rfl, ?_⟩⟩, ?_,
      by simp [parts_BASE64URL], by simp [encodedHeader, parts_BASE64URL]⟩
    · convert v a ha _ σ hσ using 2; unfold JWS_Signing_Input; cases Operation.JWS_Protected_Header _ <;> rfl
    · simp only [JOSE_Header, Json.object?, Option.ite_none_right_eq_some, Object.names, List.map_append] at hj
      exact hj.1.of_append_right
  refine ⟨?_, fun s hs => (each s hs).2.1, fun t ht => ?_⟩
  · refine JWS.validate_eq_some.2 ⟨rfl, List.forall₂_of_length_eq_of_get (by simp [all.length_eq]) fun i hi _ => ?_,
      by simpa using ne⟩
    simpa using (each _ (List.get_mem _ ⟨i, hi⟩)).1
  · unfold JWS.compact at ht; split at ht <;> simp at ht
    rename_i e; cases e; subst ht
    have := (each _ List.mem_cons_self).2.2
    simp_all [parts_append, parts_BASE64URL]

/-! ## Detached content -/

theorem reinsert_detach {jws : JWS} {P} (h : jws.payload = BASE64URL P) :
    (∀ t, jws.compact = some t → (parts t).length = 3 → detachCompact jws >>= (reinsertCompact · P) = some jws) ∧
    reinsertJSON (detachJSON jws.general) P = jws.general ∧
    ∀ o, jws.flattened = some o → reinsertJSON (detachJSON o) P = o := by
  refine ⟨fun t e l => ?_, by simp [reinsertJSON, detachJSON, JWS.general, h], fun o e => ?_⟩
  · unfold JWS.compact at e; split at e <;> simp at e
    rename_i payload «protected» signature; subst e
    have := parts_pos payload; have := parts_pos «protected»; have := parts_pos signature
    have := JWS.ofCompact_eq_some (jws := ⟨"", [⟨«protected», [], signature⟩]⟩).2
      ⟨rfl, by simp only [parts_append, List.length_append, show (parts "").length = 1 by decide +kernel] at *; omega⟩
    simp_all [detachCompact, reinsertCompact, JWS.compact]
  · unfold JWS.flattened at e; split at e <;> simp at e
    rename_i payload s; subst e
    obtain ⟨_ | _, _ | _, _⟩ := s <;> simp_all [reinsertJSON, detachJSON, Signature.members, member, nonEmptyObject]

end Standards.Rfc7515
