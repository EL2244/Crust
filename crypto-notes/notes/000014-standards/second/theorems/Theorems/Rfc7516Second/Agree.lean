import Standards.Rfc7516
import Theorems.Rfc7515Second.Agree
import Theorems.Rfc7516Second.Mathematics

/-! # RFC 7516: the two texts agree -/
namespace Standards.Rfc7516Second.Agree
open Rfc7515Second Rfc7515Second.Agree Format Given
variable {α β γ : Type} {n : ℕ}

/-! ## 2 -/

/-- An algorithm of this text in the first, and a mode of the first in this text. -/
abbrev content (E : ContentEncryption) : Rfc7516.ContentEncryption :=
  ⟨E.keyLength, E.ivLength, fun K IV A P => (E.encrypt K IV A P).toOption, fun K IV A C T => (E.decrypt K IV A C T).toOption⟩

def cipher (f : Bytes → Option Bytes) : Cipher := fun X => require .invalid (f X)

def mode : Rfc7516.KeyManagementMode n → KeyManagement
  | .keyEncryption f => .keyEncryption (cipher f)
  | .keyWrapping f => .keyWrapping (cipher f)
  | .directKeyAgreement K => .directKeyAgreement (require .invalid (K.map (·.toList)))
  | .keyAgreementWithKeyWrapping (k := k) K f => .keyAgreementWithKeyWrapping (require .invalid (K.map (·.toList)))
      fun K => cipher fun X => Rfc7515.sized k K >>= (f · X)
  | .directEncryption K => .directEncryption K

/-! ## 4.1 -/

theorem defined_eq : Rfc7516.registered = defined := rfl

/-! ## 4.1.2 -/

/-- The tables have the same algorithms, and the first has ASCII names only. -/
structure SameAlgorithms (A : Algorithms) (A₁ : Rfc7516.Algorithms) : Prop where
  enc : ∀ s, A₁.enc s = (ascii.read s >>= A.enc).map content
  zip : ∀ s, A.zip s = (if s = "DEF" then some A₁.DEFLATE else A₁.otherZip s).map fun c => ⟨c.compress, c.uncompress⟩

variable [Given] {A : Algorithms} {A₁ : Rfc7516.Algorithms}

omit [Given] in
theorem ascii_of_enc {h name} (e : Rfc7516.enc h = some name) : (ascii.read name).isSome := by
  obtain ⟨v, -, e⟩ := then_eq_some.1 e
  have := of_decide_eq_true (Option.filter_eq_some_iff.1 e).2
  simp only [ascii]; generalize name.toList = l at this
  induction l <;> simp_all [Option.isSome_iff_exists, Option.bind_eq_some_iff]

theorem encryption_eq (same : SameAlgorithms A A₁) (h : Object J) :
    (A.encryption h).toOption.map content = Rfc7516.enc h.val >>= A₁.enc := by
  simp [Algorithms.encryption, algorithm_eq, Rfc7516.enc, funext same.enc, Option.bind_assoc, Option.map_bind]

/-! ## 4.1.3 -/

theorem compression_eq (same : SameAlgorithms A A₁) (m U) : Rfc7516.zip A₁ m U >>= (fun c =>
    some (c.elim ⟨id, some⟩ fun c => ⟨c.compress, c.uncompress⟩)) =
      (do guard ("zip" ∉ Rfc7515.Object.names U); (A.compression m).toOption) := by
  simp only [Rfc7516.zip, Algorithms.compression, toOption_require, Rfc7515Second.optional, Rfc7515.Object.optional, bind_assoc, Json.string]
  refine congrArg _ (funext fun _ => ?_)
  rcases m.lookup "zip" with _ | v; · rfl
  cases v <;> try rfl
  simp only [Option.mapM_some, Rfc7515.Json.string?, Option.bind_eq_bind, Option.bind_some, Option.map_eq_map,
    Option.map_some, Option.elim, same.zip]
  split
  · rfl
  next h => simp [if_no h, Option.map_eq_bind, Option.bind_assoc]

/-! ## 4 -/

theorem accept_bind {H : Shared J} {S own} {f : Object J → Option α} {g : Members J → Option α}
    {check : Members J → Option Unit} (e : ∀ h, f h = g h.val)
    (c : ∀ h, (S.check defined [H.unprotectedHeader, own] h).toOption = check h.val) :
    (H.accept S own).toOption >>= f = (do
      let m ← I.members H.protectedHeader
      let h ← Rfc7515.JOSE_Header m (H.unprotectedHeader.val ++ own.val)
      check h
      guard ("zip" ∉ Rfc7515.Object.names (H.unprotectedHeader.val ++ own.val))
      g h) := by
  have zip : (∀ u ∈ [H.unprotectedHeader, own], (u.val.lookup "zip").isNone) ↔
      "zip" ∉ Rfc7515.Object.names (H.unprotectedHeader.val ++ own.val) := by
    simp only [mem_names, List.lookup_append, List.forall_mem_cons]
    cases List.lookup "zip" H.unprotectedHeader.val <;> cases List.lookup "zip" own.val <;> simp
  simp only [Shared.accept, toOption_bind, bind_assoc, toOption_ensure, toOption_pure, c, zip]
  simpa using joseHeader_bind (U := [H.unprotectedHeader, own]) (g := fun h => do
    check h
    guard ("zip" ∉ Rfc7515.Object.names (H.unprotectedHeader.val ++ own.val))
    g h) fun h => by simp [e]

/-! ## 7.1 -/

/-- The serialized values of the first text. -/
def recipient (r : Recipient J) : Rfc7516.Recipient := ⟨r.header.val, Rfc7515.BASE64URL r.encryptedKey⟩

def present (aad : Bytes) : Option Bytes := if aad = [] then none else some aad

def jwe (j : JWE J) : Rfc7516.JWE where
  «protected» := j.protectedHeader.map fun P => Rfc7515.encodedHeader (some P)
  unprotected := j.unprotectedHeader.val
  recipients := j.recipients.map recipient
  aad := (present j.aad).map Rfc7515.BASE64URL
  iv := Rfc7515.BASE64URL j.iv
  ciphertext := Rfc7515.BASE64URL j.ciphertext
  tag := Rfc7515.BASE64URL j.tag

omit [Given] in
theorem compact_write_eq (c : Compact) : (jwe ⟨c.content, [⟨.empty, c.encryptedKey⟩]⟩).compact = some (compact.write c) := by
  have : compact.write c = ascii.write (BASE64URL (UTF8 c.protectedHeader) ++ [period] ++ BASE64URL c.encryptedKey ++
      [period] ++ BASE64URL c.iv ++ [period] ++ BASE64URL c.ciphertext ++ [period] ++ BASE64URL c.tag) := by
    simp [compact, segments, comp, periods, each, length, List.intercalate]
  simp only [this, ascii_append, ← BASE64URL_eq, ← period_eq]; rfl

omit [Given] in
theorem ofCompact_write (c : Compact) :
    Rfc7516.JWE.ofCompact (compact.write c) = some (jwe ⟨c.content, [⟨.empty, c.encryptedKey⟩]⟩) := by
  rw [Rfc7516.JWE.ofCompact, (parts_iff (s := compact.write c)
    (l := [UTF8 c.protectedHeader, c.encryptedKey, c.iv, c.ciphertext, c.tag])).2 ⟨by simp, rfl⟩]
  simp only [jwe, recipient, Compact.content, Rfc7515.encodedHeader, BASE64URL_eq, List.map, Option.map]; rfl

/-! ## 7.2.1 -/

omit [Given] in
theorem eq_empty {X} : Rfc7515.BASE64URL X = "" ↔ X = [] :=
  ⟨fun e => Option.some.inj ((decode_eq_some.2 e.symm).symm.trans (by decide +kernel)), by rintro rfl; decide +kernel⟩

theorem octets_write (name X) :
    (octets name).write X = Rfc7515.member name (Rfc7516.nonEmptyString (Rfc7515.BASE64URL X)) ∧
    (octets name).write X = Rfc7515.member name (((present X).map Rfc7515.BASE64URL).map .string) := by
  simp only [octets, unlessEmpty, comp, Function.comp, Rfc7516.nonEmptyString, eq_empty, present, List.isEmpty_iff]
  split <;> simp [Rfc7515Second.optional, required, encoded_write, Rfc7515.member]

theorem recipient_write (r) : Recipient.members.write r = (recipient r).members := by
  simp only [Recipient.members, unprotected_write, (octets_write ..).1]; rfl

/-- The texts write the same members. The first puts those for the recipients after "unprotected". -/
theorem members_perm (j : JWE J) (m) : (Content.members.write j.toContent ++ m).Perm ((jwe j).members m) := by
  simp only [Content.members, Rfc7516.JWE.members, jwe, protected_write, unprotected_write, required, encoded_write,
    (octets_write "aad" _).2, (octets_write "iv" _).1, (octets_write "tag" _).1, List.append_assoc]
  refine .append_left _ (.append_left _ ?_)
  simp only [← List.append_assoc _ _ m]; exact List.perm_append_comm

theorem general_eq (j : JWE J) : ∃ m, general j = .object m ∧ m.Perm (jwe j).general := by
  refine ⟨_, rfl, .trans (members_perm j _) (.of_eq ?_)⟩
  simp [required, comp, each, recipient_write, jwe, Rfc7516.JWE.general, record, Json.members, Json.array, Function.comp_def]

theorem unprotected_iff {name} {m : Members J} {U} : (unprotected name).read m = some U ↔
    Rfc7515.Object.withDefault m name Rfc7515.Json.nonEmptyObject? [] = some U.val := by
  rw [← unprotected_read]; cases (unprotected name).read m <;> simp [Subtype.val_inj]

theorem octets_iff {name} {m : Members J} {X} : (octets name).read m = some X ↔
    Rfc7515.Object.withDefault m name Rfc7516.nonEmptyString? "" = some (Rfc7515.BASE64URL X) := by
  simp only [octets, unlessEmpty, comp, Rfc7515Second.optional, Rfc7515.Object.withDefault, encoded_eq]
  rcases m.lookup name with _ | v
  · simp [eq_comm (a := ""), eq_empty, eq_comm (a := [])]
  · cases v <;> simp [Rfc7516.nonEmptyString?, Rfc7515.Json.string?, Rfc7515.Json.octets?, Option.bind_eq_some_iff,
      decode_eq_some, Option.filter_eq_some_iff, eq_empty]

theorem aad_iff {m : Members J} {X} : (octets "aad").read m = some X ↔
    Rfc7515.Object.optional m "aad" Rfc7516.nonEmptyString? = some ((present X).map Rfc7515.BASE64URL) := by
  simp only [octets_iff, Rfc7515.Object.withDefault, Rfc7515.Object.optional, present]
  rcases m.lookup "aad" with _ | v
  · simp [eq_comm (a := ""), eq_empty]
  · by_cases h : X = [] <;> simp [Rfc7516.nonEmptyString?, Option.filter_eq_some_iff, eq_empty, h]

theorem protected_iff {m : Members J} {P} : «protected».read m = some P ↔
    Rfc7515.Object.optional m "protected" Rfc7515.Json.string? = some (P.map fun P => Rfc7515.encodedHeader (some P)) := by
  simp only [«protected», Rfc7515Second.optional, Rfc7515.Object.optional]
  rcases m.lookup "protected" with _ | v <;> cases P <;> simp [(encoded_bijective lawful).comp utf8_bijective _]
  exact .trans (by rw [show (encoded ≫ utf8).write _ = _ from encoded_write _]; rfl) (lawful.string ..).symm

theorem required_iff {name} {m : Members J} {X} : (required name encoded).read m = some X ↔
    Rfc7515.Object.required m name Rfc7515.Json.string? = some (Rfc7515.BASE64URL X) := by
  simp [required, Rfc7515.Object.required, encoded_eq, Rfc7515.Json.octets?, Option.bind_eq_some_iff, decode_eq_some]

/-! ## 7.2.2 -/

theorem flattened_eq (c : Content J) (r) :
    ∃ m m₁, flattened c r = .object m ∧ (jwe ⟨c, [r]⟩).flattened = some m₁ ∧ m.Perm m₁ :=
  ⟨_, _, rfl, rfl, recipient_write r ▸ members_perm ⟨c, [r]⟩ _⟩

/-! ## 5 -/

omit [Given] in
theorem additionalData_eq (P aad) : Rfc7516.AAD P (present aad) = additionalData P aad := by
  simp only [present, additionalData]; split <;>
    simp only [Rfc7516.AAD, encodedHeader_eq, BASE64URL_eq, period_eq, ← ascii_append, ASCII_eq] <;> simp

omit [Given] in
theorem send_mode (m : Rfc7516.KeyManagementMode n) (r) : ((mode m).send r).toOption = Rfc7516.encryptKey r m := by
  rcases m with f | f | (_ | K) | ⟨_ | K, f⟩ | K <;> cases r <;>
    simp [mode, KeyManagement.send, KeyManagement.effect, Rfc7516.encryptKey, cipher, sized, sized_eq, Option.map_eq_bind]

omit [Given] in
theorem receive_mode (m : Rfc7516.KeyManagementMode n) (s X) :
    ((mode m).receive s X).toOption = Rfc7516.decryptKey s X m := by
  rcases m with f | f | (_ | K) | ⟨_ | K, f⟩ | K <;>
    simp [mode, KeyManagement.receive, KeyManagement.effect, Rfc7516.decryptKey, cipher, sized_eq, sized]

/-- What a mode does with a CEK of `n` octets, in either text, and the steps that depend on it. -/
abbrev Effect (n : ℕ) := Vector Byte n ⊕ (Bytes → Option Bytes)

def effect (n : ℕ) (m : Result KeyManagement) : Option (Effect n) :=
  (m >>= (·.effect)).toOption >>= Sum.elim (.inl <$> Rfc7515.sized n ·) fun f => some (.inr fun X => (f X).toOption)

def effect₁ : Rfc7516.KeyManagementMode n → Option (Effect n)
  | .keyEncryption f | .keyWrapping f => some (.inr f)
  | .directKeyAgreement K => .inl <$> K
  | .keyAgreementWithKeyWrapping K f => (.inr ∘ f) <$> K
  | .directEncryption K => some (.inl K)

omit [Given] in
theorem send_congr {m m₁} (e : effect n m = m₁ >>= effect₁) (r) :
    m₁ >>= Rfc7516.encryptKey r = (m >>= (·.send r)).toOption := by
  let S : Effect n → Option (Vector Byte n × Bytes) := Sum.elim (fun K => some (K, [])) fun f => do
    let K ← r
    return (K, ← f K)
  have (m₁ : Rfc7516.KeyManagementMode n) : Rfc7516.encryptKey r m₁ = effect₁ m₁ >>= S := by
    rcases m₁ with f | f | (_ | K) | ⟨_ | K, f⟩ | K <;> cases r <;> rfl
  rw [funext this, ← bind_assoc, ← e]
  simp only [effect, KeyManagement.send, ← bind_assoc (x := m), toOption_bind (m >>= _), bind_assoc (x := Except.toOption _)]
  refine congrArg _ (funext fun x => ?_)
  cases x <;> simp [S, sized, sized_eq, Option.map_eq_bind, Option.bind_assoc]

omit [Given] in
theorem receive_congr {m m₁} (e : effect n m = m₁ >>= effect₁) (s X) :
    m₁ >>= Rfc7516.decryptKey s X = (m >>= (·.receive s X)).toOption := by
  let S : Effect n → Option (Vector Byte n) := Sum.elim (fun K => do guard (X = []); return K) fun f =>
    (f X >>= Rfc7515.sized n) <|> s
  have (m₁ : Rfc7516.KeyManagementMode n) : Rfc7516.decryptKey s X m₁ = effect₁ m₁ >>= S := by
    rcases m₁ with f | f | (_ | K) | ⟨_ | K, f⟩ | K <;> rfl
  rw [funext this, ← bind_assoc, ← e]
  simp only [effect, KeyManagement.receive, ← bind_assoc (x := m), toOption_bind (m >>= _),
    bind_assoc (x := Except.toOption _)]
  refine congrArg _ (funext fun x => ?_)
  cases x <;> simp [S, sized, sized_eq, Option.map_eq_bind, Option.bind_assoc]
  split <;> simp

omit [Given] in
theorem common_eq [DecidableEq α] : Rfc7516.shared (α := α) = common := by
  funext l; cases l <;> simp [Rfc7516.shared, common, Option.filter]

omit [Given] in
theorem mapM_eq_some {f : α → Option β} {g} {l : List α} (h : ∀ x ∈ l, f x = some (g x)) : l.mapM f = some (l.map g) := by
  induction l <;> simp_all

omit [Given] in
theorem mapM_eq_none {f : α → Option β} {l : List α} {x} (hx : x ∈ l) (h : f x = none) : l.mapM f = none := by
  induction hx <;> simp_all

omit [Given] in
theorem mapM_cases (f : α → Option β) (l : List α) : (l.mapM f = none ∧ ∃ x ∈ l, f x = none) ∨
    ∃ l' : List (α × β), l = l'.map (·.1) ∧ l.mapM f = some (l'.map (·.2)) ∧ ∀ y ∈ l', f y.1 = some y.2 := by
  induction l with
  | nil => exact .inr ⟨[], rfl, rfl, nofun⟩
  | cons a l ih =>
    rcases e : f a with _ | b
    · exact .inl ⟨mapM_eq_none (.head _) e, a, .head _, e⟩
    rcases ih with ⟨-, x, hx, h⟩ | ⟨l, rfl, h, all⟩
    · exact .inl ⟨mapM_eq_none (.tail _ hx) h, x, .tail _ hx, h⟩
    · exact .inr ⟨(a, b) :: l, rfl, by rw [List.mapM_cons, e, h]; rfl, by simpa [e] using all⟩

omit [Given] in
theorem common_mapM [DecidableEq β] {f : α → Option β} {l : List α} {b} :
    (l.mapM f >>= common) = some b ↔ l ≠ [] ∧ ∀ x ∈ l, f x = some b := by
  rcases mapM_cases f l with ⟨e, x, hx, h⟩ | ⟨l, rfl, e, all⟩ <;> rw [e]
  · exact iff_of_false nofun fun c => by simpa [h] using c.2 x hx
  · simp only [some_then, common_eq_some, ne_eq, List.map_eq_nil_iff, List.forall_mem_map]
    exact and_congr_right fun _ => forall₂_congr fun y hy => by simp [all y hy]

theorem accept_iff {H : Shared J} {S own m} {check : Members J → Members J → Option Unit}
    (c : ∀ h, (S.check defined [H.unprotectedHeader, own] h).toOption = check h.val (H.unprotectedHeader.val ++ own.val))
    (hm : I.members H.protectedHeader = some m) {h} : (·.val) <$> (H.accept S own).toOption = some h ↔
      Rfc7515.JOSE_Header m (H.unprotectedHeader.val ++ own.val) = some h ∧
      check h (H.unprotectedHeader.val ++ own.val) = some () ∧
      "zip" ∉ Rfc7515.Object.names H.unprotectedHeader.val ∧ "zip" ∉ Rfc7515.Object.names own.val := by
  have := accept_bind (H := H) (f := fun h => some h.val) (g := some) (check := (check · _)) (fun _ => rfl) c
  rw [map_eq_pure_bind]
  refine (Eq.congr_left this).trans ?_
  simp only [hm, some_then, then_eq_some, guard_eq_some, exists_const, Option.some.injEq, Rfc7515.Object.names,
    List.map_append, List.mem_append, not_or]
  exact ⟨fun ⟨_, a, _, b, c, e⟩ => e ▸ ⟨a, b, c⟩, fun ⟨a, b, c⟩ => ⟨_, a, _, b, c, rfl⟩⟩

theorem members_of_accept {H : Shared J} {S own h} (e : (H.accept S own).toOption = some h) :
    ∃ m, I.members H.protectedHeader = some m ∧ (parse H.protectedHeader).toOption = some m := by
  simp only [Shared.accept, toOption_bind, then_eq_some, ← eq_ok] at e
  obtain ⟨h, a, -⟩ := e
  obtain ⟨m, b, c⟩ := joseHeader_eq_ok.1 a
  obtain ⟨m', d, e⟩ := joseHeader_iff.1 a
  simp only [Rfc7515.JOSE_Header, Rfc7515.Json.object?, Option.ite_none_right_eq_some, Option.some.injEq, c] at e
  exact ⟨m', d, by rw [b, List.append_cancel_right e.2]; rfl⟩

omit [Given] in
theorem not_mem_names {U : Members J} {l : List (Members J × α)} : "zip" ∉ Rfc7515.Object.names (U ++ l.flatMap (·.1)) ↔
    "zip" ∉ Rfc7515.Object.names U ∧ ∀ x ∈ l, "zip" ∉ Rfc7515.Object.names x.1 := by
  simp only [Rfc7515.Object.names, List.map_append, List.mem_append, not_or, List.map_flatMap, List.mem_flatMap,
    not_exists, not_and]

/-! ## 5.2 -/

/-- The header has these values of "alg" and "enc". -/
def Names (h : Object J) (alg : String) : Prop := Rfc7515.alg h.val = some alg ∧ ∃ enc, algorithm h "enc" = .ok enc

/-- The first text's key management refuses other names than ASCII strings, and yields the same CEK on these. -/
def SameReceive (K : Keying J) (K₁ : Rfc7516.KeyManagement) : Prop :=
  ∀ (h : Object J) alg, Names h alg → ∀ n s X, K₁ h.val alg n >>= Rfc7516.decryptKey s X =
    ascii.read alg >>= fun a => (K a h n >>= (·.receive s X)).toOption

variable {K : Keying J} {K₁ : Rfc7516.KeyManagement} {substitute : (n : ℕ) → RBG n}
  {substitutes : (n : ℕ) → ℕ → RBG n}

/-- The plaintext and the outcomes, in the form of the first text. -/
def summary (outcomes : List (Result Bytes)) : Option (Bytes × List Bool) :=
  (outcomes.findSome? (·.toOption)).map (·, outcomes.map (·.isOk))

theorem recipient_eq (sameA : SameAlgorithms A A₁) (sameK : SameReceive K K₁) (c : Content J) (r : Recipient J) :
    (c.decrypt A support K substitute r).toOption = (do
      let members ← I.members c.protectedHeader
      let header ← Rfc7515.JOSE_Header members (c.unprotectedHeader.val ++ r.header.val)
      Rfc7515.crit.process I Rfc7516.registered header (c.unprotectedHeader.val ++ r.header.val)
      let E ← A₁.enc (← Rfc7516.enc header)
      let compression ← Rfc7516.zip A₁ header (c.unprotectedHeader.val ++ r.header.val)
      let mode ← K₁ header (← Rfc7515.alg header) E.keyLength
      let CEK ← Rfc7516.decryptKey (substitute _) r.encryptedKey mode
      let M ← E.decrypt CEK (← Rfc7515.sized _ c.iv) (additionalData c.protectedHeader c.aad) c.ciphertext c.tag
      compression.elim M (·.uncompress M)) := by
  rw [Content.decrypt, toOption_bind, accept_bind (g := fun header => do
      let E ← A₁.enc (← Rfc7516.enc header)
      let compression ← Rfc7516.zip A₁ header []
      let mode ← K₁ header (← Rfc7515.alg header) E.keyLength
      let CEK ← Rfc7516.decryptKey (substitute _) r.encryptedKey mode
      let M ← E.decrypt CEK (← Rfc7515.sized _ c.iv) (additionalData c.protectedHeader c.aad) c.ciphertext c.tag
      compression.elim M (·.uncompress M))
    (check := fun h => Rfc7515.crit.process I defined h (c.unprotectedHeader.val ++ r.header.val)) _ (by simp [check_support])]
  · by_cases z : "zip" ∈ Rfc7515.Object.names (c.unprotectedHeader.val ++ r.header.val)
    · simp only [Rfc7516.zip, guard_then, defined_eq, z, not_true, ite_false, none_then, Option.bind_eq_bind,
        Option.bind_fun_none]
    · have : "zip" ∉ Rfc7515.Object.names [] := List.not_mem_nil
      simp only [Rfc7516.zip, guard_then, defined_eq, z, this, not_false_eq_true, ite_true]
  intro h
  have zip : (A.compression h.val).toOption = _ := (compression_eq sameA h.val []).symm
  rw [← bind_assoc, ← encryption_eq sameA]
  simp only [toOption_bind, toOption_require, sized]
  rcases hE : A.encryption h with _ | E; · rfl
  simp only [zip, toOption_ok, Option.map_some, some_then, bind_assoc, algorithm_eq]
  refine congrArg _ (funext fun z => then_congr fun alg ha => ?_)
  have := sameK h alg ⟨ha, by
    rw [Algorithms.encryption] at hE; cases e : algorithm h "enc" <;> rw [e] at hE; exacts [(nomatch hE), ⟨_, rfl⟩]⟩ E.keyLength (substitute _) r.encryptedKey
  simp only [toOption_bind] at this
  refine .trans ?_ (bind_assoc ..)
  rw [this]
  simp only [bind_assoc]
  cases z <;> rfl

theorem decrypt_eq (sameA : SameAlgorithms A A₁) (sameK : SameReceive K K₁) (j : JWE J) :
    ((j.admit support).toOption >>= fun _ => summary (j.recipients.mapIdx fun i =>
      j.toContent.decrypt A support K (substitutes · i))) = (jwe j).decrypt I A₁ K₁ substitutes := by
  have law (X) : Rfc7515.BASE64URL.decode (Rfc7515.BASE64URL X) = some X := decode_eq_some.2 rfl
  have P : (jwe j).protected.mapM Rfc7515.BASE64URL.decode = some (j.protectedHeader.map UTF8) ∧
      (j.protectedHeader.map UTF8).mapM Rfc7515.UTF8.decode = some j.protectedHeader := by
    have := (bijective_iff.1 utf8_bijective).1
    cases e : j.protectedHeader <;> simp [jwe, e, decode_eq_some, Rfc7515.encodedHeader]
    exact ⟨rfl, this _⟩
  have R : ((jwe j).recipients.mapM fun r => do return (r.header, ← Rfc7515.BASE64URL.decode r.encrypted_key)) =
      some (j.recipients.map fun r => (r.header.val, r.encryptedKey)) := by
    simp only [jwe]; induction j.recipients <;> simp_all [recipient]
  have aad : (jwe j).aad.mapM Rfc7515.BASE64URL.decode = some (present j.aad) := by
    simp only [jwe]; cases present j.aad <;> simp [law]
  have rest : Rfc7515.BASE64URL.decode (jwe j).iv = some j.iv ∧ Rfc7515.BASE64URL.decode (jwe j).ciphertext = some j.ciphertext ∧
    Rfc7515.BASE64URL.decode (jwe j).tag = some j.tag := ⟨law _, law _, law _⟩
  unfold Rfc7516.JWE.decrypt
  rw [P.1, R, aad, rest.1, rest.2.1, rest.2.2]
  have check (r : Recipient J) (h) : (support.check defined [j.unprotectedHeader, r.header] h).toOption =
      Rfc7515.crit.process I Rfc7516.registered h.val (j.unprotectedHeader.val ++ r.header.val) := by
    simp [check_support, defined_eq]
  simp only [some_then, P.2, additionalData_eq, JWE.admit, toOption_bind, toOption_mapM, List.mapM_map, Function.comp_def,
    discard, map_const, toOption_map, toOption_require, show (jwe j).unprotected = j.unprotectedHeader.val from rfl]
  obtain ⟨c, l⟩ := j; dsimp only at *
  rcases mapM_cases (fun r => (c.accept support r.header).toOption) l with ⟨e, r, hr, refused⟩ | ⟨l, rfl, e, all⟩ <;> rw [e]
  · simp only [none_then]
    rw [eq_comm, Option.eq_none_iff_forall_ne_some]; intro x hx
    iterate 6 (replace hx := then_eq_some.1 hx; obtain ⟨_, _, hx⟩ := hx)
    clear hx; rename_i m hm _ hs _ _ _ _ _ _ _ zip
    simp only [Rfc7516.zip, then_eq_some, guard_eq_some, not_mem_names] at zip
    obtain ⟨_, this⟩ := Option.ne_none_iff_exists'.1 fun e => by cases (mapM_eq_none hr e).symm.trans hs
    simp only [then_eq_some] at this
    obtain ⟨_, a, _, b, -⟩ := this
    obtain ⟨_, zip, -⟩ := zip
    cases refused ▸ (accept_iff (check r) hm).2 ⟨a, b, zip.1, zip.2 _ (List.mem_map_of_mem hr)⟩
  rcases l with _ | ⟨y, l⟩
  · simp only [List.map_nil, List.mapM_nil, Option.pure_def, some_then, Rfc7516.shared, none_then]
    simp only [Option.bind_eq_bind, Option.bind_fun_none]; rfl
  obtain ⟨m, hm, -⟩ := members_of_accept (all y (.head _))
  have each y hy := (accept_iff (check _) hm).1 (show _ = some _ from congrArg (Functor.map (·.val)) (all y hy))
  have outer := (each y (.head _)).2.2.1
  generalize y :: l = l at *
  simp only [hm, some_then, List.mapM_map, Function.comp_def]
  conv_rhs => rw [mapM_eq_some (g := fun y => (y.2.val, y.1.encryptedKey)) fun y hy => by
    rw [(each y hy).1, some_then, (each y hy).2.1]; rfl]
  simp only [some_then, List.mapM_map, Function.comp_def, List.map_map, map_eq_pure_bind, ← bind_assoc (x := l.mapM _),
    common_eq]
  generalize hs : (l.mapM (fun y => (algorithm y.2 "enc").toOption) >>= _) = s
  generalize hf : (l.mapM (fun y => Rfc7516.enc y.2.val) >>= _) = f
  rcases s with _ | a
  · rcases f with _ | name; · rfl
    obtain ⟨ne, same⟩ := common_mapM.1 hf
    obtain ⟨y, hy⟩ := List.exists_mem_of_ne_nil _ ne
    obtain ⟨a, ha⟩ := Option.isSome_iff_exists.1 (ascii_of_enc (same y hy))
    cases hs.symm.trans (common_mapM.2 ⟨ne, fun y hy => by rw [algorithm_eq]; exact then_eq_some.2 ⟨_, same y hy, ha⟩⟩)
  obtain ⟨ne, same⟩ := common_mapM.1 hs
  have enc (y) (hy : y ∈ l) : Rfc7516.enc y.2.val = some (ascii.write a) := by
    obtain ⟨_, b, e⟩ := then_eq_some.1 (algorithm_eq .. ▸ same y hy)
    exact (ascii_bijective ..).1 e ▸ b
  have zip (y) (hy : y ∈ l) : Rfc7516.zip A₁ y.2.val (c.unprotectedHeader.val ++ y.1.header.val) = Rfc7516.zip A₁ m
      (c.unprotectedHeader.val ++ (l.map fun y => (y.1.header.val, y.1.encryptedKey)).flatMap (·.1)) := by
    have ⟨a, _, b, d⟩ := each y hy
    simp only [Rfc7515.JOSE_Header, Rfc7515.Json.object?, Option.ite_none_right_eq_some, Option.some.injEq] at a
    have n : "zip" ∉ Rfc7515.Object.names (c.unprotectedHeader.val ++ y.1.header.val) := by
      simp only [Rfc7515.Object.names, List.map_append, List.mem_append, not_or]; exact ⟨b, d⟩
    rw [Rfc7516.zip, Rfc7516.zip, guard_then, guard_then, if_yes n, if_yes (not_mem_names.2 ⟨outer, by
      simpa only [List.forall_mem_map] using fun y hy => (each y hy).2.2.2⟩), ← a.2, Rfc7515.Object.optional,
      Rfc7515.Object.optional, List.lookup_append, Option.not_isSome_iff_eq_none.1 (mt mem_names.2 n), Option.or_none]
  cases hf.symm.trans (common_mapM.2 ⟨ne, enc⟩)
  have outcomes : ((l.map (·.1)).mapIdx fun i => c.decrypt A support K (substitutes · i)).map (·.toOption) =
      (l.map fun y => (y.2.val, y.1.encryptedKey)).mapIdx fun i x => (do
        let E ← A₁.enc (ascii.write a)
        let z ← Rfc7516.zip A₁ m
          (c.unprotectedHeader.val ++ (l.map fun y => (y.1.header.val, y.1.encryptedKey)).flatMap (·.1))
        let mode ← K₁ x.1 (← Rfc7515.alg x.1) E.keyLength
        let CEK ← Rfc7516.decryptKey (substitutes _ i) x.2 mode
        let M ← E.decrypt CEK (← Rfc7515.sized _ c.iv) (additionalData c.protectedHeader c.aad) c.ciphertext c.tag
        z.elim M (·.uncompress M)) := by
    refine List.ext_getElem (by simp) fun i h _ => ?_
    have hy : l[i]'(by simpa using h) ∈ l := List.getElem_mem _
    simp only [List.getElem_map, List.getElem_mapIdx, recipient_eq sameA sameK, hm, some_then, (each _ hy).1,
      (each _ hy).2.1, enc _ hy, zip _ hy]
  have (o : List (Result Bytes)) : summary o =
      ((o.map (·.toOption)).findSome? id).map (·, (o.map (·.toOption)).map (·.isSome)) := by
    simp [summary, List.findSome?_map, Function.comp_def, isOk_eq]
  have nothing {α : Type} (l : List α) : (l.mapIdx fun _ _ => (none : Option Bytes)).findSome? id = none := by
    simp [List.mem_mapIdx]
  simp only [Option.pure_def, some_then, this, outcomes]
  rcases A₁.enc _ with _ | E; · simp only [none_then, nothing]; rfl
  rcases Rfc7516.zip .. with _ | z; · simp only [some_then, none_then, nothing]; rfl
  simp only [some_then, Option.map_eq_bind]; rfl

/-- What the first text decrypts has values that decode. -/
theorem exists_jwe {j₁ : Rfc7516.JWE} {x} (e : j₁.decrypt I A₁ K₁ substitutes = some x) (aad : j₁.aad ≠ some "")
    (U : Rfc7515Second.Unique j₁.unprotected) (own : ∀ r ∈ j₁.recipients, Rfc7515Second.Unique r.header) :
    ∃ j, j₁ = jwe j := by
  obtain ⟨P, U₁, R, D, iv, C, T⟩ := j₁
  unfold Rfc7516.JWE.decrypt at e
  iterate 7 (replace e := then_eq_some.1 e; obtain ⟨_, _, e⟩ := e)
  clear e; rename_i p hp l hl iv₁ hiv C₁ hC T₁ hT d hd P' hP
  obtain ⟨rfl, rfl, rfl⟩ : iv = _ ∧ C = _ ∧ T = _ := ⟨decode_eq_some.1 hiv, decode_eq_some.1 hC, decode_eq_some.1 hT⟩
  dsimp only at *
  obtain ⟨R', rfl⟩ : ∃ R' : List (Recipient J), R = R'.map recipient := by
    clear aad U
    induction R generalizing l with
    | nil => exact ⟨[], rfl⟩
    | cons r R ih =>
      simp only [List.mapM_cons, then_eq_some, decode_eq_some] at hl
      obtain ⟨_, ⟨X, hX, -⟩, l, hl, -⟩ := hl
      obtain ⟨R', rfl⟩ := ih l (fun r hr => own r (.tail _ hr)) hl
      exact ⟨⟨⟨_, own r (.head _)⟩, X⟩ :: R', by rw [List.map_cons, recipient, ← hX]⟩
  refine ⟨⟨⟨⟨P', U₁, U⟩, iv₁, d.getD [], C₁, T₁⟩, R'⟩, ?_⟩
  simp only [jwe, Rfc7516.JWE.mk.injEq, and_true, true_and]
  constructor
  · cases P <;> simp [decode_eq_some] at hp
    · subst hp; cases hP; rfl
    · obtain ⟨_, rfl, rfl⟩ := hp
      obtain ⟨_, u, rfl⟩ := Option.map_eq_some_iff.1 hP
      rw [(utf8_bijective ..).1 u]; rfl
  · cases D <;> simp [decode_eq_some] at hd
    · subst hd; rfl
    · obtain ⟨_, rfl, rfl⟩ := hd
      simp [present, ← eq_empty, show ¬_ = "" from fun e => aad (congrArg _ e)]

theorem decryptCompact_eq (sameA : SameAlgorithms A A₁) (sameK : SameReceive K K₁) (r) :
    (decryptCompact A support K (substitutes · 0) r).toOption.map (·, [true]) =
      Rfc7516.decrypt I A₁ K₁ substitutes .compact r := by
  rcases e : compact.read r with _ | c
  · rw [decryptCompact, e]
    refine (Option.eq_none_iff_forall_ne_some.2 fun x hx => ?_).symm
    simp only [Rfc7516.decrypt, Rfc7516.JWE.ofCompact, then_eq_some] at hx
    obtain ⟨_, parts, hx⟩ := hx
    split at parts <;> cases parts
    next parts =>
    obtain ⟨⟨⟨⟨P, U⟩, iv, aad, C, T⟩, R⟩, hj⟩ := exists_jwe hx (by simp) .nil (by simp [Rfc7515Second.Unique])
    simp only [jwe, Rfc7516.JWE.mk.injEq] at hj
    obtain ⟨hP, -, hR, -, rfl, rfl, rfl⟩ := hj
    obtain ⟨P, rfl, rfl⟩ := Option.map_eq_some_iff.1 hP.symm
    obtain ⟨R, -, hR⟩ := List.map_eq_singleton_iff.1 hR.symm
    obtain rfl := congrArg (·.encrypted_key) hR
    have := (parts_iff (l := [UTF8 P, R.encryptedKey, iv, C, T])).1
      (parts.trans (by simp only [Rfc7515.encodedHeader, recipient, BASE64URL_eq]; rfl))
    rw [(compact_bijective r ⟨P, R.encryptedKey, iv, C, T⟩).2 this.2] at e; cases e
  · simp only [decryptCompact, e]
    rw [(compact_bijective ..).1 e]
    simp only [Rfc7516.decrypt, ofCompact_write, some_then]
    rw [← decrypt_eq sameA sameK]
    simp only [JWE.admit, Content.decrypt, Algorithms.encryption, List.mapM_cons, List.mapM_nil, List.mapIdx_cons,
      List.mapIdx_nil, require, Option.elim, pure_bind, bind_assoc]
    rcases Shared.accept .. with _ | h; · rfl
    change Option.map _ (Except.toOption (algorithm h "enc" >>= _)) = Except.toOption (algorithm h "enc" >>= _) >>=
      fun _ => summary [algorithm h "enc" >>= _]
    rcases algorithm h "enc" with _ | a; · rfl
    change Option.map _ (Except.toOption ?x) = Option.bind (discard (require _ (common [a]))).toOption fun _ => summary [?x]
    rw [(common_eq_some (l := [a])).2 ⟨nofun, by simp; rfl⟩]
    cases ?x <;> rfl

theorem read_iff {m : Members J} {j : JWE J} : Content.members.read m = some j.toContent ∧
      elements "recipients" m >>= Recipient.members.each.read = some j.recipients ↔
    (Rfc7516.JWE.ofGeneral m <|> Rfc7516.JWE.ofFlattened m) = some (jwe j) := by
  have one {e : Members J} {r} :
      Recipient.members.read e = some r ↔ Rfc7516.Recipient.ofMembers e = some (recipient r) := by
    obtain ⟨U, X⟩ := r
    simp [Recipient.members, Rfc7516.Recipient.ofMembers, Option.bind_eq_some_iff, unprotected_iff, octets_iff, recipient,
      Subtype.ext_iff]
    exact fun _ _ => U.2
  have all : elements "recipients" m >>= Recipient.members.each.read = some j.recipients ↔
      elements "recipients" m >>= List.mapM Rfc7516.Recipient.ofMembers = some (jwe j).recipients := by
    refine then_eq_some.trans (.trans (exists_congr fun l => and_congr_right fun hl => ?_) then_eq_some.symm)
    simp only [jwe, each]
    generalize j.recipients = R
    clear hl
    induction l generalizing R with
    | nil => cases R <;> simp
    | cons e l ih => cases R <;> simp [Option.bind_eq_some_iff, one, ih]
  have shared (R) : Rfc7516.JWE.ofMembers m R = some (jwe j) ↔
      Content.members.read m = some j.toContent ∧ R = (jwe j).recipients := by
    obtain ⟨⟨⟨P, U⟩, iv, aad, C, T⟩, R⟩ := j
    simp only [Rfc7516.JWE.ofMembers, Content.members, then_eq_some, protected_iff, unprotected_iff, aad_iff, required_iff,
      octets_iff (name := "iv"), octets_iff (name := "tag"), jwe, Option.pure_def, Option.some.injEq, Rfc7516.JWE.mk.injEq,
      Content.mk.injEq, Shared.mk.injEq]
    constructor
    · rintro ⟨_, a, _, b, _, c, _, d, _, e, _, f, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      exact ⟨⟨_, a, _, b, _, c, _, d, _, e, _, f, ⟨rfl, rfl⟩, rfl, rfl, rfl, rfl⟩, rfl⟩
    · rintro ⟨⟨_, a, _, b, _, c, _, d, _, e, _, f, ⟨rfl, rfl⟩, rfl, rfl, rfl, rfl⟩, rfl⟩
      exact ⟨_, a, _, b, _, c, _, d, _, e, _, f, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  rw [all, elements_eq]; split
  next h => simp [Rfc7516.JWE.ofGeneral, Rfc7516.JWE.ofFlattened, h, Option.bind_eq_some_iff, shared, and_comm]
  next h =>
    have : m.lookup "recipients" = none := by rwa [mem_names, Option.not_isSome_iff_eq_none] at h
    simp [Rfc7516.JWE.ofGeneral, Rfc7516.JWE.ofFlattened, h, Option.bind_eq_some_iff, shared, Rfc7515.Object.required, this]
    grind

omit [Given] in
theorem mem_of_mapM {f : α → Option β} {l : List α} {r b} (e : l.mapM f = some r) (h : b ∈ r) : ∃ a ∈ l, f a = some b := by
  induction l generalizing r with
  | nil => cases e; cases h
  | cons a l ih =>
    simp only [List.mapM_cons, then_eq_some, Option.pure_def, Option.some.injEq] at e
    obtain ⟨_, x, _, y, rfl⟩ := e
    cases h with
    | head => exact ⟨a, .head _, x⟩
    | tail _ h => exact (ih y h).imp fun _ h => ⟨.tail _ h.1, h.2⟩

theorem decryptJSON_eq (sameA : SameAlgorithms A A₁) (sameK : SameReceive K K₁) (r) :
    (decryptJSON A support K substitutes r).toOption.map (Prod.map id (List.map (·.isOk))) =
      I.members (some r) >>= (fun m => Rfc7516.JWE.ofGeneral m <|> Rfc7516.JWE.ofFlattened m) >>=
        (·.decrypt I A₁ K₁ substitutes) := by
  simp only [decryptJSON, toOption_bind, toOption_require, members_eq, toOption_pure]
  rcases Json.text r >>= record.read with _ | _ | ⟨a, m⟩; iterate 2 rfl
  generalize hm : a :: m = m
  rw [show (some m).filter (¬·.isEmpty) = some m by subst hm; rfl]
  ext x
  simp only [some_then, then_eq_some, Option.map_eq_some_iff, Option.some.injEq]
  constructor
  · rintro ⟨_, ⟨c, hc, R, hR, _, ha, X, hX, rfl⟩, rfl⟩
    refine ⟨_, (read_iff (j := ⟨c, R⟩)).1 ⟨hc, then_eq_some.2 hR⟩, ?_⟩
    rw [← decrypt_eq sameA sameK, ha, some_then, summary, hX]; rfl
  · rintro ⟨j₁, read, hx⟩
    have unique {o name U} (e : Rfc7515.Object.withDefault o name Rfc7515.Json.nonEmptyObject? [] = some U) :
        Rfc7515Second.Unique U := by
      unfold Rfc7515.Object.withDefault at e
      rcases x : o.lookup name with _ | v <;> rw [x] at e
      · cases e; exact .nil
      · cases v <;> simp [Rfc7515.Json.nonEmptyObject?, Rfc7515.Json.object?, Option.filter_eq_some_iff] at e
        exact e.1.2 ▸ e.1.1
    have own {o r} (e : Rfc7516.Recipient.ofMembers o = some r) : Rfc7515Second.Unique r.header := by
      simp only [Rfc7516.Recipient.ofMembers, then_eq_some, Option.pure_def, Option.some.injEq] at e
      obtain ⟨_, a, _, -, rfl⟩ := e; exact unique a
    obtain ⟨R, hR, shared⟩ : ∃ R, (∀ r ∈ R, Rfc7515Second.Unique r.header) ∧ Rfc7516.JWE.ofMembers m R = some j₁ := by
      rcases Option.or_eq_some_iff.1 (by simpa using read) with g | ⟨-, f⟩
      · obtain ⟨R, a, b⟩ := then_eq_some.1 g
        obtain ⟨v, -, a⟩ := then_eq_some.1 a
        cases v <;> try cases a
        refine ⟨R, fun r hr => ?_, b⟩
        obtain ⟨v, -, a⟩ := mem_of_mapM a hr
        obtain ⟨_, -, a⟩ := then_eq_some.1 a
        exact own a
      · obtain ⟨_, -, f⟩ := then_eq_some.1 f
        obtain ⟨r, a, b⟩ := then_eq_some.1 f
        exact ⟨[r], by simpa using own a, b⟩
    simp only [Rfc7516.JWE.ofMembers, then_eq_some, Option.pure_def, Option.some.injEq] at shared
    obtain ⟨_, -, _, b, _, c, _, -, _, -, _, -, rfl⟩ := shared
    obtain ⟨j, hj⟩ := exists_jwe hx (fun e => by
      subst e
      revert c; unfold Rfc7515.Object.optional
      cases m.lookup "aad" <;> simp [Rfc7516.nonEmptyString?, Option.filter_eq_some_iff]) (unique b) hR
    rw [hj] at read hx
    obtain ⟨hc, hR⟩ := read_iff.2 read
    rw [← decrypt_eq sameA sameK, then_eq_some] at hx
    obtain ⟨_, ha, hx⟩ := hx
    obtain ⟨X, hX, rfl⟩ := Option.map_eq_some_iff.1 hx
    exact ⟨_, ⟨_, hc, _, then_eq_some.1 hR, _, ha, X, hX, rfl⟩, rfl⟩

/-! ## 5.1 -/

/-- The first text's key management refuses other names than ASCII strings, and yields the same values on these. -/
def SameSend (K : Keying J) (K₁ : Rfc7516.KeyManagement) : Prop :=
  ∀ (h : Object J) alg, Names h alg → ∀ n r, K₁ h.val alg n >>= Rfc7516.encryptKey r =
    ascii.read alg >>= fun a => (K a h n >>= (·.send r)).toOption

theorem produce (H : Shared J) (own h) : (Support.producer.check defined [H.unprotectedHeader, own] h).toOption =
    Rfc7515.crit.produce Rfc7516.registered h.val (H.unprotectedHeader.val ++ own.val) := by
  simp [check_producer, defined_eq]

theorem encrypt_refuses {H : Shared J} {l : List (Members J × Rfc7516.KeyManagement)} {own : Object J} {K₁}
    (hx : (own.val, K₁) ∈ l) (refused : (H.accept .producer own).toOption = none) (aad plaintext cek iv) :
    Rfc7516.encrypt I A₁ H.protectedHeader H.unprotectedHeader.val l aad plaintext cek iv = none := by
  refine Option.eq_none_iff_forall_ne_some.2 fun j hj => ?_
  simp only [Rfc7516.encrypt, then_eq_some, guard_eq_some, Rfc7516.zip, not_mem_names] at hj
  obtain ⟨m, hm, _, hs, _, -, _, -, _, -, _, -, _, -, _, -, _, ⟨_, zip, -⟩, -⟩ := hj
  obtain ⟨_, this⟩ := Option.ne_none_iff_exists'.1 fun e => by cases (mapM_eq_none hx e).symm.trans hs
  simp only [then_eq_some] at this
  obtain ⟨_, a, _, b, -⟩ := this
  cases refused ▸ (accept_iff (produce H own) hm).2 ⟨a, b, zip.1, zip.2 _ hx⟩

theorem encrypt_eq (sameA : SameAlgorithms A A₁) (H : Shared J) (l : List ((Object J × Keying J) × Rfc7516.KeyManagement))
    (sameK : ∀ x ∈ l, SameSend x.1.2 x.2) (aad plaintext cek iv) :
    (encrypt A H (l.map (·.1)) aad plaintext cek iv).toOption.map jwe = Rfc7516.encrypt I A₁ H.protectedHeader
      H.unprotectedHeader.val (l.map fun x => (x.1.1.val, x.2)) aad plaintext cek iv := by
  simp only [encrypt, toOption_bind, toOption_mapM, List.mapM_map, Function.comp_def, toOption_require]
  rcases mapM_cases (fun x => (H.accept .producer x.1.1).toOption) l with ⟨e, x, hx, none⟩ | ⟨l, rfl, e, all⟩ <;> rw [e]
  · exact (encrypt_refuses (List.mem_map.2 ⟨x, hx, rfl⟩) none ..).symm
  rcases l with _ | ⟨y, l⟩
  · simp only [Rfc7516.encrypt, List.map_nil, List.mapM_nil, Option.pure_def, some_then, Rfc7516.shared, none_then]
    simp only [Option.bind_eq_bind, Option.bind_fun_none]; rfl
  obtain ⟨m, hm, members⟩ := members_of_accept (all y (.head _))
  have each y hy := (accept_iff (produce H _) hm).1 (congrArg (Functor.map (·.val)) (all y hy))
  have compression := compression_eq sameA m
    (H.unprotectedHeader.val ++ (((y :: l).map (·.1)).map fun x => (x.1.1.val, x.2)).flatMap (·.1))
  rw [guard_then, if_yes (not_mem_names.2 ⟨(each y (.head _)).2.2.1, by
    simpa only [List.forall_mem_map] using fun y hy => (each y hy).2.2.2⟩)] at compression
  generalize y :: l = l at *
  simp only [Rfc7516.encrypt, hm, some_then, List.mapM_map, Function.comp_def, members]
  rw [mapM_eq_some (g := fun y => (y.1.1.1.val, y.2.val, y.1.2)) fun y hy => by
    rw [(each y hy).1, some_then, (each y hy).2.1]; rfl]
  simp only [some_then, List.mapM_map, Function.comp_def, List.map_map, List.zip_map', ← compression]
  have enc : (l.mapM (fun y => Rfc7516.enc y.2.val) >>= Rfc7516.shared >>= A₁.enc) =
      (l.mapM (fun y => (algorithm y.2 "enc").toOption) >>= common >>= A.enc).map content := by
    ext E
    simp only [common_eq, then_eq_some (x := _ >>= _), common_mapM, sameA.enc, Option.map_eq_some_iff, algorithm_eq,
      then_eq_some (x := ascii.read _), then_eq_some (f := ascii.read), ascii_bijective _]
    constructor
    · rintro ⟨_, ⟨a, b⟩, E, ⟨s, rfl, c⟩, rfl⟩
      exact ⟨E, ⟨s, ⟨a, fun y hy => ⟨_, b y hy, rfl⟩⟩, c⟩, rfl⟩
    · rintro ⟨E, ⟨s, ⟨a, b⟩, c⟩, rfl⟩
      exact ⟨_, ⟨a, fun y hy => by obtain ⟨_, b, rfl⟩ := b y hy; exact b⟩, E, ⟨s, rfl, c⟩, rfl⟩
  rw [← bind_assoc, ← bind_assoc]
  conv => rhs; rw [← bind_assoc, ← bind_assoc, enc]
  generalize hE : (l.mapM _ >>= common >>= A.enc) = E
  rcases E with _ | E; · rfl
  simp only [some_then, Option.map_some]
  obtain ⟨_, hE, -⟩ := then_eq_some.1 hE
  have key (y) (hy : y ∈ l) alg ha := sameK y.1 (List.mem_map_of_mem hy) y.2 alg ⟨ha, _, eq_ok.2 ((common_mapM.1 hE).2 y hy)⟩
  have keys (y) (hy : y ∈ l) : (do
      let mode ← y.1.2 y.2.val (← Rfc7515.alg y.2.val) E.keyLength
      let x ← Rfc7516.encryptKey (cek E.keyLength) mode
      pure (x.1, Rfc7516.Recipient.mk y.1.1.1.val (Rfc7515.BASE64URL x.2))) = (do
        let alg ← (algorithm y.2).toOption
        let mode ← (y.1.1.2 alg y.2 E.keyLength).toOption
        (mode.send (cek E.keyLength)).toOption) >>= fun x => some (x.1, recipient ⟨y.1.1.1, x.2⟩) := by
    simp only [algorithm_eq, bind_assoc, Rfc7515.alg]
    refine then_congr fun alg ha => ?_
    rw [← bind_assoc, key y hy alg ha]
    simp only [toOption_bind, bind_assoc]; rfl
  rcases mapM_cases (fun y => do
      let alg ← (algorithm y.2).toOption
      let mode ← (y.1.1.2 alg y.2 E.keyLength).toOption
      (mode.send (cek E.keyLength)).toOption) l with ⟨e, x, hx, none⟩ | ⟨l, rfl, e, all⟩ <;> rw [e]
  · rw [mapM_eq_none hx ((keys x hx).trans (congrArg (· >>= _) none))]; rfl
  rw [List.mapM_map, Function.comp_def, mapM_eq_some (g := fun y => (y.2.1, recipient ⟨y.1.1.1.1, y.2.2⟩)) fun y hy =>
    (keys _ (List.mem_map_of_mem hy)).trans (congrArg (· >>= _) (all y hy))]
  have IV : (if E.ivLength = 0 then sized .malformed E.ivLength [] else require .noRandomness (iv E.ivLength)).toOption =
      if E.ivLength > 0 then iv E.ivLength else Rfc7515.sized E.ivLength [] := by
    by_cases h : E.ivLength = 0 <;> simp [h, sized, sized_eq, Nat.pos_iff_ne_zero]
  simp only [some_then, List.map_map, Function.comp_def, common_eq, List.zip_map', IV, bind_assoc, toOption_pure,
    ← additionalData_eq, Option.map_eq_bind, ← Option.bind_eq_bind]
  refine congrArg _ (funext fun _ => congrArg _ (funext fun _ => congrArg _ (funext fun z => ?_)))
  cases z <;> simp only [jwe, List.map_map, Function.comp_def, Option.map_eq_bind] <;> rfl

theorem encryptCompact_eq (sameA : SameAlgorithms A A₁) (sameK : SameSend K K₁) (P plaintext cek iv) :
    (encryptCompact A P K plaintext cek iv).toOption =
      Rfc7516.encrypt I A₁ (some P) [] [([], K₁)] [] plaintext cek iv >>= Rfc7516.JWE.compact := by
  have := encrypt_eq sameA ⟨P, .empty⟩ [((.empty, K), K₁)] (by simpa) [] plaintext cek iv
  change (encrypt A _ [(.empty, K)] _ _ _ _).toOption.map _ = Rfc7516.encrypt I A₁ (some P) [] [([], K₁)] _ _ _ _ at this
  rw [← this, encryptCompact, toOption_bind]
  rcases e : encrypt A ⟨P, .empty⟩ [(.empty, K)] [] plaintext cek iv with _ | j; · rfl
  simp only [encrypt, eq_ok, toOption_bind, then_eq_some, toOption_pure, List.mapM_cons, List.mapM_nil, Option.some.injEq] at e
  obtain ⟨_, ⟨_, -, _, rfl, rfl⟩, _, -, _, -, _, -, k, hk, _, -, e⟩ := e
  simp only [List.zip_cons_cons, List.zip_nil_right, List.mapM_cons, List.mapM_nil, toOption_bind, toOption_pure,
    then_eq_some, Option.some.injEq] at hk
  obtain ⟨k, -, _, rfl, rfl⟩ := hk
  obtain ⟨_, -, _, -, _, -, _, -, rfl⟩ := e
  exact (compact_write_eq ⟨P, k.2, _, _, _⟩).symm

/-! ## 9 -/

def kind : Kind → Rfc7516.Kind
  | .JWS => .JWS
  | .JWE => .JWE

omit [Given] in
theorem byPeriods_eq (s) : (Kind.byPeriods s).map kind = Rfc7516.Kind.ofSegments s := by
  have : (Rfc7515.parts s).length = s.toList.count '.' + 1 := by
    rw [Rfc7515.parts, List.length_map]
    induction s.toList with
    | nil => rfl
    | cons c l ih =>
      rw [List.splitOn, List.splitOnP_cons_eq_ite_modifyHead, List.count_cons] at *
      split <;> simp_all
  simp only [Kind.byPeriods, Rfc7516.Kind.ofSegments, this]
  generalize s.toList.count '.' = k
  match k with
  | 0 | 1 | 2 | 3 | 4 => rfl
  | k + 5 => rfl

omit [Given] in
theorem byMembers_eq (m : Members J) : (Kind.byMembers m).map kind = Rfc7516.Kind.ofMembers m := by
  simp only [Kind.byMembers, Rfc7516.Kind.ofMembers, mem_names]
  cases (m.lookup "payload").isSome <;> cases (m.lookup "ciphertext").isSome <;> rfl

/-- The texts agree if the lists are disjoint and have ASCII names only. -/
theorem byAlg_eq {forJWS forJWE : List String} (disjoint : ∀ a ∈ "none" :: forJWS, a ∉ forJWE)
    (names : ∀ a ∈ "none" :: forJWS ++ forJWE, (ascii.read a).isSome) (h : Object J) :
    (Kind.byAlg (ascii.write · ∈ "none" :: forJWS) (ascii.write · ∈ forJWE) h).map kind =
      Rfc7516.Kind.ofAlg forJWS forJWE h.val := by
  simp only [Kind.byAlg, Rfc7516.Kind.ofAlg, algorithm_eq, Rfc7515.alg]
  rcases Rfc7515.Object.required .. with _ | a; · rfl
  rcases e : ascii.read a with _ | b
  · have := mt (names a) (by simp [e])
    simp_all
  · have := disjoint a
    rw [(ascii_bijective ..).1 e] at *
    by_cases ascii.write b = "none" <;> by_cases ascii.write b ∈ forJWS <;> by_cases ascii.write b ∈ forJWE <;>
      simp_all [Kind.which, kind]

omit [Given] in
theorem byEnc_eq (h : Object J) : kind (Kind.byEnc h) = Rfc7516.Kind.ofEnc h.val := by
  simp only [Kind.byEnc, Rfc7516.Kind.ofEnc, mem_names]; split <;> rfl

end Standards.Rfc7516Second.Agree
