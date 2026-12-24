import Standards.Rfc7516
import Theorems.Rfc7515

/-! The serializations can be reversed, decryption undoes encryption, and the methods of section 9 agree. -/
namespace Standards.Rfc7516
open Rfc7515 Rfc4648

variable {I : Implementation} {A : Algorithms} {K : KeyManagement} {substitute : (n : ℕ) → ℕ → RBG n}

/-- 4.1: the names for JWS are names for JWE too. -/
theorem registered_subset : Rfc7515.registered ⊆ registered := by decide +kernel

/-! ## Serializations -/

theorem JWE.ofCompact_eq_some {s jwe} : ofCompact s = some jwe ↔ jwe.compact = some s ∧ (parts s).length = 5 := by
  constructor
  · unfold ofCompact; split <;> simp only [Option.some.injEq, reduceCtorEq, false_imp_iff]
    rintro rfl
    rename_i h
    simp [compact, h, ← String.toList_inj, intercalate_parts h, List.intercalate]
  · unfold compact; split <;> simp only [Option.some.injEq, reduceCtorEq, false_and, false_imp_iff]
    rintro ⟨rfl, l⟩
    rename_i a b c d e
    have := parts_pos a; have := parts_pos b; have := parts_pos c; have := parts_pos d; have := parts_pos e
    simp only [parts_append, List.length_append] at l
    simp only [ofCompact, parts_append, parts_eq_singleton (s := a) (by omega), parts_eq_singleton (s := b) (by omega),
      parts_eq_singleton (s := c) (by omega), parts_eq_singleton (s := d) (by omega), parts_eq_singleton (s := e) (by omega)]
    rfl

/-- The names in each unprotected header are unique, and a JWE AAD that is present is not empty. -/
def JWE.Unique (jwe : JWE) : Prop :=
  jwe.unprotected.names.Nodup ∧ (∀ r ∈ jwe.recipients, r.header.names.Nodup) ∧ jwe.aad ≠ some ""

private theorem nodup_members (jwe : JWE) {o : Object} {names} (h : o.names.Sublist names) :
    (jwe.members o).names.Sublist (["protected", "unprotected"] ++ names ++ ["aad", "iv", "ciphertext", "tag"]) := by
  have m (name v) : (member name v).names.Sublist [name] := by cases v <;> simp [member, Object.names]
  simp only [JWE.members, Object.names, List.map_append] at *
  simpa using ((((((m _ _).append (m _ _)).append h).append (m _ _)).append (m _ _)).append (.refl ["ciphertext"])).append (m _ _)

private theorem nonEmpty (s : String) : (nonEmptyString s).elim (some "") nonEmptyString? = some s := by
  unfold nonEmptyString; split <;> simp_all [nonEmptyString?, Json.string?]

private theorem nonEmpty_eq_some {v : Option Json} {s} (h : v.elim (some "") nonEmptyString? = some s) :
    v = nonEmptyString s := by
  cases v <;> simp_all [nonEmptyString, nonEmptyString?, Option.filter_eq_some_iff, string?_eq_some]

private theorem mapM_nonEmpty {v : Option Json} {s} : v.mapM nonEmptyString? = some s ↔ v = s.map .string ∧ s ≠ some "" := by
  cases v <;> cases s <;> simp [Option.mapM, nonEmptyString?, Option.filter_eq_some_iff, string?_eq_some]

private theorem mapM_string (s : Option String) : (s.map Json.string).mapM Json.string? = some s := by
  cases s <;> rfl

private theorem names_recipient (r : Recipient) : r.members.names.Sublist ["header", "encrypted_key"] := by
  unfold Recipient.members; cases nonEmptyObject _ <;> cases nonEmptyString _ <;> simp [member, Object.names]

theorem JWE.ofGeneral_general {jwe : JWE} (h : jwe.Unique) :
    (Json.object jwe.general).object? >>= ofGeneral = some jwe := by
  have := mapM_map (f := fun v => v.object? >>= Recipient.ofMembers) (g := fun r => Json.object r.members)
    (l := jwe.recipients) fun r hr => by
      rw [Json.object?, if_yes ((names_recipient r).nodup (by decide))]
      simp [Recipient.ofMembers, Recipient.members, Object.withDefault,
        List.lookup_append, lookup_member, withDefault_object (h.2.1 r hr), nonEmpty]
  rw [general, Json.object?, if_yes ((nodup_members jwe (names := ["recipients"]) (.refl _)).nodup (by decide))]
  simp_all [ofGeneral, ofMembers, members, Object.required, Object.optional, Object.withDefault, List.lookup_append,
    lookup_member, withDefault_object h.1, nonEmpty, mapM_string, mapM_nonEmpty.2 ⟨rfl, h.2.2⟩, List.lookup, Json.array?, Json.string?]

theorem JWE.ofFlattened_flattened {jwe : JWE} {o} (h : jwe.Unique) (e : jwe.flattened = some o) :
    (Json.object o).object? >>= ofFlattened = some jwe := by
  unfold flattened at e; split at e <;> simp at e
  rename_i r hr; subst e
  have s := nodup_members jwe (names_recipient r)
  have : "recipients" ∉ (jwe.members r.members).names := fun m => absurd (s.subset m) (by decide)
  rw [Json.object?, if_yes (s.nodup (by decide)), Option.bind_eq_bind, Option.bind_some, ofFlattened]
  simp [guard, this]
  simp [ofMembers, members, Recipient.ofMembers, Recipient.members, Object.required, Object.optional, Object.withDefault,
    List.lookup_append, lookup_member, withDefault_object h.1, withDefault_object (h.2.1 r (by simp [hr])), nonEmpty,
    mapM_string, mapM_nonEmpty.2 ⟨rfl, h.2.2⟩, List.lookup, Json.string?, ← hr]

/-- 7.2.1: an object that is read has the members that are written for it, and possibly additional ones. -/
theorem lookup_members {o} : (∀ {r}, Recipient.ofMembers o = some r →
      ∀ name ∈ ["header", "encrypted_key"], o.lookup name = r.members.lookup name) ∧
    ∀ {l jwe}, JWE.ofMembers o l = some jwe →
      ∀ name ∈ ["protected", "unprotected", "aad", "iv", "ciphertext", "tag"], o.lookup name = (jwe.members []).lookup name := by
  constructor <;> intros <;> rename_i h name hn <;> revert name <;>
    simp only [Recipient.ofMembers, JWE.ofMembers, Object.optional, Object.withDefault, Object.required, Option.bind_eq_bind,
      Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, mapM_string?_eq_some, string?_eq_some, mapM_nonEmpty] at h
  · obtain ⟨_, a, _, b, rfl⟩ := h
    simp [Recipient.members, List.lookup_append, lookup_member, withDefault_eq_some a, nonEmpty_eq_some b]
  · obtain ⟨_, a, _, b, _, c, _, d, _, ⟨_, e, rfl⟩, _, f, rfl⟩ := h
    simp [JWE.members, List.lookup_append, lookup_member, a, withDefault_eq_some b, c.1, nonEmpty_eq_some d, e,
      nonEmpty_eq_some f, List.lookup]

/-- A text represents a JWE in a serialization. -/
def JWE.Represents (I : Implementation) (jwe : JWE) (t : String) : Serialization → Prop
  | .compact => jwe.compact = some t ∧ (parts t).length = 5
  | .general => I.parse t = some (.object jwe.general)
  | .flattened => ∃ o, jwe.flattened = some o ∧ I.parse t = some (.object o)

/-- 7.2.2: the serializations are processed identically. -/
theorem decrypt_eq {jwe : JWE} {t s} (h : jwe.Unique) (r : jwe.Represents I t s) :
    decrypt I A K substitute s t = jwe.decrypt I A K substitute := by
  cases s <;> simp only [decrypt, JWE.Represents] at *
  · rw [JWE.ofCompact_eq_some.2 r]; rfl
  · rw [members_bind r (JWE.ofGeneral_general h) rfl]; rfl
  · obtain ⟨o, e, r⟩ := r
    rw [members_bind r (JWE.ofFlattened_flattened h e) rfl]; rfl

/-! ## Producing and consuming -/

/-- 5.1: the parameter determines the protected header and the JWE AAD. -/
theorem AAD_inj {h h' a a'} (e : AAD h a = AAD h' a') : h.getD "" = h'.getD "" ∧ a = a' := by
  have ascii (h) : IsASCII (encodedHeader h) := fun c hc => (BASE64URL_safe _ c (encodedHeader_eq h ▸ hc)).1
  cases a <;> cases a' <;> simp only [AAD] at e
  · have := ASCII_inj (ascii h) (ascii h') e
    rw [encodedHeader_eq, encodedHeader_eq] at this
    exact ⟨Option.some.inj ((UTF8.decode_eq_some.2 rfl).symm.trans (UTF8.decode_eq_some.2 (BASE64URL_inj this).symm)), rfl⟩
  · simpa [parts_append, encodedHeader_eq, parts_BASE64URL] using
      congrArg parts (ASCII_inj (ascii h) (JWS_Signing_Input_ascii h' _) e)
  · simpa [parts_append, encodedHeader_eq, parts_BASE64URL] using
      congrArg parts (ASCII_inj (JWS_Signing_Input_ascii h _) (ascii h') e)
  · exact (JWS_Signing_Input_inj e).imp_right (congrArg some)

theorem shared_eq_some {α} [DecidableEq α] {l : List α} {x} : shared l = some x ↔ l ≠ [] ∧ ∀ y ∈ l, y = x := by
  cases l <;> simp [shared]; grind

/-- 11.5: format, padding and length errors of the encrypted key have one result, which is the substitute. -/
theorem decryptKey_substitute {n k} (s : RBG n) {X} {f : Bytes → Option Bytes} (key : Vector Byte k)
    (h : ∀ Y ∈ f X, Y.length ≠ n) : decryptKey s X (.keyEncryption f) = s ∧ decryptKey s X (.keyWrapping f) = s ∧
      decryptKey s X (.keyAgreementWithKeyWrapping (some key) fun _ => f) = s := by
  cases e : f X <;> simp_all [decryptKey, sized]

def ContentEncryption.Correct (E : ContentEncryption) : Prop :=
  ∀ CEK IV AAD M C T, E.encrypt CEK IV AAD M = some (C, T) → E.decrypt CEK IV AAD C T = some M

def Compression.Correct (Z : Compression) : Prop := ∀ M, Z.uncompress (Z.compress M) = some M

structure Algorithms.Correct (A : Algorithms) : Prop where
  enc : ∀ name E, A.enc name = some E → E.Correct
  DEFLATE : A.DEFLATE.Correct
  otherZip : ∀ name Z, A.otherZip name = some Z → Z.Correct

/-- The recipient's side determines the CEK that the producer's side has used. -/
def Recovers (recipient producer : KeyManagement) (header : Object) : Prop :=
  ∀ a n m random CEK X, producer header a n = some m → encryptKey random m = some (CEK, X) →
    ∃ m', recipient header a n = some m' ∧ ∀ substitute, decryptKey substitute X m' = some CEK

/-- 7.2.1: without a JWE AAD, a recipient's values are those of the compact serialization. -/
theorem encrypt_eq_compact {h u recipients P r₁ r₂ jwe} {r : Object × KeyManagement} {c}
    (e : encrypt I A h u recipients [] P r₁ r₂ = some jwe) (e' : encrypt I A h [] [([], r.2)] [] P r₁ r₂ = some c)
    (hr : r ∈ recipients) (same : ∀ m, I.members h = some m → r.2 (m ++ (u ++ r.1)) = r.2 m) :
    jwe.iv = c.iv ∧ jwe.ciphertext = c.ciphertext ∧ jwe.tag = c.tag ∧
      ∀ k ∈ c.recipients, ⟨r.1, k.encrypted_key⟩ ∈ jwe.recipients := by
  simp only [encrypt, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq,
    shared_eq_some, JOSE_Header, Json.object?,
    Option.ite_none_right_eq_some, mapM_eq_some] at e e'
  obtain ⟨m, hm, hs, hhs, es, hes, name, ⟨-, one⟩, E, hE, ks, hks, CEK, ⟨-, one'⟩, IV, hIV, z, hz, ⟨C, T⟩, hC, rfl⟩ := e
  obtain ⟨m', hm', hs', hhs', es', hes', name', ⟨-, two⟩, E', hE', ks', hks', CEK', ⟨-, two'⟩, IV', hIV', z', hz', ⟨C', T'⟩,
    hC', rfl⟩ := e'
  cases hm.symm.trans hm'
  simp only [List.forall₂_cons_left_iff, List.forall₂_nil_left_iff, List.append_nil] at hhs'
  obtain ⟨_, _, ⟨_, ⟨-, rfl⟩, -, -, rfl⟩, rfl, rfl⟩ := hhs'
  obtain _ | ⟨he', _ | _⟩ := hes'
  obtain _ | ⟨⟨a', ha', mode', hmode', ⟨K', X'⟩, hX', rfl⟩, _ | _⟩ := hks'
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hr
  have l₁ := hhs.length_eq; have l₂ := hes.length_eq; have l₃ := hks.length_eq
  obtain ⟨_, ⟨-, rfl⟩, -, -, hj⟩ := hhs.get hi (by omega)
  have he := hes.get (i := i) (by omega) (by omega)
  obtain ⟨a, ha, mode, hmode, ⟨K, X⟩, hX, hk⟩ := hks.get (i := i) (by omega) (by omega)
  simp only [List.get_eq_getElem] at hj he ha hmode hk
  rw [← hj] at he ha hmode hk
  have look {n s s'} {o : Object} (a : Object.required (m ++ o) n Json.ascii? = some s)
      (b : Object.required m n Json.ascii? = some s') : s = s' := by
    simp only [Object.required, List.lookup_append] at a b
    cases e : m.lookup n <;> rw [e] at a b <;> simp_all
  obtain rfl : name = name' := (one _ (List.getElem_mem _)).symm.trans ((look he he').trans (two _ (by simp)))
  cases hE.symm.trans hE'
  obtain rfl : a = a' := look ha ha'
  cases (same _ hm ▸ hmode).symm.trans hmode'
  cases hX.symm.trans hX'
  obtain rfl : CEK = K := (one' _ (List.mem_map.2 ⟨_, hk ▸ List.getElem_mem _, rfl⟩)).symm
  obtain rfl : CEK = CEK' := two' _ (by simp)
  cases hIV.symm.trans hIV'
  simp only [zip, Option.bind_eq_bind, Option.bind_eq_some_iff] at hz hz'
  cases hz.choose_spec.2.symm.trans hz'.choose_spec.2
  cases hC.symm.trans hC'
  exact ⟨rfl, rfl, rfl, by simpa using ⟨CEK, hk ▸ List.getElem_mem _⟩⟩

/-- 4, 4.1.13 and 7.2.1: in a JWE that is decrypted, no JOSE Header has duplicate names or fails the rules for
"crit", all have the same "enc", and "zip" is protected. -/
theorem JWE.header_of_decrypt {jwe : JWE} {x} (e : jwe.decrypt I A K substitute = some x) : ∃ h members name,
    jwe.protected = h.map (encodedHeader ∘ some) ∧ I.members h = some members ∧ ∀ r ∈ jwe.recipients, ∃ header,
      JOSE_Header members (jwe.unprotected ++ r.header) = some header ∧ enc header = some name ∧
      crit.process I registered header (jwe.unprotected ++ r.header) = some () ∧
      "zip" ∉ (jwe.unprotected ++ r.header).names := by
  unfold decrypt at e; dsimp only [bind, pure] at e
  iterate 13 (replace e := Option.bind_eq_some_iff.1 e; obtain ⟨_, _, e⟩ := e)
  clear e
  rename_i o ho L hL _ _ _ _ _ _ _ _ h hh m hm H hH es hes name one _ _ _ hz
  replace one := (shared_eq_some.1 one).2
  replace hz := (guard_eq_some ..).1 (Option.bind_eq_some_iff.1 hz).choose_spec.1
  refine ⟨h, m, name, decode_header.1 ⟨o, ho, hh⟩, hm, fun r hr => ?_⟩
  simp only [mapM_eq_some, Option.bind_eq_some_iff, Option.some.injEq] at hL hH hes
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hr
  have l₁ := hL.length_eq; have l₂ := hH.length_eq; have l₃ := hes.length_eq
  obtain ⟨X, -, a⟩ := hL.get hi (by omega)
  obtain ⟨j, hj, _, c, b⟩ := hH.get (i := i) (by omega) (by omega)
  have d := hes.get (i := i) (by omega) (by omega)
  simp only [List.get_eq_getElem] at a b c d hj
  rw [← b, one _ (List.getElem_mem _)] at d
  rw [← a] at hj c
  refine ⟨j, hj, d, c, fun z => hz ?_⟩
  simp only [Object.names, List.map_append, List.mem_append, List.map_flatMap, List.mem_flatMap] at z ⊢
  exact z.imp_right fun z => ⟨_, a ▸ List.getElem_mem _, z⟩

/-- 5.1 and 5.2: a party that has the key of at least one recipient, and knows no key for the others, obtains the
plaintext. `mine` tells which recipients it is. -/
theorem decrypt_encrypt {h u recipients aad P r₁ r₂ jwe} (e : encrypt I A h u recipients aad P r₁ r₂ = some jwe)
    (correct : A.Correct) (mine : Object × KeyManagement → Bool) (some_mine : ∃ r ∈ recipients, mine r)
    (keys : ∀ r ∈ recipients, ∀ members header, I.members h = some members → JOSE_Header members (u ++ r.1) = some header →
      I.Understands header ∧ if mine r then Recovers K r.2 header else ∀ a n, K header a n = none) :
    jwe.decrypt I A K substitute = some (P, recipients.map mine) ∧ jwe.Unique := by
  simp only [encrypt, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq,
    shared_eq_some] at e
  obtain ⟨m, hm, hs, hhs, es, hes, name, ⟨-, same⟩, E, hE, ks, hks, CEK, ⟨-, one⟩, IV, -, z, hz, ⟨C, T⟩, hC, rfl⟩ := e
  let F (r : Object × KeyManagement) (header : Object) (X : Bytes) : Prop := ∃ a mode,
    JOSE_Header m (u ++ r.1) = some header ∧ crit.produce registered header (u ++ r.1) = some () ∧
    enc header = some name ∧ alg header = some a ∧ r.2 header a E.keyLength = some mode ∧
    encryptKey (r₁ _) mode = some (CEK, X)
  have all : List.Forall₂ (fun r k => ∃ j X, F r j X ∧ k.2 = ⟨r.1, BASE64URL X⟩) recipients ks := by
    rw [mapM_eq_some] at hhs hes hks
    clear keys some_mine hz
    induction hhs generalizing es ks with
    | nil => cases hks; exact .nil
    | cons a _ ih =>
      obtain _ | ⟨b, hes⟩ := hes
      obtain _ | ⟨c, hks⟩ := hks
      simp only [Option.bind_eq_some_iff, Option.some.injEq] at a c
      obtain ⟨j, hj, _, p, rfl⟩ := a
      obtain ⟨a, ha, mode, hmode, ⟨CEK', X⟩, hX, rfl⟩ := c
      simp only [List.mem_cons, forall_eq_or_imp, List.map_cons] at same one
      exact .cons ⟨j, X, ⟨a, mode, hj, p, same.1 ▸ b, ha, hmode, one.1 ▸ hX⟩, rfl⟩ (ih _ hes same.2 _ hks one.2)
  have unique (r j X) (f : F r j X) : u.names.Nodup ∧ (Object.names r.1).Nodup := by
    obtain ⟨_, _, hj, -⟩ := f
    simp only [JOSE_Header, Json.object?, Option.ite_none_right_eq_some, Object.names, List.map_append] at hj
    exact ⟨hj.1.of_append_right.of_append_left, hj.1.of_append_right.of_append_right⟩
  have dec (X) : BASE64URL.decode (BASE64URL X) = some X := BASE64URL.decode_eq_some.2 rfl
  obtain ⟨L, H, hL, own, hH, henc, each⟩ : ∃ L H, (ks.map (·.2)).mapM (fun r => (BASE64URL.decode r.encrypted_key).bind
      fun X => some (r.header, X)) = some L ∧ L.flatMap (·.1) = recipients.flatMap (·.1) ∧
      L.mapM (fun x => (JOSE_Header m (u ++ x.1)).bind fun j => (crit.process I registered j (u ++ x.1)).bind fun _ =>
        some (j, x.2)) = some H ∧ H.mapM (fun x => enc x.1) = some (recipients.map fun _ => name) ∧
      ∀ g : ℕ → Object × Bytes → Option Bytes,
        (∀ r ∈ recipients, ∀ j X i, F r j X → g i (j, X) = if mine r then some P else none) →
        H.mapIdx g = recipients.map fun r => if mine r then some P else none := by
    clear some_mine hz hhs hks one
    induction all with
    | nil => exact ⟨[], [], rfl, rfl, rfl, rfl, fun _ _ => rfl⟩
    | @cons r _ _ _ a _ ih =>
      obtain ⟨j, X, f, e⟩ := a
      obtain ⟨L, H, h₁, h₂, h₃, h₄, h₅⟩ := ih fun r hr => keys r (.tail _ hr)
      have ⟨_, _, hj, p, he, _⟩ := f
      exact ⟨(r.1, X) :: L, (j, X) :: H, by simp [e, h₁, dec], by simp [h₂],
        by simp [hj, h₃, crit.process_of_produce p (keys r (.head _) m j hm hj).1], by simp [he, h₄], fun g hg => by
          simp [List.mapIdx_cons, h₅ _ fun r hr j X i => hg r (.tail _ hr) j X (i + 1), hg _ (.head _) j X 0 f]⟩
  refine ⟨?_, ?_, fun k hk => ?_, ?_⟩
  · obtain ⟨o, ho, ho'⟩ := (decode_header (h := h)).2 rfl
    have haad (a : Option Bytes) : (a.map BASE64URL).mapM BASE64URL.decode = some a := by
      cases a <;> simp [Option.mapM]
    have ho : (h.map fun header => encodedHeader (some header)).mapM BASE64URL.decode = some o := ho
    obtain ⟨r, hr, hmine⟩ := some_mine
    have hname : shared (recipients.map fun _ => name) = some name :=
      shared_eq_some.2 ⟨by simpa using List.ne_nil_of_mem hr, by simp⟩
    unfold JWE.decrypt; dsimp only [bind, pure]
    rw [ho, Option.bind_some, hL, Option.bind_some, dec, Option.bind_some, dec, Option.bind_some, dec, Option.bind_some,
      haad, Option.bind_some, ho', Option.bind_some, hm, Option.bind_some, hH, Option.bind_some, henc, Option.bind_some,
      hname, Option.bind_some, hE, Option.bind_some, own, hz, Option.bind_some, each]
    · have : (recipients.map fun r => if mine r then some P else none).findSome? id = some P := by
        clear * - hr hmine
        induction recipients <;> simp_all [List.findSome?_cons]; grind
      simp [this, Function.comp_def, apply_ite Option.isSome]
    · rintro r hr j X i ⟨a, mode, hj, p, he, ha, hmode, hX⟩
      have k := (keys r hr m j hm hj).2
      split at k
      · obtain ⟨mode', h₁, h₂⟩ := k a _ mode _ CEK X hmode hX
        have : z.elim (some (z.elim P (·.compress P))) (·.uncompress (z.elim P (·.compress P))) = some P := by
          rcases z with _ | Z; · rfl
          simp only [zip, Option.bind_eq_bind, Option.bind_eq_some_iff, Object.optional] at hz
          obtain ⟨-, -, hz⟩ := hz
          cases e : m.lookup "zip" <;> simp [e, Option.mapM, Option.bind_eq_some_iff] at hz
          obtain ⟨s, -, hz⟩ := hz
          split at hz
          exacts [Option.some.inj hz ▸ correct.DEFLATE P, correct.otherZip _ _ hz P]
        simp [*, sized_eq_some.2 rfl, correct.enc _ _ hE _ _ _ _ _ _ hC]
      · simp [*]
  · obtain ⟨r, hr, -⟩ := some_mine
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hr
    obtain ⟨j, X, f, -⟩ := all.get hi (all.length_eq ▸ hi)
    exact (unique _ j X f).1
  · obtain ⟨k, hk', rfl⟩ := List.mem_map.1 hk
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hk'
    obtain ⟨j, X, f, e⟩ := all.get (all.length_eq ▸ hi) hi
    exact (congrArg (·.header) e).symm ▸ (unique _ j X f).2
  · by_cases e : aad = [] <;> simp [e, BASE64URL_eq_empty]

/-! ## Distinguishing between JWS and JWE objects -/

theorem Kind.ofSegments_eq {s} : ((JWS.ofCompact s).isSome ↔ ofSegments s = some JWS) ∧
    ((JWE.ofCompact s).isSome ↔ ofSegments s = some JWE) := by
  unfold JWS.ofCompact JWE.ofCompact ofSegments
  rcases parts s with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | _⟩⟩⟩⟩⟩ <;> simp

theorem Kind.ofMembers_eq (jws : Rfc7515.JWS) (jwe : Rfc7516.JWE) :
    ofMembers jws.general = some JWS ∧ (∀ o, jws.flattened = some o → ofMembers o = some JWS) ∧
    ofMembers jwe.general = some JWE ∧ ∀ o, jwe.flattened = some o → ofMembers o = some JWE := by
  have key {o names} (s : Object.names o |>.Sublist names) (p : "payload" ∉ ["protected", "unprotected"] ++ names ++
      ["aad", "iv", "ciphertext", "tag"]) : ofMembers (jwe.members o) = some JWE := by
    have a : "payload" ∉ (jwe.members o).names := fun m => p ((nodup_members jwe s).subset m)
    have b : "ciphertext" ∈ (jwe.members o).names := by simp [JWE.members, Object.names]
    simp [ofMembers, a, b]
  refine ⟨by simp [ofMembers, JWS.general, Object.names], fun o e => ?_,
    key (names := ["recipients"]) (.refl _) (by decide), fun o e => ?_⟩
  · unfold JWS.flattened at e; split at e <;> simp at e
    rename_i s; subst e
    obtain ⟨_ | _, _ | _, _⟩ := s <;> simp [ofMembers, Signature.members, member, nonEmptyObject, Object.names]
  · unfold JWE.flattened at e; split at e <;> simp at e
    exact e ▸ key (names_recipient _) (by decide)

theorem Kind.ofEnc_eq {header name} (h : enc header = some name) : ofEnc header = JWE := by
  obtain ⟨v, e, -⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨_, _, rfl, -⟩ := List.lookup_eq_some_iff.1 e
  simp [ofEnc, Object.names]

end Standards.Rfc7516
