import Mathlib.Data.Nat.Digits.Defs
import Standards.Rfc9180Second
import Theorems.Sec1.Conversions

/-! # RFC 9180, second text: sections 3 to 6 in the steps of the text, in closed form, and their correctness -/
namespace Standards.Rfc9180Second
open Rfc8032 (ascii)
variable {w : ℕ} {α β : Type}

theorem bind_eq_ok {x : Result α} {f : α → Result β} {b} : x >>= f = .ok b ↔ ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x <;> simp [bind, Except.bind]
theorem map_eq_ok {x : Result α} {f : α → β} {b} : f <$> x = .ok b ↔ ∃ a, x = .ok a ∧ f a = b := by
  cases x <;> simp [Functor.map, Except.map]
theorem seq_eq_ok {x : Result α} {f : Result (α → β)} {b} :
    f <*> x = .ok b ↔ ∃ g a, f = .ok g ∧ x = .ok a ∧ g a = b := by
  simp [seq_eq_bind_map, bind_eq_ok, map_eq_ok]
theorem ok_eq_pure (a : α) : (.ok a : Result α) = pure a := rfl
theorem pure_eq_ok {a b : α} : (pure a : Result α) = .ok b ↔ a = b := ⟨Except.ok.inj, congrArg _⟩
theorem unless_eq_ok {e : Error} {x : Option α} {a} : e.unless x = .ok a ↔ x = some a := by
  cases x <;> simp [Error.unless]

/-! ## 3 Notation -/

theorem I2OSP_eq_bytesBE (n : Fin (256 ^ w)) : I2OSP w n = bytesBE (.ofNat (8 * w) n) := by
  ext1 j hj
  simp [I2OSP, bytesBE, bytesLE, BitVec.extractLsb', Nat.shiftRight_eq_div_pow, pow_mul, Nat.mod_eq_of_lt n.isLt,
    Nat.sub_sub, Nat.add_comm 1]

theorem OS2IP_I2OSP (n : Fin (256 ^ w)) : OS2IP (I2OSP w n) = n := by
  ext; simp [OS2IP, I2OSP_eq_bytesBE, natOfBytesBE_bytesBE, pow_mul, Nat.mod_eq_of_lt n.isLt]

theorem OS2IP_injective : Function.Injective (OS2IP (w := w)) := fun _ _ e =>
  Sec1.octetsToInteger_injective (congrArg Fin.val e)

/-- The strings of `w` bytes correspond to the numbers below `256 ^ w`. -/
def strings (w : ℕ) : Vector Byte w ≃ Fin (256 ^ w) :=
  ⟨OS2IP, I2OSP w, fun _ => OS2IP_injective (OS2IP_I2OSP _), OS2IP_I2OSP⟩

theorem I2OSP_OS2IP (x : Vector Byte w) : I2OSP w (OS2IP x) = x := (strings w).left_inv x
theorem I2OSP_inj {m n : Fin (256 ^ w)} : I2OSP w m = I2OSP w n ↔ m = n := (strings w).symm.injective.eq_iff

theorem OS2IP_eq_ofDigits (x : Vector Byte w) : (OS2IP x).val = Nat.ofDigits 256 (x.toList.reverse.map (·.toNat)) := by
  simp only [OS2IP, natOfBytesBE]
  induction x.toList.reverse <;> simp_all [natOfBytesLE, Nat.ofDigits_cons]

theorem Rfc8017_eq (n : ℕ) (x : Vector Byte w) :
    Rfc8017.I2OSP n w = (if h : n < 256 ^ w then some (I2OSP w ⟨n, h⟩) else none) ∧ Rfc8017.OS2IP x = OS2IP x := by
  refine ⟨?_, rfl⟩
  by_cases h : n < 256 ^ w <;> simp [Rfc8017.I2OSP, h, I2OSP_eq_bytesBE, Nat.not_le.2, Nat.not_lt.1]
  congr 1; exact BitVec.eq_of_toNat_eq (by simp [pow_mul, Nat.mod_eq_of_lt h])

theorem I2OSP_xor (m n : Fin (256 ^ w)) (h) : I2OSP w ⟨m.val ^^^ n.val, h⟩ = I2OSP w m ^^^ I2OSP w n := by
  ext1 i hi
  rw [getElem_xor_bytes]; simp [I2OSP_eq_bytesBE, bytesBE, bytesLE, BitVec.ofNat_xor, BitVec.extractLsb'_xor]

theorem append_inj {a b : Vector Byte w} {x y : Bytes} : a.toList ++ x = b.toList ++ y ↔ a = b ∧ x = y :=
  ⟨fun e => (List.append_inj e (by simp)).imp_left Vector.toList_inj.1, by rintro ⟨rfl, rfl⟩; rfl⟩

theorem examples : [0x01] ++ [0x02, 0x03] ++ [0x04, 0x05, 0x06] = (I2OSP 6 0x010203040506).toList ∧
    I2OSP 2 0xF0F0 ^^^ I2OSP 2 0x1234 = I2OSP 2 0xE2C4 := by decide +kernel

/-! ## 4 and 9.6 Labels and the separation of domains -/

theorem suite_id_eq (a b c : Code) :
    (Scope.hpke a b c).suite_id = ascii "HPKE" ++ I2OSP 2 a ++ I2OSP 2 b ++ I2OSP 2 c := by
  simp [Scope.suite_id]

theorem length_suite_id (a b c : Code) :
    (Scope.kem a).suite_id.length = 5 ∧ (Scope.hpke a b c).suite_id.length = 10 := by
  simp [Scope.suite_id, ascii]

/-- The values of `suite_id` are distinct, and none is a prefix of another. -/
theorem prefix_free {s t : Scope} (h : s.suite_id <+: t.suite_id) : s = t := by
  have K : ascii "KEM" = [0x4B, 0x45, 0x4D] := by decide
  have H : ascii "HPKE" = [0x48, 0x50, 0x4B, 0x45] := by decide
  cases s <;> cases t <;> simp only [Scope.suite_id, K, H] at h
  · simpa [Vector.toList_inj, I2OSP_inj] using h.eq_of_length (by simp)
  · simp at h
  · simp at h
  · simpa [append_inj, Vector.toList_inj, I2OSP_inj] using h.eq_of_length (by simp)

/-- The labels in the document, by the place and the function. -/
def Scope.extractLabels : Scope → List Bytes
  | kem .. => ["eae_prk", "dkp_prk"].map ascii
  | hpke .. => ["psk_id_hash", "info_hash", "secret"].map ascii
def Scope.expandLabels : Scope → List Bytes
  | kem .. => ["shared_secret", "candidate", "sk"].map ascii
  | hpke .. => ["key", "base_nonce", "exp", "sec"].map ascii

theorem length_label (s : Scope) : ∀ l ∈ s.extractLabels ++ s.expandLabels, l.length ≤ 13 := by
  cases s <;> simp only [Scope.extractLabels, Scope.expandLabels] <;> decide

theorem header_inj {labels : Scope → List Bytes} (free : ∀ s, ∀ l ∈ labels s, ∀ l' ∈ labels s, l <+: l' → l = l')
    {s t : Scope} {l l' x y : Bytes} (hl : l ∈ labels s) (hl' : l' ∈ labels t)
    (h : s.header l ++ x = t.header l' ++ y) : s = t ∧ l = l' ∧ x = y := by
  have key {a b x y : Bytes} (h : a ++ x = b ++ y) : a <+: b ∨ b <+: a :=
    List.prefix_or_prefix_of_prefix ⟨x, rfl⟩ ⟨y, h.symm⟩
  simp only [Scope.header, List.append_assoc, List.append_cancel_left_eq] at h
  obtain rfl : s = t := (key h).elim prefix_free (prefix_free · |>.symm)
  rw [List.append_cancel_left_eq] at h
  obtain rfl : l = l' := (key h).elim (free _ _ hl _ hl') (free _ _ hl' _ hl · |>.symm)
  simpa using h

/-- The strings that the labeled functions pass to `Extract` and `Expand`. -/
theorem labeled_eq (F : KDF) (s : Scope) (l x : Bytes) :
    (∀ salt, F.LabeledExtract s salt l x = F.Extract salt (s.header l ++ x)) ∧
    ∀ prk (L : Code), F.LabeledExpand s prk l x L = F.Expand prk (I2OSP 2 L ++ s.header l ++ x) L :=
  ⟨fun _ => rfl, fun _ L => dif_yes L.isLt ..⟩

/-- The input of `Extract` determines the place, the label and the input of `LabeledExtract`. -/
theorem extract_separated {s t : Scope} {l l' x y : Bytes} (hl : l ∈ s.extractLabels) (hl' : l' ∈ t.extractLabels)
    (h : s.header l ++ x = t.header l' ++ y) : s = t ∧ l = l' ∧ x = y :=
  header_inj (by rintro (_ | _) <;> simp only [Scope.extractLabels] <;> decide) hl hl' h

theorem expand_separated {s t : Scope} {l l' x y : Bytes} {L L' : Code} (hl : l ∈ s.expandLabels)
    (hl' : l' ∈ t.expandLabels) (h : I2OSP 2 L ++ s.header l ++ x = I2OSP 2 L' ++ t.header l' ++ y) :
    L = L' ∧ s = t ∧ l = l' ∧ x = y := by
  rw [List.append_assoc, List.append_assoc] at h
  obtain ⟨e, h⟩ := List.append_inj h (by simp)
  exact ⟨I2OSP_inj.1 (Vector.toList_inj.1 e),
    header_inj (by rintro (_ | _) <;> simp only [Scope.expandLabels] <;> decide) hl hl' h⟩

/-- `F`, made to refuse every string that does not begin as those of `labeled_eq` do, with `s` and one of its labels. -/
abbrev KDF.only (F : KDF) (s : Scope) : KDF :=
  { F with
    Extract salt X := if ∃ l ∈ s.extractLabels, s.header l <+: X then F.Extract salt X else .error .tooLong
    Expand prk X L := if ∃ h : L < 256 ^ 2, ∃ l ∈ s.expandLabels, (I2OSP 2 ⟨L, h⟩).toList ++ s.header l <+: X
      then F.Expand prk X L else .error .tooLong }

private theorem only_eq (F : KDF) (s : Scope) (l : Bytes) :
    (l ∈ s.extractLabels → ∀ salt x, (F.only s).LabeledExtract s salt l x = F.LabeledExtract s salt l x) ∧
    (l ∈ s.expandLabels → ∀ prk x L, (F.only s).LabeledExpand s prk l x L = F.LabeledExpand s prk l x L) := by
  refine ⟨fun hl _ _ => if_yes ⟨l, hl, List.prefix_append ..⟩ .., fun hl _ _ _ => ?_⟩
  unfold KDF.LabeledExpand
  split
  · exact if_yes ⟨‹_›, l, hl, List.prefix_append ..⟩ ..
  · rfl

/-- DHKEM, the key schedule and the export give the KDF only strings that begin with their own scope and one of its
labels. -/
theorem labels_used (K : KEM) (F : KDF) (A : Option AEAD) (id : Code) :
    let s := Scope.hpke K.id F.id (A.elim 0xFFFF (·.id))
    let parts {F role} (c : Context ⟨K, F, A⟩ role) := (c.channel, c.exporter_secret)
    (∀ G, (DHKEM id G (F.only (.kem id))).encap = (DHKEM id G F).encap ∧
      (DHKEM id G (F.only (.kem id))).decap = (DHKEM id G F).decap) ∧
    (∀ G ∈ dhkems.map (·.2.1), ∀ ikm, ((DHKEM id G (F.only (.kem id))).DeriveKeyPair ikm : Result G.SK) =
      (DHKEM id G F).DeriveKeyPair ikm) ∧
    (∀ role mode shared_secret info psk psk_id,
      parts <$> KeySchedule ⟨K, F.only s, A⟩ role mode shared_secret info psk psk_id =
        parts <$> KeySchedule ⟨K, F, A⟩ role mode shared_secret info psk psk_id) ∧
    ∀ role channel secret, Context.Export (S := ⟨K, F.only s, A⟩) (role := role) ⟨channel, secret⟩ =
      Context.Export (S := ⟨K, F, A⟩) (role := role) ⟨channel, secret⟩ := by
  intro s parts
  have x (s : Scope) (l : String) (h : ascii l ∈ s.extractLabels) := (only_eq F s l).1 h
  have y (s : Scope) (l : String) (h : ascii l ∈ s.expandLabels) := (only_eq F s l).2 h
  refine ⟨fun _ => ?_, ?_, fun role mode _ _ psk psk_id => ?_, fun _ _ _ => ?_⟩
  · constructor <;> funext _ _ _ <;> simp only [Group.secret, ExtractAndExpand, x (.kem id) "eae_prk" (by simp [Scope.extractLabels]),
      y (.kem id) "shared_secret" (by simp [Scope.expandLabels])]
  · simp only [dhkems, List.map, List.forall_mem_cons, x (.kem id) "dkp_prk" (by simp [Scope.extractLabels]),
      y (.kem id) "candidate" (by simp [Scope.expandLabels]), y (.kem id) "sk" (by simp [Scope.expandLabels])]
    simp
  · cases A <;> simp [KeySchedule, Suite.schedule, Schedule.channel, Schedule.expand, Suite.scope, parts, s, x, y,
      Scope.extractLabels, Scope.expandLabels, seq_eq_bind_map]
    rfl
  · funext _ _; exact y s "sec" (by simp [s, Scope.expandLabels]) ..

/-! ## 4.1 The steps of DHKEM -/

section
variable (id : Code) (G : Group) (F : KDF)

theorem Encap_eq (pkR skE) : (DHKEM id G F).encap pkR none skE = (do
    let dh ← G.DH skE pkR
    let enc := G.SerializePublicKey (G.pk skE)
    let pkRm := G.SerializePublicKey pkR
    return (← ExtractAndExpand F id dh (enc.toList ++ pkRm), enc)) := by
  simp [Group.secret]

theorem Decap_eq (enc skR) : (DHKEM id G F).decap enc skR none = (do
    let pkE ← G.DeserializePublicKey enc
    let dh ← G.DH skR pkE
    let pkRm := G.SerializePublicKey (G.pk skR)
    ExtractAndExpand F id dh (enc.toList ++ pkRm)) := by
  simp [Group.secret]

theorem AuthEncap_eq (pkR skS skE) : (DHKEM id G F).encap pkR (some ⟨skS, rfl⟩) skE = (do
    let dh := (← G.DH skE pkR).toList ++ (← G.DH skS pkR)
    let enc := G.SerializePublicKey (G.pk skE)
    let pkRm := G.SerializePublicKey pkR
    let pkSm := G.SerializePublicKey (G.pk skS)
    return (← ExtractAndExpand F id dh (enc.toList ++ pkRm ++ pkSm), enc)) := by
  simp [Group.secret]

theorem AuthDecap_eq (enc skR pkS) : (DHKEM id G F).decap enc skR (some ⟨pkS, rfl⟩) = (do
    let pkE ← G.DeserializePublicKey enc
    let dh := (← G.DH skR pkE).toList ++ (← G.DH skR pkS)
    let pkRm := G.SerializePublicKey (G.pk skR)
    let pkSm := G.SerializePublicKey pkS
    ExtractAndExpand F id dh (enc.toList ++ pkRm ++ pkSm)) := by
  simp [Group.secret]
end

def Given.map {allowed : Bool} (f : α → β) (x : Given allowed α) : Given allowed β :=
  Option.map (Subtype.map f fun _ => id) x

/-- The holder of the private key recovers the secret. -/
class KEM.Correct (K : KEM) : Prop where
  decap_encap : ∀ {skR skS coins shared_secret enc}, K.encap (K.pk skR) skS coins = .ok (shared_secret, enc) →
    K.decap enc skR (skS.map K.pk) = .ok shared_secret

class Group.Correct (G : Group) : Prop where
  DH_comm : ∀ a b, G.DH a (G.pk b) = G.DH b (G.pk a)
  roundtrip : ∀ a, G.DeserializePublicKey (G.SerializePublicKey (G.pk a)) = .ok (G.pk a)

class AEAD.Correct (A : AEAD) : Prop where
  Open_Seal : ∀ {key nonce aad pt ct}, A.Seal key nonce aad pt = .ok ct → A.Open key nonce aad ct = .ok pt

theorem DHKEM.correct (id : Code) (G : Group) (F : KDF) [h : G.Correct] : (DHKEM id G F).Correct where
  decap_encap {skR skS skE _ _} e := by
    obtain ⟨_, e', ⟨⟩⟩ := map_eq_ok.1 e
    refine bind_eq_ok.2 ⟨_, h.roundtrip _, ?_⟩
    rcases skS with _ | ⟨skS, _⟩ <;> simpa [Given.map, Subtype.map, Group.secret, h.DH_comm skR] using e'

/-! ## 5.1 The key schedule -/

abbrev mode_base : Mode := ⟨false, false⟩
abbrev mode_psk : Mode := ⟨true, false⟩
abbrev mode_auth : Mode := ⟨false, true⟩
abbrev mode_auth_psk : Mode := ⟨true, true⟩

theorem table1 : [mode_base, mode_psk, mode_auth, mode_auth_psk].map Mode.value = [0x00, 0x01, 0x02, 0x03] := rfl

theorem Mode.value_injective : Function.Injective Mode.value := by
  rintro ⟨_ | _, _ | _⟩ ⟨_ | _, _ | _⟩ <;> simp [Mode.value]

theorem VerifyPSKInputs_eq (mode : Mode) (psk psk_id : Bytes) :
    (fun p => (p.psk, p.psk_id)) <$> VerifyPSKInputs mode psk psk_id =
      let got_psk := psk != []
      let got_psk_id := psk_id != []
      if got_psk != got_psk_id then .error .inconsistentPSK
      else if got_psk ∧ mode.value ∈ [0x00, 0x02] then .error .unneededPSK
      else if ¬got_psk ∧ mode.value ∈ [0x01, 0x03] then .error .missingPSK
      else .ok (psk, psk_id) := by
  rcases mode with ⟨_ | _, _ | _⟩ <;> cases psk <;> cases psk_id <;> rfl

theorem KeyScheduleContext.toList_serialize {Nh : ℕ} (c : KeyScheduleContext Nh) :
    c.serialize.toList = [c.mode.value] ++ c.psk_id_hash ++ c.info_hash := by
  simp only [serialize, Vector.toList_append]; rfl

theorem KeyScheduleContext.serialize_injective {Nh : ℕ} : Function.Injective (serialize (Nh := Nh)) := by
  rintro ⟨m, a, b⟩ ⟨m', a', b'⟩ e
  simpa [← Vector.toList_inj (xs := serialize _), toList_serialize, append_inj, Vector.toList_inj,
    Mode.value_injective.eq_iff] using e

variable {K : KEM} {F : KDF} {A : AEAD} {S : Suite} {role : Role}

theorem KeySchedule_eq (mode shared_secret info psk psk_id) :
    KeySchedule ⟨K, F, some A⟩ role mode shared_secret info psk psk_id = (do
      let s := Scope.hpke K.id F.id A.id
      let _ ← VerifyPSKInputs mode psk psk_id
      let psk_id_hash ← F.LabeledExtract s "" "psk_id_hash" psk_id
      let info_hash ← F.LabeledExtract s "" "info_hash" info
      let key_schedule_context := [mode.value] ++ psk_id_hash ++ info_hash
      let secret ← F.LabeledExtract s shared_secret "secret" psk
      let key ← F.LabeledExpand s secret "key" key_schedule_context A.Nk
      let base_nonce ← F.LabeledExpand s secret "base_nonce" key_schedule_context A.Nn
      let exporter_secret ← F.LabeledExpand s secret "exp" key_schedule_context F.Nh
      return ⟨⟨key, base_nonce, 0⟩, exporter_secret⟩) := by
  simp only [KeySchedule, VerifyPSKInputs]
  split <;> [skip; rfl]
  simp [Suite.schedule, Suite.scope, Schedule.channel, Schedule.expand, KeyScheduleContext.toList_serialize,
    seq_eq_bind_map, ok_eq_pure]

/-- An application that computes a key and a nonce under the identifier `0xFFFF` has the same exporter secret as
one that does not. -/
theorem exportOnly (h : A.id = 0xFFFF) {mode shared_secret info psk psk_id c}
    (e : KeySchedule ⟨K, F, some A⟩ role mode shared_secret info psk psk_id = .ok c) :
    KeySchedule ⟨K, F, none⟩ role mode shared_secret info psk psk_id = .ok ⟨(), c.exporter_secret⟩ := by
  simp only [KeySchedule, Suite.schedule, Suite.scope, Schedule.channel, Schedule.expand, seq_eq_bind_map,
    Option.elim, h, bind_assoc, bind_map_left, map_bind, Functor.map_map, bind_eq_ok, map_eq_ok] at e ⊢
  obtain ⟨_, _, _, _, _, _, _, _, _, -, _, -, _, _, rfl⟩ := e
  refine ⟨_, ‹_›, _, ‹_›, _, ‹_›, _, ‹_›, (), trivial, _, ‹_›, rfl⟩

theorem SetupS_eq (pkR info psk psk_id skS coins) :
    let setup (mode : Mode) (skS psk psk_id) := (do
      let (shared_secret, enc) ← S.kem.encap pkR skS coins
      return (enc, ← KeySchedule S .S mode shared_secret info psk psk_id))
    SetupS S pkR info {} coins = setup mode_base none [] [] ∧
    SetupS S pkR info {psk := (psk, psk_id)} coins = setup mode_psk none psk psk_id ∧
    SetupS S pkR info {sender := some skS} coins = setup mode_auth (some skS) [] [] ∧
    SetupS S pkR info ⟨(psk, psk_id), some skS⟩ coins = setup mode_auth_psk (some skS) psk psk_id := by
  simp [SetupS, Extras.KeySchedule, ascii]

theorem SetupR_eq (enc skR info psk psk_id pkS) :
    let setup (mode : Mode) (pkS psk psk_id) := (do
      let shared_secret ← S.kem.decap enc skR pkS
      KeySchedule S .R mode shared_secret info psk psk_id)
    SetupR S enc skR info {} = setup mode_base none [] [] ∧
    SetupR S enc skR info {psk := (psk, psk_id)} = setup mode_psk none psk psk_id ∧
    SetupR S enc skR info {sender := some pkS} = setup mode_auth (some pkS) [] [] ∧
    SetupR S enc skR info ⟨(psk, psk_id), some pkS⟩ = setup mode_auth_psk (some pkS) psk psk_id :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- The context of the recipient that has the same values, and what the recipient is given. -/
def Context.peer (c : Context S .S) : Context S .R := ⟨c.channel, c.exporter_secret⟩
def Extras.public (x : Extras K K.SK) : Extras K K.PK := ⟨x.psk, x.sender.map K.pk⟩

theorem SetupR_SetupS [h : S.kem.Correct] {skR info x coins enc c}
    (e : SetupS S (S.kem.pk skR) info x coins = .ok (enc, c)) : SetupR S enc skR info x.public = .ok c.peer := by
  obtain ⟨⟨_, _⟩, e, e'⟩ := bind_eq_ok.1 e
  obtain ⟨_, e', ⟨⟩⟩ := map_eq_ok.1 e'
  refine bind_eq_ok.2 ⟨_, h.decap_encap e, ?_⟩
  have : ∀ m s i p q, KeySchedule S .R m s i p q = Context.peer <$> KeySchedule S .S m s i p q := by
    simp [KeySchedule, Context.peer, seq_eq_bind_map]
  have sender : x.public.sender.isSome = x.sender.isSome := Option.isSome_map
  rw [Extras.KeySchedule, this, sender]; exact map_eq_ok.2 ⟨_, e', rfl⟩

/-! ## 5.2 Nonces and streams of messages -/

theorem ComputeNonce_eq (base_nonce : Vector Byte w) (seq) :
    ComputeNonce base_nonce seq = base_nonce ^^^ I2OSP w seq := by
  rw [ComputeNonce, I2OSP_xor, I2OSP_OS2IP]

theorem ComputeNonce_injective (base_nonce : Vector Byte w) : Function.Injective (ComputeNonce base_nonce) :=
  fun _ _ e => Fin.ext (by simpa [← Nat.xor_assoc] using congrArg ((OS2IP base_nonce).val ^^^ ·.val) (I2OSP_inj.1 e))

theorem ComputeNonce_zero (base_nonce : Vector Byte w) : ComputeNonce base_nonce 0 = base_nonce := by
  simp [ComputeNonce, I2OSP_OS2IP]

/-- A shorter sequence number, with zeros on the left. -/
theorem I2OSP_short (k : ℕ) (n : Fin (256 ^ w)) (h) :
    I2OSP (k + w) ⟨n, h⟩ = Vector.replicate k (0 : Byte) ++ I2OSP w n := by
  ext1 i hi
  simp only [I2OSP, Vector.getElem_ofFn, Vector.getElem_append, Vector.getElem_replicate, Fin.val_rev]
  split
  · rw [Nat.div_eq_of_lt (n.isLt.trans_le (Nat.pow_le_pow_right (by omega) (by omega)))]; rfl
  · congr 3; omega

theorem IncrementSeq_eq (seq : Fin (256 ^ w)) : Fin.val <$> IncrementSeq seq =
    if seq.val ≥ (1 <<< (8 * w)) - 1 then .error .MessageLimitReachedError else .ok (seq + 1) := by
  have := pow_eq w
  rw [IncrementSeq, Nat.one_shiftLeft]; split <;> split <;> first | rfl | omega

theorem step_eq (operation) (c : Context ⟨K, F, some A⟩ role) : (Context.step (α := α) operation).run c = (do
    let x ← operation c.channel.key (ComputeNonce c.channel.base_nonce c.channel.seq)
    let seq ← IncrementSeq c.channel.seq
    return (x, {c with channel := {c.channel with seq}})) := by
  simp [Context.step, StateT.run, seq_eq_bind_map]

/-- The context `n` messages later. -/
def Context.after (c : Context ⟨K, F, some A⟩ role) (n : ℕ) (h : c.channel.seq + n < 256 ^ A.Nn) :
    Context ⟨K, F, some A⟩ role := {c with channel := {c.channel with seq := ⟨_, h⟩}}

/-- Operations in a row succeed if and only if the sequence number stays in range and operation `i` succeeds with
the sequence number increased by `i`. -/
theorem mapM_step (operations : List _) (c c' : Context ⟨K, F, some A⟩ role) (xs : List α) :
    (operations.mapM Context.step).run c = .ok (xs, c') ↔
      ∃ h, c' = c.after operations.length h ∧ ∃ l : xs.length = operations.length, ∀ i : Fin operations.length,
        operations[i] c.channel.key (ComputeNonce c.channel.base_nonce ⟨c.channel.seq + i, by omega⟩) = .ok xs[i] := by
  induction operations generalizing c xs with
  | nil => simp only [List.mapM_nil, StateT.run_pure, pure_eq_ok]; simp [Context.after, and_comm, eq_comm]
  | cons f fs ih =>
    simp only [List.mapM_cons, StateT.run_bind, step_eq, bind_assoc, pure_bind, bind_eq_ok, Prod.exists,
      StateT.run_pure, pure_eq_ok, Prod.mk.injEq, List.length_cons, Fin.forall_fin_succ]
    constructor
    · rintro ⟨x, hx, seq, hs, ys, _, e, rfl, rfl⟩
      obtain ⟨h, rfl, l, hi⟩ := (ih ..).1 e
      unfold IncrementSeq at hs; split at hs <;> cases hs
      exact ⟨by simp at h; omega, by simp [Context.after, add_assoc, add_comm 1], by simp [l], hx,
        fun i => by simpa [add_assoc, add_comm 1] using hi i⟩
    · rintro ⟨h, rfl, l, h0, hi⟩
      obtain _ | ⟨x, ys⟩ := xs
      · cases l
      refine ⟨x, h0, ⟨c.channel.seq + 1, by omega⟩, dif_yes (by omega) .., ys, _, (ih ..).2 ⟨by simp; omega,
        by simp [Context.after, add_assoc, add_comm 1], by simpa using l,
        fun i => by simpa [add_assoc, add_comm 1] using hi i⟩, rfl, rfl⟩

/-- A context seals or opens fewer than `256 ^ Nn` messages. -/
theorem length_lt {operations : List _} {c c' : Context ⟨K, F, some A⟩ role} {xs : List α}
    (h : (operations.mapM Context.step).run c = .ok (xs, c')) : operations.length < 256 ^ A.Nn := by
  obtain ⟨h, -⟩ := (mapM_step ..).1 h; omega

theorem Context.Open_Seal [h : A.Correct] {aad pt ct} {c c' : Context ⟨K, F, some A⟩ .S}
    (e : (Context.Seal aad pt).run c = .ok (ct, c')) : (Context.Open aad ct).run c.peer = .ok (pt, c'.peer) := by
  simp only [Context.Seal, Context.Open, step_eq, bind_eq_ok, pure_eq_ok, Prod.mk.injEq] at e ⊢
  obtain ⟨_, e, _, e', rfl, rfl⟩ := e
  exact ⟨_, h.Open_Seal e, _, e', rfl, rfl⟩

/-- Ciphertexts that are opened in the order in which they were sealed give the plaintexts. -/
theorem open_seal_stream [A.Correct] (messages : List (Bytes × Bytes)) {sealed} {c c' : Context ⟨K, F, some A⟩ .S}
    (e : (messages.mapM fun (aad, pt) => (aad, Vector.toList ·) <$> Context.Seal aad pt).run c = .ok (sealed, c')) :
    (sealed.mapM fun (aad, ct) => (aad, ·) <$> Context.Open aad ct).run c.peer = .ok (messages, c'.peer) := by
  induction messages generalizing c sealed with
  | nil => cases e; rfl
  | cons m ms ih =>
    simp only [List.mapM_cons, StateT.run_bind, StateT.run_map, StateT.run_pure, bind_eq_ok, map_eq_ok,
      pure_eq_ok] at e
    obtain ⟨_, ⟨⟨_, _⟩, e, rfl⟩, ⟨_, _⟩, e', ⟨⟩⟩ := e
    simp only [List.mapM_cons, StateT.run_bind, StateT.run_map, Context.Open_Seal e, bind_eq_ok, map_eq_ok]
    exact ⟨_, ⟨_, rfl, rfl⟩, _, ih e', rfl⟩

/-! ## 6 Single-shot APIs -/

/-- A single message is sealed with the base nonce. -/
theorem Seal_eq (h : 0 < A.Nn) (aad pt) (key base_nonce exporter_secret) :
    (Context.Seal (K := K) (F := F) aad pt).run' ⟨⟨key, base_nonce, 0⟩, exporter_secret⟩ =
      A.Seal key base_nonce aad pt := by
  have : 1 < 256 ^ A.Nn := Nat.one_lt_pow h.ne' (by omega)
  simp [StateT.run'_eq, Context.Seal, step_eq, IncrementSeq, this, ComputeNonce_zero, ok_eq_pure]

theorem Open_Seal [K.Correct] [A.Correct] {skR info aad pt x coins enc ct}
    (e : Seal (F := F) (A := A) (K.pk skR) info aad pt x coins = .ok (enc, ct)) :
    Open (F := F) (A := A) enc skR info aad ct x.public = .ok pt := by
  simp only [Seal, Open, StateT.run'_eq, bind_eq_ok, map_eq_ok] at e ⊢
  obtain ⟨⟨_, _⟩, e, _, ⟨⟨_, _⟩, e', rfl⟩, ⟨⟩⟩ := e
  exact ⟨_, SetupR_SetupS (S := ⟨K, F, some A⟩) e, _, Context.Open_Seal e', rfl⟩

theorem ReceiveExport_SendExport [S.kem.Correct] {skR info exporter_context L x coins enc exported}
    (e : SendExport (S := S) (S.kem.pk skR) info exporter_context L x coins = .ok (enc, exported)) :
    ReceiveExport enc skR info exporter_context L x.public = .ok exported := by
  simp only [SendExport, ReceiveExport, bind_eq_ok, map_eq_ok] at e ⊢
  obtain ⟨⟨_, _⟩, e, _, e', ⟨⟩⟩ := e
  exact ⟨_, SetupR_SetupS e, e'⟩

/-- 9.8: both parties derive the same key and nonce. -/
theorem response_peer (c : Context ⟨K, F, some A⟩ .S) : response c.peer = response c := rfl

end Standards.Rfc9180Second
