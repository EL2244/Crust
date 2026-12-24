import Standards.Rfc9846.Lemmas
import Theorems.Rfc9846Second

/-! The two texts of RFC 9846 agree. The first has preconditions where the second gives `none`, and `none` where the
second gives alerts. -/
namespace Standards.Rfc9846Second.Agree
open Rfc5116 (AEAD)
open Rfc8032 (ascii)
open Rfc9846 hiding width elements HkdfLabel Place Handshake Extension ClientHello ServerHello KeyShareEntry
  CertificateVerify NewSessionTicket PskIdentity OfferedPsks Sender Mode Group CipherSuite covered ticketPSK Truncate
  offeredPsks mayUpdate nonce protect deprotect Finished AEAD_AES_128_CCM_8 SignatureScheme NamedGroup Random
  ProtocolVersion PskBinderEntry constant usable successor uint8 uint16 uint32 uint64 natOfBytesBE_bytesBE withinLimitGCM_iff
variable {α β : Type} {n floor ceiling : ℕ} {X : Bytes}

local macro "lengths" : tactic => `(tactic| first | omega | (simp [Fits] at *; omega))

/-! ## 3 Presentation language -/

theorem width (x : ℕ) : width x = Rfc9846.width x := by unfold Rfc9846Second.width Rfc9846.width ceilDiv; omega

theorem cut (n : ℕ) : cut n = fixed n := rfl

/-- `T` reads what `R` reads, seen through `f`. -/
def Reads (T : Ty) (R : Reader α) (f : α → T.Val) : Prop := ∀ X, T.read X = (R X).map (Prod.map f id)

theorem uint (n : ℕ) : Reads (.uint n) (number n) (·.toNat) := fun X => by
  have (x : Vector Byte n) : natOfBytesBE x % 2 ^ (8 * n) = value x := by
    rw [← value_eq, Nat.mod_eq_of_lt (by simpa [pow_mul] using value_lt x)]
  cases e : fixed n X <;> simp [Ty.read, number, cut, e, bind, StateT.bind, pure, StateT.pure, this]

theorem block (n : ℕ) : Reads (.block n) (fixed n) id := fun X => by simp [Ty.read, cut]

theorem prefixed (x : Opaque floor ceiling) : prefixed floor ceiling x = some x.encode := by
  simp [Rfc9846Second.prefixed, x.2, Opaque.encode, digits_eq, BitVec.ofNatLT_eq_ofNat]
  rw [width]

theorem string (floor ceiling : ℕ) : Reads (.string floor ceiling) (Opaque.read floor ceiling) (·.val) := fun X => by
  ext ⟨Y, rest⟩
  simp only [Ty.read, unprefixed_eq_some, Option.map_eq_some_iff, Prod.exists, Opaque.read_eq_some, Prod.map, id,
    Prod.mk.injEq]
  constructor
  · rintro ⟨Z, h, rfl⟩
    have legal := (Option.ite_none_right_eq_some.1 h).1
    exact ⟨⟨Y, legal⟩, rest, by rw [Option.some.inj ((prefixed ⟨Y, legal⟩).symm.trans h)], rfl, rfl⟩
  · rintro ⟨x, _, rfl, rfl, rfl⟩
    exact ⟨_, prefixed x, rfl⟩

theorem elements {T : Ty} {R : Reader α} {f} (h : Reads T R f) (X) :
    elements T.read X = (Rfc9846.elements R X).map (List.map f) := by
  fun_induction Rfc9846.elements R X
  · simp [Rfc9846Second.elements]
  · rename_i X _ ih
    rw [Rfc9846Second.elements, if_no ‹_›, h]
    cases R X with
    | none => rfl
    | some p => by_cases l : p.2.length < X.length <;> simp [l, ih, Option.bind_assoc, Option.map_eq_bind]

theorem vector {T : Ty} {R : Reader α} {f} (h : Reads T R f) (floor ceiling : ℕ) :
    Reads (.vector floor ceiling T) (vector R floor ceiling) (List.map f) := fun X => by
  have := string floor ceiling X
  simp only [Ty.read] at this ⊢
  rw [this]
  cases e : Opaque.read floor ceiling X <;> simp [Rfc9846.vector, elements h, bind, StateT.bind, e, liftM, monadLift,
    MonadLift.monadLift, StateT.lift, Option.map_bind, Option.bind_map]

theorem array (n : ℕ) : Reads (.array n uint8) (fixed n) (·.toList.map (·.toNat)) := fun X => by
  have (Y : Bytes) : Rfc9846Second.elements uint8.read Y = some (Y.map (·.toNat)) := by
    induction Y with
    | nil => simp [Rfc9846Second.elements]
    | cons b Y ih => rw [Rfc9846Second.elements]; simp [Ty.read, Rfc9846Second.cut] at ih ⊢; simp [ih]
  simp only [Ty.read, cut] at this
  cases e : fixed n X <;> simp [Ty.read, cut, e, this, Prod.map]

theorem followed (T U : Ty) (X) : (T ⨾ U).read X =
    (T.read X).bind fun a => (U.read a.2).bind fun b => some ((a.1, b.1), b.2) := rfl

theorem constant (n : ℕ) (v : BitVec (8 * n)) : Reads (.constant n v.toNat) (Rfc9846.constant n v) fun _ => () := fun X => by
  have : (Ty.constant n v.toNat).read X =
      ((Ty.uint n).read X).bind fun a => if a.1 = v.toNat then some ((), a.2) else none := by
    simp only [Ty.read]
    cases Rfc9846Second.cut n X <;> simp [Option.filter]
  rw [this, uint, Option.bind_map]
  simp only [Rfc9846.constant, bind, StateT.bind, Option.map_bind]
  refine Option.bind_congr fun a _ => ?_
  by_cases h : a.1 = v <;> simp [h, BitVec.toNat_inj, pure, StateT.pure]; rfl

theorem parse {T : Ty} {R : Reader α} {f} (h : Reads T R f) (X) : T.parse X = (decode R X).map f := by
  simp only [Ty.parse, decode, h X]
  cases R X <;> simp [Option.filter]

/-- What the first text encodes and reads again is what the second writes. -/
theorem write {T : Ty} {R : Reader α} {f} (h : Reads T R f) (proper : T.proper) {a} (e : R X = some (a, [])) :
    T.write (f a) = some X := by
  rw [← Ty.parse_eq_some proper, parse h, decode_eq_some.2 e]; rfl

/-! ## B.3 Structures -/

def handshake (m : Rfc9846.Handshake) : Handshake.Val := (m.msg_type.toNat, m.body)
def extension (e : Rfc9846.Extension) : Extension.Val := (e.extension_type.toNat, e.extension_data)
def code (c : Vector Byte 2) : CipherSuite.Val := c.toList.map (·.toNat)
def clientHello (m : Rfc9846.ClientHello) : ClientHello.Val := ((), m.random, m.legacy_session_id,
  m.cipher_suites.map code, m.legacy_compression_methods, m.extensions.map extension)
def serverHello (m : Rfc9846.ServerHello) : ServerHello.Val :=
  ((), m.random, m.legacy_session_id_echo, code m.cipher_suite, (), m.extensions.map extension)
def keyShare (e : Rfc9846.KeyShareEntry) : KeyShareEntry.Val := (e.group.toNat, e.key_exchange)
def signature (m : Rfc9846.CertificateVerify) : CertificateVerify.Val := (m.algorithm.toNat, m.signature)
def ticket (m : Rfc9846.NewSessionTicket) : NewSessionTicket.Val :=
  (m.ticket_lifetime.toNat, m.ticket_age_add.toNat, m.ticket_nonce, m.ticket, m.extensions.map extension)
def identity (i : Rfc9846.PskIdentity) : PskIdentity.Val := (i.identity, i.obfuscated_ticket_age.toNat)
def offered (o : Rfc9846.OfferedPsks) : OfferedPsks.Val := (o.identities.map identity, o.binders.map (·.val))

/-- A structure is read field by field in both texts. -/
local macro "fields " "[" l:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic| (
  intro X
  simp only [followed, uint _ _, block _ _, string _ _ _, array _ _, $l,*]
  simp [bind, StateT.bind, pure, StateT.pure, Option.bind_map, Option.map_bind, Option.bind_assoc, Function.comp_def,
    show Rfc9846Second.width 255 = 1 from by decide, show Rfc9846Second.width 65535 = 2 from by decide]))

theorem Handshake.read : Reads Handshake Rfc9846.Handshake.read handshake := by
  fields [Rfc9846.Handshake.read]; rfl
theorem Extension.read : Reads Extension Rfc9846.Extension.read extension := by
  fields [Rfc9846.Extension.read]; rfl
theorem KeyShareEntry.read : Reads KeyShareEntry Rfc9846.KeyShareEntry.read keyShare := by
  fields [Rfc9846.KeyShareEntry.read]; rfl
theorem KeyShareClientHello.read : Reads KeyShareClientHello KeyShareClientHello.read (List.map keyShare) :=
  vector KeyShareEntry.read _ _
theorem CertificateVerify.read : Reads CertificateVerify Rfc9846.CertificateVerify.read signature := by
  fields [Rfc9846.CertificateVerify.read]; rfl
theorem NewSessionTicket.read : Reads NewSessionTicket Rfc9846.NewSessionTicket.read ticket := by
  fields [Rfc9846.NewSessionTicket.read, vector Extension.read _ _ _]; rfl
theorem PskIdentity.read : Reads PskIdentity Rfc9846.PskIdentity.read identity := by
  fields [Rfc9846.PskIdentity.read]; rfl
theorem OfferedPsks.read : Reads OfferedPsks Rfc9846.OfferedPsks.read offered := by
  fields [Rfc9846.OfferedPsks.read, vector PskIdentity.read _ _ _, vector (string _ _) _ _ _]; rfl


private theorem version (X) : (Ty.constant 2 0x0303).read X =
    (Rfc9846.constant 2 0x0303 X).map (Prod.map (fun _ => ()) id) := constant 2 0x0303 X
private theorem null (X) : (Ty.constant 1 0).read X = (Rfc9846.constant 1 0 X).map (Prod.map (fun _ => ()) id) :=
  constant 1 0 X

theorem ClientHello.read : Reads ClientHello Rfc9846.ClientHello.read clientHello := by
  fields [Rfc9846.ClientHello.read, version, vector Extension.read _ _ _, vector (array _) _ _ _]; rfl
theorem ServerHello.read : Reads ServerHello Rfc9846.ServerHello.read serverHello := by
  fields [Rfc9846.ServerHello.read, version, null, vector Extension.read _ _ _]; rfl

theorem extensionData :
    extensionData ExtensionType.key_share.toNat HandshakeType.client_hello.toNat = KeyShareClientHello ∧
    extensionData ExtensionType.key_share.toNat HandshakeType.server_hello.toNat = KeyShareEntry ∧
    extensionData ExtensionType.pre_shared_key.toNat HandshakeType.client_hello.toNat = OfferedPsks := ⟨rfl, rfl, rfl⟩

theorem opened {T : Ty} {R : Reader α} {f} (h : Reads T R f) (t : HandshakeType) (M) :
    opened t.toNat T M = (Handshake.select t R M).map f := by
  simp only [Rfc9846Second.opened, Handshake.select, parse Handshake.read, parse h]
  cases decode Rfc9846.Handshake.read M <;> simp [Option.filter, handshake, BitVec.toNat_inj]
  split <;> simp

theorem Handshake.write (m : Rfc9846.Handshake) : Handshake.write (handshake m) = some m.encode :=
  Agree.write Handshake.read rfl (Handshake.read_eq_some.2 (by simp))
theorem KeyShareEntry.write (e : Rfc9846.KeyShareEntry) : KeyShareEntry.write (keyShare e) = some e.encode :=
  Agree.write KeyShareEntry.read rfl (KeyShareEntry.read_eq_some.2 (by simp))
theorem CertificateVerify.write (m : Rfc9846.CertificateVerify) :
    CertificateVerify.write (signature m) = some m.encode :=
  Agree.write CertificateVerify.read rfl (CertificateVerify.read_eq_some.2 (by simp))

theorem HkdfLabel.write (l : Rfc9846.HkdfLabel) :
    HkdfLabel.write (l.length.toNat, l.label, l.context) = some l.encode := by
  simp [Ty.write, prefixed, HkdfLabel.encode, digits_eq, l.length.isLt]

/-! ## 4.2.3 Server Hello -/

theorem retryRandom : retryRandom = HelloRetryRequest.random := by decide +kernel

theorem isRetry (M) : isRetry M =
    (Handshake.select .server_hello Rfc9846.ServerHello.read M).map fun _ => isHelloRetryRequest M := by
  rw [Rfc9846Second.isRetry, show 2 = HandshakeType.server_hello.toNat from rfl, opened ServerHello.read]
  cases e : Handshake.select .. with
  | none => rfl
  | some m => simp [isHelloRetryRequest_eq e, serverHello, retryRandom]

theorem sentinel (tls12) : digits 8 (sentinel tls12) = if tls12 then downgrade12 else downgrade11 := by
  cases tls12 <;> decide +kernel

theorem marked (random tls12) : marked random tls12 = overwrite random (if tls12 then downgrade12 else downgrade11) := by
  rw [← Vector.toList_inj, marked_eq, overwrite, Vector.toList_append, toList_first, sentinel]

theorem checkDowngrade (random) : checkDowngrade random = .ok () ↔ notDowngraded random := by
  have : value random % 256 ^ 8 = value (first 8 (random.toList.drop 24)) := by
    have := value_append (random.toList.take 24) (random.toList.drop 24)
    have := value_lt (random.toList.drop 24)
    simp [List.take_of_length_le] at *; omega
  have e (b) : value (first 8 (random.toList.drop 24)) = Rfc9846Second.sentinel b ↔
      first 8 (random.toList.drop 24) = digits 8 (Rfc9846Second.sentinel b) := by
    rw [← Vector.toList_inj, eq_digits_iff (by cases b <;> decide)]; simp
  simp only [Rfc9846Second.checkDowngrade, forbid_eq_ok, this, notDowngraded, List.mem_cons, e, sentinel]
  simp

/-! ## 4.1 The transcript hash -/

def place : Rfc9846.Place → Place
  | .ClientHello1 => .clientHello₁
  | .HelloRetryRequest => .helloRetryRequest
  | .ClientHello2 => .clientHello₂
  | .ServerHello => .serverHello
  | .EncryptedExtensions => .encryptedExtensions
  | .server_CertificateRequest => .certificateRequest
  | .server_Certificate => .serverCertificate
  | .server_CertificateVerify => .serverCertificateVerify
  | .server_Finished => .serverFinished
  | .EndOfEarlyData => .endOfEarlyData
  | .client_Certificate => .clientCertificate
  | .client_CertificateVerify => .clientCertificateVerify
  | .client_Finished => .clientFinished

theorem sequence : Place.sequence = sequence.map place := rfl

theorem range (T : Transcript) (last) : (place last).range.filterMap T = MainHandshake.upTo (T ∘ place) last := by
  rw [MainHandshake.upTo, ← List.filterMap_map]
  cases last <;> rfl

/-- The first text knows a HelloRetryRequest by its contents, and the second by its place. -/
structure Placed (T : Transcript) : Prop where
  hello : (T .clientHello₁).isSome
  retry : ∀ p M, T p = some M → (isHelloRetryRequest M ↔ p = .helloRetryRequest)

theorem exists_placed : ∃ T, Placed T ∧ (T .helloRetryRequest).isSome := by
  obtain ⟨M, e⟩ := Option.isSome_iff_exists.1 (show (message 2 ServerHello
    ((), Rfc9846Second.retryRandom, [], [0x13, 1], (), [(43, [3, 4])])).isSome by decide +kernel)
  have := isRetry M
  rw [Rfc9846Second.isRetry, (opened_eq_some rfl).2 e] at this
  obtain ⟨_, -, retry⟩ := Option.map_eq_some_iff.1 this.symm
  refine ⟨fun | .clientHello₁ => some [] | .helloRetryRequest => M | _ => none, ⟨rfl, fun p N h => ?_⟩, rfl⟩
  cases p <;> cases h
  exacts [by decide, by simp [retry]]

variable (H : Hash)

theorem hash (M h) : hash H M = some (H M h) := dif_yes h ..
theorem HMAC (K text h) : HMAC H K text = some (Rfc2104.HMAC H K text h) := dif_yes h ..
theorem Extract (salt IKM h) : Extract H salt IKM = some (Rfc5869.HKDF_Extract H salt IKM h) := dif_yes h ..

variable [SuiteHash H]

theorem messageHash (M h) : messageHash H M = some (message_hash H M h) := by
  have := SuiteHash.sizes (Hash := H)
  rw [messageHash_eq (by omega), hash H M h, message_hash, BitVec.ofNatLT_eq_ofNat]; rfl

theorem through {T} (placed : Placed T) (last) {more : List Bytes} (plain : ∀ M ∈ more, ¬isHelloRetryRequest M) (h) :
    (T.through H (place last)).map (· ++ more.flatten) =
      some (transcript H (MainHandshake.upTo (T ∘ place) last ++ more) h) := by
  obtain ⟨hello, e₁⟩ := Option.isSome_iff_exists.1 placed.hello
  by_cases retried : .helloRetryRequest ∉ (place last).range ∨ T .helloRetryRequest = none
  · rw [through_of_no_retry retried, transcript_of_not, range]
    · simp
    · intro M hM
      rcases List.mem_append.1 (List.mem_of_getElem? hM) with m | m
      · obtain ⟨p, hp, e⟩ := List.mem_filterMap.1 (range T last ▸ m)
        rw [placed.retry p M e]
        rintro rfl
        simp_all
      · exact plain M m
  · obtain ⟨retry, e₂⟩ := Option.ne_none_iff_exists'.1 (not_or.1 retried).2
    have ne : place last ≠ .clientHello₁ := fun e => retried (.inl (by rw [e]; decide))
    have e : MainHandshake.upTo (T ∘ place) last = hello :: retry :: ((place last).range.drop 2).filterMap T := by
      rw [← range]
      cases last <;> first | contradiction | simp [Place.range, Place.sequence, place, List.takeWhile, e₁, e₂]
    generalize MainHandshake.upTo .. = l at *
    subst e
    rw [through_of_retry e₁ e₂ ne, messageHash H hello (by lengths)]
    simp [transcript, placed.retry _ _ e₂]

/-! ## 7 Cryptographic computations -/

theorem ExpandLabel (S : Secret H) (L : Label) (C : Opaque 0 255) (n h) :
    ExpandLabel H S L C n = some (HKDF_Expand_Label H S L C n h) := by
  have := SuiteHash.sizes (Hash := H)
  have e := HkdfLabel.write (hkdfLabel L C n)
  have := (hkdfLabel L C n).length_encode
  rw [Rfc9846Second.ExpandLabel, show Ty.write Rfc9846Second.HkdfLabel (n, ascii "tls13 " ++ L, C.val) = _ from e]
  exact dif_yes (by lengths) ..

theorem DeriveSecret (S : Secret H) (L : Label) (M h) :
    DeriveSecret H S L (transcript H M h) = some (Derive_Secret H S L M h) := by
  have := length_transcript H M h
  rw [Rfc9846Second.DeriveSecret, hash H _ (by lengths)]
  exact ExpandLabel H S L (context H _) ..

def sender : Rfc9846.Sender → Sender
  | .client => .client
  | .server => .server

section
variable {H} {c : Connection} {t : Term} {S : Secret H}

omit [SuiteHash H] in
theorem input (T) (i) : Connection.input H ⟨none, none, T⟩ i = zero H := by cases i <;> simp [Connection.input, zero]

theorem derive_empty (e : c.secret H t = some S) (s hs) :
    c.secret H (.derive t s none) = some (Derive_Secret H S (label s hs) [] (fits_nil H)) := by
  simp only [Connection.secret, e]
  exact DeriveSecret H S (label s hs) [] _

theorem derive (placed : Placed c.transcript) (e : c.secret H t = some S) (s hs last h) :
    c.secret H (.derive t s (place last)) =
      some (Derive_Secret H S (label s hs) (MainHandshake.upTo (c.transcript ∘ place) last) h) := by
  have := through H placed last (more := []) nofun (by simpa using h)
  simp only [List.flatten_nil, List.append_nil, Option.map_id'] at this
  simp only [Connection.secret, e, Option.elim, this]
  exact DeriveSecret H S (label s hs) _ h

omit [SuiteHash H] in
theorem early (h) : c.secret H earlySecret = some (Early_Secret H (c.input H .PSK) h) :=
  Extract H _ _ (by have := H.sizes; lengths)

theorem binderKey (e : c.secret H earlySecret = some S) (external) :
    c.secret H (binderKey external) = some (binder_key H S (if external then .external else .resumption)) := by
  cases external <;> exact derive_empty e ..

theorem handshakeSecret (e : c.secret H earlySecret = some S) (h) :
    c.secret H handshakeSecret = some (Handshake_Secret H S (c.input H .shared) h) := by
  rw [Rfc9846Second.handshakeSecret, Connection.secret, derive_empty e _ (by decide)]
  exact Extract H _ _ (by have := H.sizes; lengths)

theorem mainSecret (e : c.secret H Rfc9846Second.handshakeSecret = some S) :
    c.secret H mainSecret = some (Main_Secret H S) := by
  rw [Rfc9846Second.mainSecret, Connection.secret, derive_empty e _ (by decide), show c.input H .zero = zero H from
    input (fun _ => none) .zero]
  exact Extract H _ _ (by have := H.sizes; lengths)

variable (placed : Placed c.transcript)
include placed

/-- The first text reads "ClientHello" as the first one. -/
theorem from_early (e : c.secret H earlySecret = some S) (h) :
    c.secret H (clientEarlyTrafficSecret .clientHello₁) = some (client_early_traffic_secret H (c.transcript ∘ place) S h) ∧
    c.secret H (earlyExporterSecret .clientHello₁) = some (early_exporter_secret H (c.transcript ∘ place) S h) :=
  ⟨derive placed e _ _ .ClientHello1 h, derive placed e _ _ .ClientHello1 h⟩

theorem from_handshake (e : c.secret H Rfc9846Second.handshakeSecret = some S) (h) :
    c.secret H (handshakeTrafficSecret .client) = some (client_handshake_traffic_secret H (c.transcript ∘ place) S h) ∧
    c.secret H (handshakeTrafficSecret .server) = some (server_handshake_traffic_secret H (c.transcript ∘ place) S h) :=
  ⟨derive placed e _ _ .ServerHello h, derive placed e _ _ .ServerHello h⟩

theorem from_main (e : c.secret H Rfc9846Second.mainSecret = some S) (h h') :
    c.secret H (applicationTrafficSecret₀ .client) =
      some (client_application_traffic_secret_0 H (c.transcript ∘ place) S h) ∧
    c.secret H (applicationTrafficSecret₀ .server) =
      some (server_application_traffic_secret_0 H (c.transcript ∘ place) S h) ∧
    c.secret H exporterSecret = some (exporter_secret H (c.transcript ∘ place) S h) ∧
    c.secret H resumptionSecret = some (resumption_secret H (c.transcript ∘ place) S h') :=
  ⟨derive placed e _ _ .server_Finished h, derive placed e _ _ .server_Finished h,
    derive placed e _ _ .server_Finished h, derive placed e _ _ .client_Finished h'⟩

end

theorem generation {c : Connection} {s S} (e : c.secret H (applicationTrafficSecret₀ s) = some S) (N) :
    c.secret H (applicationTrafficSecret s N) = some (application_traffic_secret H S N) := by
  induction N with
  | zero => exact e
  | succ N ih =>
    exact (congrArg (·.bind fun x => nextSecret H x) ih).trans (ExpandLabel H _ (label "traffic upd") empty ..)

/-- The values of the terms are these traffic secrets. -/
structure Holds (c : Connection) (T : TrafficSecrets H) : Prop where
  early : c.secret H (clientEarlyTrafficSecret .clientHello₁) = some T.client_early_traffic_secret
  handshake : ∀ s, c.secret H (handshakeTrafficSecret (sender s)) = some (T.handshake_traffic_secret s)
  application : ∀ s, c.secret H (applicationTrafficSecret₀ (sender s)) = some (T.application_traffic_secret_0 s)

def traffic : DataType → Traffic
  | .early => .early
  | .initialHandshake s => .handshake (sender s)
  | .application s N => .application (sender s) N

theorem table3 {c T} (h : Holds H c T) : ∀ d, c.secret H (traffic d).secret = some (T.secret H d)
  | .early => h.early
  | .initialHandshake s => h.handshake s
  | .application s N => generation H (h.application s) N

theorem Exporter (S : Secret H) (L : Label) (C n h) : Exporter H S L (some C) n = some (TLS_Exporter H S L C n h) := by
  simp only [Rfc9846Second.Exporter, Option.toList, List.flatten_singleton, hash H C h.1,
    show Rfc9846Second.DeriveSecret H S L [] = _ from DeriveSecret H S L [] (fits_nil H)]
  exact ExpandLabel H _ (label "exporter") (context H _) ..

/-! ## 4.5 to 4.7 -/

def mode : Rfc9846.Mode → Mode
  | .Server => .server
  | .Client => .client
  | .Post_Handshake request N => .postHandshake .client request N

theorem baseKey {c T} (h : Holds H c T) : ∀ m, c.secret H (mode m).baseKey = some (Base_Key H T m)
  | .Server => h.handshake .server
  | .Client => h.handshake .client
  | .Post_Handshake _ N => generation H (h.application .client) N

theorem context {T} (placed : Placed T) (m) {more : List Bytes} (plain : ∀ M ∈ more, ¬isHelloRetryRequest M)
    (request : ∀ M N, m = .Post_Handshake M N → ¬isHelloRetryRequest M) (h) :
    ((mode m).context H T).map (· ++ more.flatten) =
      some (transcript H (Handshake_Context (T ∘ place) m ++ more) h) := by
  cases m with
  | Server => exact through H placed .server_CertificateRequest plain h
  | Client => exact through H placed .EndOfEarlyData plain h
  | Post_Handshake M N =>
    simpa [Handshake_Context, mode, Mode.context, place, Function.comp_def] using through H placed .client_Finished
      (more := M :: more) (List.forall_mem_cons.2 ⟨request M N rfl, plain⟩) (by simpa [Handshake_Context] using h)

omit [SuiteHash H] in
theorem covered (s) (content : Vector Byte H.L) : covered (sender s) content = Rfc9846.covered H s content := by
  cases s <;> rfl

theorem signedString (s) {context certificate M h} (e : context ++ certificate = transcript H M h) :
    signedString H (sender s) context certificate = some (Rfc9846.covered H s (Transcript_Hash H M h)) := by
  have := length_transcript H M h
  rw [Rfc9846Second.signedString, e, hash H _ (by lengths), ← covered]; rfl

theorem finishedKey (S : Secret H) : finishedKey H S = some (finished_key H S) :=
  ExpandLabel H S (label "finished") empty ..

theorem mac (S : Secret H) {M} (h) : mac H H S M = some (Rfc2104.HMAC H (finished_key H S) (H M h)
    (by have := SuiteHash.sizes (Hash := H); lengths)) := by
  rw [Rfc9846Second.mac, finishedKey, hash H M h]
  exact HMAC H ..

theorem verifyData {c T} (holds : Holds H c T) (placed : Placed c.transcript) (m) {certificate verify : Option Bytes}
    (plain : ∀ M ∈ certificate.toList ++ verify.toList, ¬isHelloRetryRequest M)
    (request : ∀ M N, m = .Post_Handshake M N → ¬isHelloRetryRequest M) (h) :
    verifyData H c (mode m) certificate verify =
      some (verify_data H (Base_Key H T m) (Handshake_Context (c.transcript ∘ place) m) certificate verify h) := by
  obtain ⟨X, e, f⟩ := Option.map_eq_some_iff.1 (context H placed m plain request (by simpa using h))
  simp only [List.flatten_append, ← List.append_assoc] at f
  simp only [Rfc9846Second.verifyData, baseKey H holds, e, Option.bind_eq_bind, Option.bind_some, f]
  exact mac H ..

theorem Finished (v : Vector Byte H.L) : message 20 (Finished H.L) v = some (Rfc9846.Finished H v).encode :=
  Handshake.write (Rfc9846.Finished H v)

theorem checkMAC (S : Secret H) (context c v h) {X M} (e : Ty.write Handshake (20, X) = some M) :
    checkMAC H (verify_data H S context c v h) X = .ok () ↔ Finished.verify H S context c v M h := by
  have f := Handshake.write (Rfc9846.Finished H (verify_data H S context c v h))
  rw [checkMAC_eq_ok, Finished.verify_iff]
  refine ⟨fun x => Option.some.inj (e.symm.trans (x ▸ f)), fun x => ?_⟩
  rw [← x, ← Ty.parse_eq_some rfl, (Ty.parse_eq_some rfl).2 e] at f
  exact (Prod.mk.inj (Option.some.inj f)).2

theorem ticketPSK (S : Secret H) (nonce : Opaque 0 255) : ticketPSK H S nonce = some (Rfc9846.ticketPSK H S nonce) :=
  ExpandLabel H S (label "resumption") nonce ..

theorem mayUpdate (N) : mayUpdate 0 N = Rfc9846.mayUpdate N := by simp [Rfc9846Second.mayUpdate, Rfc9846.mayUpdate]

/-! ## 4.3.11, 8.3 Pre-shared keys -/

theorem obfuscatedAge (age add : BitVec 32) :
    (obfuscatedAge age.toNat add.toNat).val = (obfuscated_ticket_age age add).toNat := by
  simp [Rfc9846Second.obfuscatedAge, obfuscated_ticket_age, BitVec.toNat_add]; omega

theorem usable (age) (lifetime : BitVec 32) : usable age lifetime.toNat = Rfc9846.usable lifetime age := by
  simp only [Rfc9846Second.usable, Rfc9846.usable, decide_eq_decide, ne_eq, ← BitVec.toNat_inj]
  simp; omega

theorem recoveredAge (age add : BitVec 32) :
    (recoveredAge age.toNat add.toNat).val = (clients_ticket_age age add).toNat := by
  have := add.isLt
  simp [Rfc9846Second.recoveredAge, clients_ticket_age, BitVec.toNat_sub]; omega

theorem expectedArrivalTime (time RTT : ℕ) (age add : BitVec 32) : expectedArrivalTime time RTT age.toNat add.toNat =
    expected_arrival_time (adjusted_creation_time time RTT) (clients_ticket_age age add) := by
  simp [Rfc9846Second.expectedArrivalTime, recoveredAge, expected_arrival_time, adjusted_creation_time]

theorem offeredPsks (M) : offeredPsks M = (Rfc9846.offeredPsks M).map offered := by
  rw [Rfc9846Second.offeredPsks, show 1 = HandshakeType.client_hello.toNat from rfl, opened ClientHello.read,
    Rfc9846.offeredPsks]
  cases Handshake.select .. with
  | none => rfl
  | some m =>
    simp [clientHello, List.getLast?_map]
    cases m.extensions.getLast? <;>
      simp [Option.filter, extension, parse OfferedPsks.read, ExtensionType.pre_shared_key, BitVec.toNat_eq]
    split <;> simp

theorem Truncate (M) : Truncate M = Rfc9846.Truncate M := by
  rw [Rfc9846Second.Truncate, offeredPsks]
  cases e : Rfc9846.Truncate M with
  | none => cases e' : Rfc9846.offeredPsks M <;> simp_all [Rfc9846.Truncate]
  | some T =>
    obtain ⟨psks, e, B, contents, rfl⟩ := Truncate_append e
    have : (psks.binders.map (·.val)).mapM PskBinderEntry.write = some (psks.binders.map (·.encode)) := by
      simp only [List.mapM_map, Function.comp_def, Ty.write, prefixed, ← Option.pure_def, List.mapM_pure]
    have : binders.write (psks.binders.map (·.val)) = some B.encode := by
      rw [Ty.write, this, ← prefixed B, contents]; rfl
    simp only [e, offered, this, Option.map_some, Option.bind_eq_bind, Option.bind_some]
    simp [Rfc9846Second.cut]

/-- The first text hashes with the function of the PSK. -/
theorem binder (N : Hash) [SuiteHash N] (PSK external h) (retry : Option (Bytes × Bytes)) {M T}
    (e : Rfc9846Second.Truncate M = some T) (hr : ∀ r ∈ retry, isHelloRetryRequest r.2) (h') :
    binder .associated H PSK external (retry.map (N, ·)) M = some (Rfc9846.PskBinderEntry H N
      (binder_key H (Early_Secret H PSK h) (if external then .external else .resumption))
      (retry.elim [] fun r => [r.1, r.2]) T h') := by
  have key := binderKey (c := ⟨PSK, none, fun _ => none⟩) (early h) external
  have : binderMessages (retry.map (N, ·)) M = some (transcript N _ h'.2) := by
    obtain _ | ⟨hello, retry⟩ := retry
    · simp [binderMessages, e, transcript]
    · simp [binderMessages, e, transcript, hr _ rfl, messageHash N hello (by lengths)]
  simp only [Rfc9846Second.binder, key, this]
  cases retry <;> exact mac H ..

/-! ## B.4, 7.3 Cipher suites and traffic keys -/

abbrev suiteOf (S : Rfc9846.CipherSuite) : Suite := ⟨S.AEAD, S.HASH⟩

theorem suite {c S} : suite c = some S ↔ ∃ S' ∈ cipherSuites, c = code S'.VALUE ∧ S = suiteOf S' := by
  constructor
  · intro h; unfold Rfc9846Second.suite at h
    split at h <;> cases h <;> simp [cipherSuites, code, suiteOf]
  · simp only [cipherSuites, List.mem_cons, List.not_mem_nil, or_false]
    rintro ⟨_, rfl | rfl | rfl | rfl | rfl, rfl, rfl⟩ <;> rfl

theorem Usable (A : AEAD) : SuiteAEAD A ↔ Usable A ∧ 2 ^ 14 + 1 ≤ A.P_MAX ∧ 5 ≤ A.A_MAX ∧ A.N_MIN ≤ 255 :=
  ⟨fun h => ⟨⟨not_lt.1 h.nonce, fun p => not_lt.1 (h.expansion p)⟩, h.sizes⟩,
    fun h => ⟨not_lt.2 h.1.1, fun p => not_lt.2 (h.1.2 p), h.2⟩⟩

theorem trafficKeys (S : Rfc9846.CipherSuite) (secret : Secret S.HASH) :
    trafficKeys (suiteOf S) secret = some ⟨write_key S secret, write_iv S secret⟩ := by
  refine Option.bind_eq_some_iff.2 ⟨write_key S secret, ExpandLabel S.HASH secret (label "key") empty .., ?_⟩
  exact Option.bind_eq_some_iff.2 ⟨_, ExpandLabel S.HASH secret (label "iv") empty .., rfl⟩

/-! ## 5 Record protocol -/

def plain (P : TLSPlaintext) : Record.Val := (P.type.toNat, P.legacy_record_version.toNat, P.fragment)
def cipher (C : TLSCiphertext) : Record.Val :=
  (C.opaque_type.toNat, C.legacy_record_version.toNat, C.encrypted_record)
def content (P : TLSPlaintext) : Content := ⟨P.type, P.fragment⟩

private theorem record {m} (h : Rfc9846.width m = 2 ∧ m < 2 ^ 16) (t : Byte) (v : BitVec 16) (x : Opaque 0 m) :
    Record.write (t.toNat, v.toNat, x) = some ([t] ++ (bytesBE (n := 2) v).toList ++ x.encode) := by
  have := x.2; have := t.isLt; have := v.isLt
  have one : (digits (Rfc9846Second.width 255) t.toNat).toList = [t] :=
    ((eq_digits_iff (n := 1) (by omega)).2 (by simp)).symm
  have two : (bytesBE (n := Rfc9846.width m) (.ofNat _ x.val.length)).toList =
      digits (Rfc9846Second.width 65535) x.val.length := by rw [← digits_eq, h.1]; rfl
  have : t.toNat < 256 ^ Rfc9846Second.width 255 := t.isLt
  simp [Ty.write, Rfc9846Second.prefixed, Opaque.encode, BitVec.ofNatLT_eq_ofNat, digits_eq 2,
    show x.val.length ≤ 65535 by omega, *]

theorem TLSPlaintext.write (P : TLSPlaintext) : Record.write (plain P) = some P.encode := record (by decide) ..
theorem TLSCiphertext.write (C : TLSCiphertext) : Record.write (cipher C) = some C.encode := record (by decide) ..

private theorem fields {t v : ℕ} {Y : Bytes} (h : Record.write (t, v, Y) = some X) : t < 2 ^ 8 ∧ v < 2 ^ 16 := by
  simp only [Ty.write, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.ite_none_right_eq_some] at h
  obtain ⟨_, ⟨a, -⟩, _, ⟨_, ⟨b, -⟩, -⟩, -⟩ := h
  exact ⟨a, b⟩

/-- The first text refuses a long record as it reads it. -/
theorem TLSPlaintext.read (X) : (Record.parse X).filter (·.2.2.length ≤ 2 ^ 14) = (decode TLSPlaintext.read X).map plain := by
  ext ⟨t, v, Y⟩
  simp only [Option.filter_eq_some_iff, Ty.parse_eq_some (T := Record) rfl, Option.map_eq_some_iff, decode_eq_some,
    TLSPlaintext.read_eq_some, List.append_nil, decide_eq_true_eq]
  refine ⟨fun ⟨h, l⟩ => ?_, fun ⟨P, e, h⟩ => ⟨e ▸ h ▸ TLSPlaintext.write P, by cases h; exact P.fragment.2.2⟩⟩
  let P : TLSPlaintext := ⟨.ofNatLT t (fields h).1, .ofNatLT v (fields h).2, Y, by omega⟩
  exact ⟨P, Option.some.inj (h.symm.trans (TLSPlaintext.write P)), rfl⟩

theorem TLSCiphertext.read (X) :
    (Record.parse X).filter (·.2.2.length ≤ 2 ^ 14 + 256) = (decode TLSCiphertext.read X).map cipher := by
  ext ⟨t, v, Y⟩
  simp only [Option.filter_eq_some_iff, Ty.parse_eq_some (T := Record) rfl, Option.map_eq_some_iff, decode_eq_some,
    TLSCiphertext.read_eq_some, List.append_nil, decide_eq_true_eq]
  refine ⟨fun ⟨h, l⟩ => ?_, fun ⟨C, e, h⟩ => ⟨e ▸ h ▸ TLSCiphertext.write C, by cases h; exact C.encrypted_record.2.2⟩⟩
  let C : TLSCiphertext := ⟨.ofNatLT t (fields h).1, .ofNatLT v (fields h).2, Y, by omega⟩
  exact ⟨C, Option.some.inj (h.symm.trans (TLSCiphertext.write C)), rfl⟩

/-- The first text leaves the rules on types to the state machine. -/
theorem plainRecord (P : TLSPlaintext) (initial : Bool)
    (version : P.legacy_record_version = if initial then 0x0301 else 0x0303) : plainRecord (content P) initial =
      if P.type ∈ [20, 21, 22] ∧ ¬(content P).void then some P.encode else none := by
  have : (if initial then 0x0301 else 0x0303) = P.legacy_record_version.toNat := by cases initial <;> simp [version]
  simp only [Rfc9846Second.plainRecord, guard, this, show (content P).fragment.length ≤ 2 ^ 14 from P.fragment.2.2,
    and_true]
  split_ifs <;> first | contradiction | rfl | exact TLSPlaintext.write P

theorem receivePlain (P : TLSPlaintext) (c) : receivePlain (plain P) = .ok c ↔
    c = content P ∧ P.type ∈ [20, 21, 22] ∧ (P.type = 20 → P.fragment.val = [1]) := by
  have := P.fragment.2
  simp [Rfc9846Second.receivePlain, bind_eq_ok, forbid_eq_ok, plain, content, pure, Except.pure, BitVec.toNat_eq]
  grind

theorem additionalData (t : Byte) (v : BitVec 16) (n h) :
    additionalData t.toNat v.toNat n = additional_data t v n h := by
  have e := additional_data_append ⟨t, v, .replicate n 0, by simpa⟩ (by simpa)
  rw [additionalData_append (TLSCiphertext.write _)] at e
  simpa [Vector.toList_inj] using e.symm

theorem inner (I : TLSInnerPlaintext) : Content.inner ⟨I.type, I.content⟩ I.length_of_padding = I.encode := rfl

theorem unpadded (X) : unpadded X = (TLSInnerPlaintext.scan X).map fun I => ⟨I.type, I.content⟩ := by
  ext c
  simp only [unpadded_eq_some, Option.map_eq_some_iff, TLSInnerPlaintext.scan_eq_some]
  exact ⟨fun ⟨h, padding, e⟩ => ⟨⟨_, _, padding⟩, ⟨e, h⟩, rfl⟩, by rintro ⟨I, ⟨e, h⟩, rfl⟩; exact ⟨h, _, e⟩⟩

private theorem sendable (t : Byte) (Y : Bytes) : t ∈ [21, 22, 23] ∧ ¬Content.void ⟨t, Y⟩ ↔
    t ∈ [21, 22, 23] ∧ t ≠ ContentType.invalid ∧ Protectable t Y.length := by
  refine and_congr_right fun h => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> simp [Content.void, Protectable, ContentType.invalid, ContentType.change_cipher_spec,
    ContentType.alert, ContentType.handshake]

theorem successor (s : BitVec 64) : successor s.toFin = (Rfc9846.successor s).map (·.toFin) := by
  unfold Rfc9846Second.successor Rfc9846.successor
  split <;> rename_i h <;> simp at h <;> simp [h]

variable (A : AEAD)

theorem nonce (iv : Vector Byte (iv_length A)) (s : BitVec 64) : nonce iv s.toNat = Rfc9846.nonce A iv s := by
  have : 8 ≤ iv_length A := Nat.le_max_left ..
  rw [nonce_eq, Rfc9846.nonce]
  congr 1
  rw [← Vector.toList_inj, eq_comm, eq_digits_iff (s.isLt.trans_le (Nat.pow_le_pow_right (n := 256) (by omega) this)),
    Vector.toList_cast, Vector.toList_append, value_append, value_eq_zero.2 (by simp), value_eq, natOfBytesBE_bytesBE]
  simp [this]

variable [SuiteAEAD A] (key : Vector Byte A.K_LEN) (iv : Vector Byte (iv_length A)) (s : BitVec 64)

/-- The first text also protects the types that extensions may add. -/
theorem protect (P : TLSPlaintext) (padding) : protect ⟨key, iv⟩ s.toFin (content P) padding =
    if h : P.type ∈ [21, 22, 23] ∧ _ then some (Rfc9846.protect A key iv s P padding h.2).encode else none := by
  have length : ((content P).inner padding).length = P.fragment.val.length + 1 + padding := by
    simp [Content.inner, content]; omega
  have := SuiteAEAD.expansion (X := A) ((content P).inner padding).length
  have := SuiteAEAD.sizes (X := A)
  have := iv_length_admissible A
  have := sendable P.type P.fragment
  simp only [Rfc9846Second.protect, guard]
  split_ifs with a b b
  · rw [AEAD.tryEncrypt, dif_yes (by simp [ivLength, iv_length] at *; omega), ← TLSCiphertext.write]
    simp only [Rfc9846.protect, cipher, ← nonce, ← additionalData]
    rfl
  · exact absurd (by unfold content at *; grind) b
  · exact absurd (by unfold content at *; grind) a
  · rfl

omit [SuiteAEAD A] in
/-- The first text bounds the content, does not validate the version, and leaves inner types to the state machine. -/
theorem deprotect (C : TLSCiphertext) (c) : deprotect false .content ⟨key, iv⟩ s.toFin (cipher C) = .ok c ↔
    ∃ P, Rfc9846.deprotect A key iv s C = some P ∧ c = content P ∧ P.type ∈ [21, 22, 23] := by
  have := C.encrypted_record.2
  refine deprotect_eq_ok.trans ?_
  simp only [Rfc9846.deprotect, ← nonce, ← additionalData, Option.bind_eq_bind,
    Option.bind_eq_some_iff, TLSInnerPlaintext.scan_eq_some, Option.ite_none_left_eq_some,
    Option.dite_none_left_eq_some, pure, Option.some.injEq, not_not]
  constructor
  · rintro ⟨t, -, -, a, b, padding, e, l⟩
    have := (sendable ..).1 ⟨a, b⟩
    exact ⟨_, ⟨BitVec.eq_of_toNat_eq t, _, e, ⟨_, _, padding⟩, ⟨rfl, this.2.1⟩, this.2.2,
      Nat.not_lt.2 (Nat.le_of_lt_succ (by simpa using l)), rfl⟩, rfl, a⟩
  · rintro ⟨_, ⟨t, _, e, I, ⟨rfl, a⟩, b, l, rfl⟩, rfl, d⟩
    exact ⟨by rw [t]; rfl, nofun, this.2, d, ((sendable ..).2 ⟨d, a, b⟩).2, _, e, by simp [content] at *; omega⟩

theorem withinGCM : withinGCM = withinLimitGCM := rfl

end Standards.Rfc9846Second.Agree
