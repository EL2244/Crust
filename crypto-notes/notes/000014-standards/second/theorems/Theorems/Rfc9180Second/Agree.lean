import Theorems.Rfc9180
import Theorems.Rfc9180Second

/-!
# RFC 9180: the two texts agree

The library gives `none` for every error and has limits on lengths as preconditions. Each result there is the result
here with the name of the error forgotten, and an input that violates a precondition there is an error here. A KDF of
the library is a KDF here, and an AEAD here is one of the library, which has no others. Groups and KEMs have other types
of keys, which `Keys` translates, so that the statements cover every key of either text.
-/
namespace Standards.Rfc9180Second.Agree
open Rfc8032 (ascii)
variable {α β : Type} {w : ℕ}

@[simp] theorem toOption_ok (a : α) : (.ok a : Result α).toOption = some a := rfl
@[simp] theorem toOption_pure (a : α) : (pure a : Result α).toOption = some a := rfl
@[simp] theorem toOption_error (e) : (.error e : Result α).toOption = none := rfl
@[simp] theorem toOption_bind (x : Result α) (f : α → Result β) :
    (x >>= f).toOption = x.toOption.bind fun a => (f a).toOption := by cases x <;> rfl
@[simp] theorem toOption_map (x : Result α) (f : α → β) : (f <$> x).toOption = x.toOption.map f := by cases x <;> rfl
@[simp] theorem toOption_unless (e : Error) (x : Option α) : (e.unless x).toOption = x := by cases x <;> rfl
theorem toOption_eq_some {x : Result α} {a} : x.toOption = some a ↔ x = .ok a := by cases x <;> simp

/-! ## 3 and 4 -/

theorem i2osp (n w h) : Rfc9180.I2OSP n w h = I2OSP w ⟨n, h⟩ :=
  Option.some.inj ((Option.some_get _).trans ((Rfc8017_eq n (I2OSP w ⟨n, h⟩)).1.trans (dif_yes h ..)))

def code (id : BitVec 16) : Code := id.toFin

theorem kem_suite_id (id) : (Rfc9180.KEM.suite_id id).toList = (Scope.kem (code id)).suite_id := by
  simp only [Rfc9180.KEM.suite_id, Vector.toList_append, i2osp]; rfl

abbrev kdf (F : Rfc9180.KDF) : KDF where
  id := code F.kdf_id
  Nh := F.Nh
  Extract salt ikm := if h : _ then .ok (F.Extract salt ikm h) else .error .tooLong
  Expand prk info L := if h : _ then .ok (F.Expand prk info L h) else .error .tooLong

abbrev aead : Option AEAD → Rfc9180.AEAD
  | some A => ⟨.ofFin A.id, A.Nk, A.Nn, A.Nt, fun key nonce aad pt => (A.Seal key nonce aad pt).toOption,
      fun key nonce aad ct => (A.Open key nonce aad ct).toOption⟩
  | none => Rfc9180.ExportOnly

theorem aead_surjective : Function.Surjective aead := fun A =>
  ⟨some ⟨code A.aead_id, A.Nk, A.Nn, A.Nt, fun key nonce aad pt => Error.OpenError.unless (A.Seal key nonce aad pt),
    fun key nonce aad ct => Error.OpenError.unless (A.Open key nonce aad ct)⟩, by simp [aead, code]⟩

section
variable (F : Rfc9180.KDF) (s : Scope)

theorem LabeledExtract (salt label ikm) : (kdf F).LabeledExtract s salt label ikm =
    if h : _ then .ok (Rfc9180.LabeledExtract F s.suite_id salt label ikm h) else .error .tooLong :=
  dite_congr (by simp [Scope.header, ← add_assoc]) (fun _ => rfl) fun _ => rfl

theorem LabeledExpand (prk label info L) : (kdf F).LabeledExpand s prk label info L =
    if h : _ then .ok (Rfc9180.LabeledExpand F s.suite_id prk label info L h) else .error .tooLong := by
  have := F.max_L_lt
  simp only [KDF.LabeledExpand, Scope.header, Rfc9180.LabeledExpand, i2osp, ← List.append_assoc]
  split
  · exact dite_congr (by simp [← add_assoc]) (fun _ => rfl) fun _ => rfl
  · rw [dif_no (by omega)]
end

/-! ## 4.1 Groups and KEMs -/

/-- A private key of the library stands for one here or is refused, and each one here has a form there. -/
structure Keys (SK PK SK' PK' : Type) where
  sk : SK' → Result SK
  back : SK → SK'
  pk : PK' ≃ PK
  sk_back : ∀ s, sk (back s) = .ok s

/-- Results as strings. -/
def bytes (x : Option (Vector Byte w)) : Option Bytes := x.map (·.toList)
def pair {v : ℕ} (x : Option (Vector Byte v × Vector Byte w)) : Option (Bytes × Bytes) :=
  x.map fun (a, b) => (a.toList, b.toList)

structure Groups (G : Group) (G' : Rfc9180.Group) (k : Keys G.SK G.PK G'.PrivateKey G'.PublicKey) : Prop where
  lengths : G.Ndh = G'.Ndh ∧ G.Npk = G'.Npk ∧ G.Nsk = G'.Nsk
  pk : ∀ s, (G'.pk s).map k.pk = (G.pk <$> k.sk s).toOption
  DH : ∀ s P, bytes (G'.DH s P) = bytes (k.sk s >>= (G.DH · (k.pk P))).toOption
  SerializePublicKey : ∀ P, (G'.SerializePublicKey P).toList = G.SerializePublicKey (k.pk P)
  DeserializePublicKey : ∀ M,
    (G'.DeserializePublicKey M).map k.pk = (G.DeserializePublicKey (M.cast lengths.2.1.symm)).toOption
  SerializePrivateKey : ∀ s t, k.sk s = .ok t → (G'.SerializePrivateKey s).toList = G.SerializePrivateKey t
  DeserializePrivateKey : ∀ M,
    G'.DeserializePrivateKey M = (k.back <$> G.DeserializePrivateKey (M.cast lengths.2.2.symm)).toOption

/-- `coins` gives the random choices here from what the library draws. -/
structure KEMs (K : KEM) (K' : Rfc9180.KEM) (k : Keys K.SK K.PK K'.PrivateKey K'.PublicKey)
    (coins : K'.EncapRandom → Result K.Coins) : Prop where
  id : K.id = code K'.kem_id
  lengths : K.Nsecret = K'.Nsecret ∧ K.Nenc = K'.Nenc ∧ K.Npk = K'.Npk ∧ K.Nsk = K'.Nsk
  pk : ∀ s, (K'.pk s).map k.pk = (K.pk <$> k.sk s).toOption
  DeriveKeyPair : ∀ ikm, (if h : _ then K'.DeriveKeyPair ikm h else none) =
    (K.DeriveKeyPair ikm).toOption.map fun s => (k.back s, k.pk.symm (K.pk s))
  SerializePublicKey : ∀ P, (K'.SerializePublicKey P).toList = K.SerializePublicKey (k.pk P)
  DeserializePublicKey : ∀ M,
    (K'.DeserializePublicKey M).map k.pk = (K.DeserializePublicKey (M.cast lengths.2.2.1.symm)).toOption
  Encap : ∀ pkR r, pair (K'.Encap pkR r) = pair (coins r >>= K.encap (k.pk pkR) none).toOption
  Decap : ∀ enc skR, bytes (K'.Decap enc skR) =
    bytes (k.sk skR >>= (K.decap (enc.cast lengths.2.1.symm) · none)).toOption

structure AuthKEMs (K : KEM) (K' : Rfc9180.KEM) [K'.Auth] (k) (coins) : Prop extends KEMs K K' k coins where
  auth : K.Auth
  AuthEncap : ∀ pkR skS r, pair (Rfc9180.AuthEncap pkR skS r) =
    pair (do K.encap (k.pk pkR) (some ⟨← k.sk skS, auth⟩) (← coins r)).toOption
  AuthDecap : ∀ enc skR pkS, bytes (Rfc9180.AuthDecap enc skR pkS) =
    bytes (k.sk skR >>= (K.decap (enc.cast lengths.2.1.symm) · (some ⟨k.pk pkS, auth⟩))).toOption

theorem ExtractAndExpand (D : Rfc9180.DHKEM) (N : D.Nsecret = D.KDF.Nh) (dh kem_context h) :
    ExtractAndExpand (kdf D.KDF) (code D.kem_id) dh kem_context =
      .ok ((D.ExtractAndExpand dh kem_context h).cast N) := by
  have := D.sizes
  have len := (length_suite_id (code D.kem_id) 0 0).1
  obtain ⟨G, id, F, _, _, _, _, _⟩ := D
  dsimp only at N; subst N
  simp only [Rfc9180Second.ExtractAndExpand, LabeledExtract, LabeledExpand, Rfc9180.DHKEM.ExtractAndExpand, kem_suite_id]
  rw [dif_yes (by simp [len] at *; omega), ok_eq_pure, pure_bind, dif_yes (by simp [len] at *; omega)]
  rfl

theorem bytes_eq {v : ℕ} (e : v = w) {x : Option (Vector Byte w)} {y : Option (Vector Byte v)} (h : bytes x = bytes y) :
    x = y.map (·.cast e) := by
  subst e; cases x <;> cases y <;> simp_all [bytes, Vector.toList_inj]

abbrev DHKEMs (K : KEM) (D : Rfc9180.DHKEM) (k : Keys K.SK K.PK D.PrivateKey D.PublicKey)
    (coins : D.Random → Result K.Coins) : Prop := AuthKEMs K D.toKEM k coins

/-- The constructions agree if the groups and the two ways to make key pairs do. -/
theorem dhkem {G} (D : Rfc9180.DHKEM) {k} (g : Groups G D.toGroup k) {F} (hF : kdf D.KDF = F) (N : D.Nsecret = D.KDF.Nh)
    {coins : D.Random → Result G.SK}
    (generate : ∀ r, D.GenerateKeyPair r = (coins r).toOption.map fun s => (k.back s, k.pk.symm (G.pk s)))
    (derive : ∀ ikm h, D.DeriveKeyPair ikm h =
      ((DHKEM (code D.kem_id) G F).DeriveKeyPair ikm).toOption.map fun s => (k.back s, k.pk.symm (G.pk s))) :
    DHKEMs (DHKEM (code D.kem_id) G F) D k coins := by
  subst hF
  have dh (s P) := bytes_eq g.lengths.1 (g.DH s P)
  have pk (s) : D.pk s = (k.sk s).toOption.map fun t => k.pk.symm (G.pk t) := by
    have := congrArg (Option.map k.pk.symm) (g.pk s); simpa [Function.comp_def] using this
  have des (M) : D.DeserializePublicKey M =
      (G.DeserializePublicKey (M.cast g.lengths.2.1.symm)).toOption.map k.pk.symm := by
    have := congrArg (Option.map k.pk.symm) (g.DeserializePublicKey M); simpa [Function.comp_def] using this
  have len := g.lengths
  have ee (dh c : Bytes) (h) := ExtractAndExpand D N dh c h
  refine ⟨⟨rfl, ⟨N.symm, len.2.1, len.2.1, len.2.2⟩, g.pk, fun ikm => ?_, g.SerializePublicKey,
    g.DeserializePublicKey, fun pkR r => ?_, fun enc skR => ?_⟩, rfl, fun pkR skS r => ?_, fun enc skR pkS => ?_⟩
  · have := D.sizes
    split
    · exact derive ..
    · simp only [LabeledExtract]
      rw [dif_no (by simp [(length_suite_id _ 0 0).1] at *; omega)]; rfl
  · simp only [Rfc9180.DHKEM.Encap, generate, Group.secret, Vector.toList_append, dh]
    cases coins r <;> simp [pair, k.sk_back]
    cases G.DH _ _ <;> simp [g.SerializePublicKey]
    rw [ee _ _ (by simp; omega)]; simp; rfl
  · simp only [Rfc9180.DHKEM.Decap, des, Group.secret, Vector.toList_append, dh, pk]
    cases k.sk skR <;> cases G.DeserializePublicKey _ <;> simp [bytes]
    cases G.DH _ _ <;> simp [g.SerializePublicKey]
    rw [ee _ _ (by simp; omega)]; simp; rfl
  · simp only [Rfc9180.AuthEncap, Rfc9180.DHKEM.AuthEncap, generate, Group.secret, Vector.toList_append, dh, pk]
    cases coins r <;> cases k.sk skS <;> simp [pair, k.sk_back]
    cases G.DH _ _ <;> cases G.DH _ _ <;> simp [g.SerializePublicKey]
    rw [ee _ _ (by simp; omega)]; simp; rfl
  · simp only [Rfc9180.AuthDecap, Rfc9180.DHKEM.AuthDecap, des, Group.secret, Vector.toList_append, dh, pk]
    cases k.sk skR <;> cases G.DeserializePublicKey _ <;> simp [bytes]
    cases G.DH _ _ <;> cases G.DH _ _ <;> simp [g.SerializePublicKey]
    rw [ee _ _ (by simp; omega)]; simp; rfl

/-! ## 5 and 6 The scheme -/

abbrev role : Role → Rfc9180.Role
  | .S => .S
  | .R => .R

theorem modes : [mode_base, mode_psk, mode_auth, mode_auth_psk].map Mode.value =
    [Rfc9180.mode_base, Rfc9180.mode_psk, Rfc9180.mode_auth, Rfc9180.mode_auth_psk] := rfl

theorem VerifyPSKInputs (mode : Mode) (psk psk_id : Bytes) :
    Rfc9180.VerifyPSKInputs mode.value psk psk_id = (VerifyPSKInputs mode psk psk_id).toOption.map fun _ => () := by
  rcases mode with ⟨_ | _, _ | _⟩ <;> cases psk <;> cases psk_id <;> rfl

theorem serialize {C : Rfc9180.Ciphersuite} (c : KeyScheduleContext C.KDF.Nh) :
    Rfc9180.KeyScheduleContext.serialize ⟨c.mode.value, c.psk_id_hash, c.info_hash⟩ = c.serialize := by
  simp [Rfc9180.KeyScheduleContext.serialize, KeyScheduleContext.toList_serialize]

section
variable {K : KEM} {K' : Rfc9180.KEM} {F : Rfc9180.KDF} {A : Option AEAD} {sizes} {r : Role}

local notation "S₂" => Suite.mk K (kdf F) A
local notation "C₁" => Rfc9180.Ciphersuite.mk K' F (aead A) sizes

/-- In the library a context for export only has an empty key and an empty nonce. -/
def context : {A : Option AEAD} → {sizes : _} →
    Context ⟨K, kdf F, A⟩ r → Rfc9180.Context ⟨K', F, aead A, sizes⟩ (role r)
  | some _, _, c => ⟨c.channel.key, c.channel.base_nonce, c.channel.seq, c.exporter_secret⟩
  | none, _, c => ⟨#v[], #v[], 0, c.exporter_secret⟩

theorem context_bijective : Function.Bijective (context : Context S₂ r → Rfc9180.Context C₁ (role r)) := by
  cases A
  · refine ⟨fun ⟨_, _⟩ ⟨_, _⟩ e => by cases e; rfl, fun ⟨a, b, s, x⟩ => ⟨⟨(), x⟩, ?_⟩⟩
    rw [Vector.eq_empty (xs := a), Vector.eq_empty (xs := b), Subsingleton.elim (α := Fin 1) s 0]; rfl
  · exact ⟨fun ⟨⟨_, _, _⟩, _⟩ ⟨⟨_, _, _⟩, _⟩ e => by cases e; rfl, fun ⟨a, b, s, x⟩ => ⟨⟨⟨a, b, s⟩, x⟩, rfl⟩⟩

theorem suite_id (id : K.id = code K'.kem_id) : (Rfc9180.Ciphersuite.suite_id C₁).toList = (Suite.scope S₂).suite_id := by
  cases A <;> simp only [Rfc9180.Ciphersuite.suite_id, Vector.toList_append, i2osp, Suite.scope, suite_id_eq, id] <;> rfl

theorem KeySchedule (id : K.id = code K'.kem_id) (N : K.Nsecret = K'.Nsecret) (mode : Mode) (secret info psk psk_id) :
    (if h : _ then Rfc9180.KeySchedule C₁ (role r) mode.value (secret.cast N) info psk psk_id h else none) =
      (KeySchedule S₂ r mode secret info psk psk_id).toOption.map context := by
  have len : (Suite.scope S₂).suite_id.length = 10 := (length_suite_id ..).2
  have := sizes
  simp only [Rfc9180.KeySchedule, VerifyPSKInputs, Rfc9180Second.KeySchedule, suite_id (K := K) id,
    Rfc9180Second.VerifyPSKInputs, Vector.toList_append]
  by_cases valid : (psk ≠ [] ↔ mode.psk) ∧ (psk_id ≠ [] ↔ mode.psk) 
  swap; · simp [dif_no valid]
  rw [dif_yes valid]
  have extract (salt label ikm h) := (LabeledExtract F (Suite.scope S₂) salt label ikm).trans (dif_yes h ..)
  have expand (σ : Schedule S₂) (label L h) : σ.expand label L = _ := (LabeledExpand ..).trans (dif_yes h ..)
  simp only [ok_eq_pure, pure_bind, Suite.schedule, Rfc9180.Lengths]
  split
  · rw [extract _ _ psk_id (by simp [len]; omega), extract _ _ info (by simp [len]; omega),
      extract _ _ psk (by simp [len]; omega)]
    simp only [ok_eq_pure, map_pure, seq_pure, pure_bind]
    rw [expand _ _ _ (by simp [len]; omega)]
    cases A
    · simp only [Schedule.channel, KeyScheduleContext.toList_serialize]
      exact congrArg some (by congr 1 <;> exact Vector.eq_empty)
    · rw [Schedule.channel, expand _ _ _ (by simp [len] at *; omega), expand _ _ _ (by simp [len] at *; omega)]
      simp only [KeyScheduleContext.toList_serialize]; rfl
  · have : [ascii "psk_id_hash", ascii "info_hash", ascii "secret"].map List.length = [11, 9, 6] := rfl
    simp only [LabeledExtract, List.map, List.cons.injEq] at this ⊢
    split_ifs <;> first | rfl | omega

theorem ComputeNonce {C' : Rfc9180.Ciphersuite} {r} (c : Rfc9180.Context C' r) (seq) :
    c.ComputeNonce seq = ComputeNonce c.base_nonce seq := by
  rw [ComputeNonce_eq, Rfc9180.Context.ComputeNonce, i2osp]

theorem IncrementSeq {C' : Rfc9180.Ciphersuite} {r} (c : Rfc9180.Context C' r) :
    c.IncrementSeq = (IncrementSeq c.seq).toOption.map fun seq => {c with seq} := by
  have := pow_eq C'.AEAD.Nn
  have := Nat.one_shiftLeft (8 * C'.AEAD.Nn)
  unfold Rfc9180.Context.IncrementSeq Rfc9180Second.IncrementSeq
  split <;> split <;> first | rfl | omega

theorem Export (id : K.id = code K'.kem_id) (c : Context S₂ r) (exporter_context L) :
    c.Export exporter_context L =
      if h : _ then .ok ((context c : Rfc9180.Context C₁ _).Export exporter_context L h) else .error .tooLong := by
  have len : (Suite.scope S₂).suite_id.length = 10 := (length_suite_id ..).2
  simp only [Context.Export, LabeledExpand, Rfc9180.Context.Export, suite_id (K := K) id]
  exact dite_congr (by simp [len]) (fun _ => by cases A <;> rfl) fun _ => rfl

/-- The results of the setup procedures. -/
def SendersAgree (x : Rfc9180.SetupS C₁) (y : Result (Vector Byte K.Nenc × Context S₂ .S)) : Prop :=
  x.map (fun (enc, c) => (enc.toList, c)) = y.toOption.map fun (enc, c) => (enc.toList, context c)
def RecipientsAgree (x : Rfc9180.SetupR C₁) (y : Result (Context S₂ .R)) : Prop := x = y.toOption.map context

variable {k : Keys K.SK K.PK K'.PrivateKey K'.PublicKey} {coins : K'.EncapRandom → Result K.Coins}

theorem setupS (a : KEMs K K' k coins) {x y} (e : pair x = pair y.toOption) (mode : Mode) (info psk psk_id) :
    SendersAgree
      (if h : _ then x >>= fun (secret, enc) => do
        return (enc, ← Rfc9180.KeySchedule C₁ .S mode.value secret info psk psk_id h) else none)
      (y >>= fun (secret, enc) => (enc, ·) <$> Rfc9180Second.KeySchedule S₂ .S mode secret info psk psk_id) := by
  have key := KeySchedule (sizes := sizes) (r := .S) a.id a.lengths.1 mode
  rcases y with _ | ⟨secret, enc⟩ <;> rcases x with _ | ⟨secret', enc'⟩ <;> simp [pair, SendersAgree] at e ⊢
  obtain rfl : secret' = secret.cast a.lengths.1 := Vector.toList_inj.1 e.1
  refine .trans ?_ ((congrArg (Option.map (enc.toList, ·)) (key secret info psk psk_id)).trans (Option.map_map ..))
  split
  · simp only [role]; cases Rfc9180.KeySchedule .. <;> simp [e.2]
  · rfl

theorem setupR (a : KEMs K K' k coins) {x y} (e : bytes x = bytes y.toOption) (mode : Mode) (info psk psk_id) :
    RecipientsAgree (if h : _ then x >>= (Rfc9180.KeySchedule C₁ .R mode.value · info psk psk_id h) else none)
      (y >>= (Rfc9180Second.KeySchedule S₂ .R mode · info psk psk_id)) := by
  cases bytes_eq a.lengths.1 e
  rcases y with _ | secret
  · exact (dite_eq_ite ..).trans (ite_self _)
  · exact KeySchedule (r := .R) a.id a.lengths.1 ..

theorem SetupBase (a : KEMs K K' k coins) (info) :
    (∀ pkR r, SendersAgree (if h : _ then Rfc9180.SetupBaseS C₁ pkR info r h else none)
      (coins r >>= SetupS S₂ (k.pk pkR) info {})) ∧
    ∀ enc skR, RecipientsAgree (if h : _ then Rfc9180.SetupBaseR C₁ enc skR info h else none)
      (k.sk skR >>= (SetupR S₂ (enc.cast a.lengths.2.1.symm) · info {})) :=
  ⟨fun _ _ => by simpa only [bind_assoc] using! setupS a (a.Encap ..) mode_base info [] [],
   fun _ _ => by simpa only [bind_assoc] using! setupR a (a.Decap ..) mode_base info [] []⟩

theorem SetupPSK (a : KEMs K K' k coins) (info psk psk_id) :
    (∀ pkR r, SendersAgree (if h : _ then Rfc9180.SetupPSKS C₁ pkR info psk psk_id r h else none)
      (coins r >>= SetupS S₂ (k.pk pkR) info {psk := (psk, psk_id)})) ∧
    ∀ enc skR, RecipientsAgree (if h : _ then Rfc9180.SetupPSKR C₁ enc skR info psk psk_id h else none)
      (k.sk skR >>= (SetupR S₂ (enc.cast a.lengths.2.1.symm) · info {psk := (psk, psk_id)})) :=
  ⟨fun _ _ => by simpa only [bind_assoc] using! setupS a (a.Encap ..) mode_psk info psk psk_id,
   fun _ _ => by simpa only [bind_assoc] using! setupR a (a.Decap ..) mode_psk info psk psk_id⟩

variable [K'.Auth]

theorem SetupAuth (a : AuthKEMs K K' k coins) (info) :
    (∀ pkR skS r, SendersAgree (if h : _ then Rfc9180.SetupAuthS C₁ pkR info skS r h else none)
      (do SetupS S₂ (k.pk pkR) info {sender := some ⟨← k.sk skS, a.auth⟩} (← coins r))) ∧
    ∀ enc skR pkS, RecipientsAgree (if h : _ then Rfc9180.SetupAuthR C₁ enc skR info pkS h else none)
      (k.sk skR >>= (SetupR S₂ (enc.cast a.lengths.2.1.symm) · info {sender := some ⟨k.pk pkS, a.auth⟩})) :=
  ⟨fun _ _ _ => by simpa only [bind_assoc] using! setupS a.toKEMs (a.AuthEncap ..) mode_auth info [] [],
   fun _ _ _ => by simpa only [bind_assoc] using! setupR a.toKEMs (a.AuthDecap ..) mode_auth info [] []⟩

theorem SetupAuthPSK (a : AuthKEMs K K' k coins) (info psk psk_id) :
    (∀ pkR skS r, SendersAgree (if h : _ then Rfc9180.SetupAuthPSKS C₁ pkR info psk psk_id skS r h else none)
      (do SetupS S₂ (k.pk pkR) info ⟨(psk, psk_id), some ⟨← k.sk skS, a.auth⟩⟩ (← coins r))) ∧
    ∀ enc skR pkS, RecipientsAgree (if h : _ then Rfc9180.SetupAuthPSKR C₁ enc skR info psk psk_id pkS h else none)
      (k.sk skR >>= (SetupR S₂ (enc.cast a.lengths.2.1.symm) · info ⟨(psk, psk_id), some ⟨k.pk pkS, a.auth⟩⟩)) :=
  ⟨fun _ _ _ => by simpa only [bind_assoc] using! setupS a.toKEMs (a.AuthEncap ..) mode_auth_psk info psk psk_id,
   fun _ _ _ => by simpa only [bind_assoc] using! setupR a.toKEMs (a.AuthDecap ..) mode_auth_psk info psk psk_id⟩

end

section
variable {K : KEM} {K' : Rfc9180.KEM} {F : Rfc9180.KDF} {A : AEAD} {sizes} {r : Role}

local notation "S₂" => Suite.mk K (kdf F) (some A)
local notation "C₁" => Rfc9180.Ciphersuite.mk K' F (aead (some A)) sizes

theorem Context.Seal (c : Context S₂ .S) (aad pt) : Rfc9180.ContextS.Seal (C := C₁) (context c) aad pt =
    ((Context.Seal aad pt).run c).toOption.map fun (ct, c) => (ct, context c) := by
  unfold Rfc9180.ContextS.Seal
  rw [ComputeNonce, IncrementSeq, Rfc9180Second.Context.Seal, step_eq]
  simp only [context]
  cases A.Seal .. <;> cases Rfc9180Second.IncrementSeq _ <;> rfl

theorem Context.Open (c : Context S₂ .R) (aad ct) : Rfc9180.ContextR.Open (C := C₁) (context c) aad ct =
    ((Context.Open aad ct).run c).toOption.map fun (pt, c) => (pt, context c) := by
  unfold Rfc9180.ContextR.Open
  rw [ComputeNonce, IncrementSeq, Rfc9180Second.Context.Open, step_eq]
  simp only [context]
  cases A.Open .. <;> cases Rfc9180Second.IncrementSeq _ <;> rfl

/-- The templates of the library take the result `x` of a setup. `m` gives the translated arguments. -/
theorem Seal {x pkR info} {m : Result (Extras K K.SK × K.Coins)}
    (h : SendersAgree (sizes := sizes) x (m >>= fun a => SetupS S₂ pkR info a.1 a.2)) (aad pt) :
    pair (Rfc9180.Seal (C := C₁) x aad pt) =
      pair (m >>= fun a => Seal (F := kdf F) (A := A) pkR info aad pt a.1 a.2).toOption := by
  simp only [Rfc9180Second.Seal, ← bind_assoc]
  generalize m >>= _ = y at *
  rcases y with _ | ⟨enc, c⟩ <;> rcases x with _ | ⟨enc', c'⟩ <;> try (cases h; done)
  · rfl
  obtain ⟨e, rfl⟩ := Prod.mk.inj (Option.some.inj h)
  simp only [Rfc9180.Seal, Option.bind_eq_bind, Option.bind_some, Context.Seal, ok_eq_pure, pure_bind, StateT.run'_eq]
  cases (Rfc9180Second.Context.Seal aad pt).run c <;> simp [pair, e]

theorem Open {x enc info extras} {skR : Result K.SK}
    (h : RecipientsAgree (sizes := sizes) x (skR >>= (SetupR S₂ enc · info extras))) (aad ct) :
    Rfc9180.Open (C := C₁) x aad ct = (skR >>= (Open (F := kdf F) (A := A) enc · info aad ct extras)).toOption := by
  cases h
  simp only [Rfc9180Second.Open, ← bind_assoc]
  rcases skR >>= _ with _ | c
  · rfl
  simp only [Rfc9180.Open, toOption_ok, Option.map_some, Option.bind_eq_bind, Option.bind_some, Context.Open,
    toOption_bind, StateT.run'_eq]
  cases (Rfc9180Second.Context.Open aad ct).run c <;> rfl

theorem SealAuthPSK [K'.Auth] {k coins} (a : AuthKEMs K K' k coins) (pkR info aad pt psk psk_id skS r) :
    pair (if h : _ then Rfc9180.SealAuthPSK C₁ pkR info aad pt psk psk_id skS r h else none) =
      pair (do
        Rfc9180Second.Seal (F := kdf F) (A := A) (k.pk pkR) info aad pt
          ⟨(psk, psk_id), some ⟨← k.sk skS, a.auth⟩⟩ (← coins r)).toOption := by
  have := Seal (sizes := sizes) (m := do return (⟨(psk, psk_id), some ⟨← k.sk skS, a.auth⟩⟩, ← coins r))
    (by simpa only [bind_assoc, pure_bind] using (SetupAuthPSK a info psk psk_id).1 pkR skS r) aad pt
  simp only [bind_assoc, pure_bind] at this
  rw [← this]; split <;> rfl

theorem OpenAuthPSK [K'.Auth] {k coins} (a : AuthKEMs K K' k coins) (enc skR info aad ct psk psk_id pkS) :
    (if h : _ then Rfc9180.OpenAuthPSK C₁ enc skR info aad ct psk psk_id pkS h else none) =
      (k.sk skR >>= (Rfc9180Second.Open (F := kdf F) (A := A) (enc.cast a.lengths.2.1.symm) · info aad ct
        ⟨(psk, psk_id), some ⟨k.pk pkS, a.auth⟩⟩)).toOption := by
  rw [← Open ((SetupAuthPSK (sizes := sizes) a info psk psk_id).2 enc skR pkS)]; split <;> rfl

theorem response (id : K.id = code K'.kem_id) (c : Context S₂ r) (h) :
    response c = .ok (Rfc9180.response (C := C₁) (context c) h) := by
  have := sizes
  rw [Rfc9180Second.response, Export (sizes := sizes) id, Export (sizes := sizes) id,
    dif_yes (by simp [Rfc9180.ExportLengths] at *; omega), dif_yes (by simp [Rfc9180.ExportLengths] at *; omega)]
  rfl
end

/-- What has no type here fails in the library. -/
theorem exportOnly {K' F sizes} (c : Rfc9180.ContextS ⟨K', F, aead none, sizes⟩)
    (c' : Rfc9180.ContextR ⟨K', F, aead none, sizes⟩) (aad x) : c.Seal aad x = none ∧ c'.Open aad x = none := ⟨rfl, rfl⟩

section
variable {K : KEM} {K' : Rfc9180.KEM} {F : Rfc9180.KDF} {A : Option AEAD} {sizes} (id : K.id = code K'.kem_id)
include id

theorem SendExport {x pkR info} {m : Result (Extras K K.SK × K.Coins)}
    (h : SendersAgree (K' := K') (sizes := sizes) x (m >>= fun a => SetupS ⟨K, kdf F, A⟩ pkR info a.1 a.2))
    (exporter_context L) :
    pair (if h : _ then Rfc9180.SendExport x exporter_context L h else none) =
      pair (m >>= fun a => SendExport (S := ⟨K, kdf F, A⟩) pkR info exporter_context L a.1 a.2).toOption := by
  simp only [Rfc9180Second.SendExport, ← bind_assoc]
  generalize m >>= _ = y at *
  rcases y with _ | ⟨enc, c⟩ <;> rcases x with _ | ⟨enc', c'⟩ <;> try (cases h; done)
  · split <;> rfl
  obtain ⟨e, rfl⟩ := Prod.mk.inj (Option.some.inj h)
  simp only [ok_eq_pure, pure_bind, Export (sizes := sizes) id]
  split <;> simp [Rfc9180.SendExport, pair, e]

theorem ReceiveExport {x enc info extras} {skR : Result K.SK}
    (h : RecipientsAgree (K' := K') (sizes := sizes) x (skR >>= (SetupR ⟨K, kdf F, A⟩ enc · info extras)))
    (exporter_context L) :
    (if h : _ then Rfc9180.ReceiveExport x exporter_context L h else none) =
      (skR >>= (ReceiveExport (S := ⟨K, kdf F, A⟩) enc · info exporter_context L extras)).toOption := by
  cases h
  simp only [Rfc9180Second.ReceiveExport, ← bind_assoc]
  cases skR >>= _
  · split <;> rfl
  · exact (congrArg Except.toOption (Export id ..)).trans (by split <;> rfl) |>.symm
end

/-! ## 7 The algorithms -/

theorem hkdf (id H h) : kdf (Rfc9180.HKDF id H h) = HKDF (code id) H := by
  have := H.sizes
  simp only [kdf, HKDF, KDF.mk.injEq, heq_eq_eq, true_and]
  constructor <;> funext _ _ <;> [skip; funext _] <;> exact dite_congr (by simp; omega) (fun _ => rfl) fun _ => rfl

theorem kdfs : [Rfc9180.HKDF_SHA256, Rfc9180.HKDF_SHA384, Rfc9180.HKDF_SHA512].map kdf = kdfs := by
  simp only [List.map, hkdf]; rfl

theorem ofRfc5116 (id X Nt h) : aead (AEAD.of (code id) X Nt h) = .ofRfc5116 id X X.N_MIN Nt h := by
  simp only [aead, Rfc9180.AEAD.ofRfc5116, Rfc9180.AEAD.mk.injEq, heq_eq_eq, true_and, toOption_map, toOption_unless]
  refine ⟨rfl, funext₂ fun _ _ => funext₂ fun _ _ => ?_⟩
  split
  · simp
  · rw [Rfc5116.AEAD.tryDecrypt, dif_no (by omega)]; rfl

theorem aeads : aeads.map aead =
    [Rfc9180.AES_128_GCM, Rfc9180.AES_256_GCM, Rfc9180.ChaCha20Poly1305, Rfc9180.ExportOnly] :=
  congrArg₂ _ (ofRfc5116 1 ..) (congrArg₂ _ (ofRfc5116 2 ..) (congrArg₂ _ (ofRfc5116 3 ..) rfl))

/-- The preconditions of the library are the limits of 7.2.1. -/
theorem lengths {K A id H h sizes} (s : Scope) (hs : s.suite_id.length = 10) (info psk psk_id exporter_context L) :
    let C : Rfc9180.Ciphersuite := ⟨K, Rfc9180.HKDF id H h, A, sizes⟩
    (Rfc9180.Lengths C info psk psk_id ↔ info.length ≤ maxIkm H s "info_hash" ∧ psk.length ≤ maxIkm H s "secret" ∧
      psk_id.length ≤ maxIkm H s "psk_id_hash") ∧
    (Rfc9180.ExportLengths C exporter_context L ↔ exporter_context.length ≤ maxInfo H s "sec" ∧ L ≤ 255 * H.L) := by
  simp [Rfc9180.Lengths, Rfc9180.ExportLengths, maxInfo, maxIkm, hs]; omega

/-- A row of Table 2, whose ephemeral keys come from `GenerateKeyPair`. -/
def Row (id : Code) (G : Group) (F : KDF) (D : Rfc9180.DHKEM) (k : Keys G.SK G.PK D.PrivateKey D.PublicKey)
    (random : D.Random → RBG G.Nsk) : Prop :=
  Groups G D.toGroup k ∧ DHKEMs (DHKEM id G F) D k (fun r => (DHKEM id G F).GenerateKeyPair (random r)) ∧
    ∀ r, D.GenerateKeyPair r =
      ((DHKEM id G F).GenerateKeyPair (random r)).toOption.map fun s => (k.back s, k.pk.symm (G.pk s))

theorem variant {id G G' k} (g : Groups G G' k) {F' F} (hF : kdf F' = F) {derive sizes}
    (h : ∀ ikm h, @derive (Rfc9180.KEM.suite_id id) ikm h =
      ((DHKEM (code id) G F).DeriveKeyPair ikm).toOption.map fun s => (k.back s, k.pk.symm (G.pk s))) :
    Row (code id) G F (@Rfc9180.variant id G' F' (@derive) sizes) k (Option.map (·.cast g.lengths.2.2.symm)) :=
  (fun generate => ⟨g, dhkem (@Rfc9180.variant id G' F' (@derive) sizes) g hF rfl generate h, generate⟩)
    (by rintro (_ | r); exacts [rfl, h ..])

section
open Nist
variable {p : ℕ} [NeZero p] (D : Domain (.prime p))

/-- An integer stands for its class modulo the order. -/
def nistKeys : Keys (PrivateKey D) (GF p × GF p) ℕ (GF p × GF p) where
  sk k := Error.ValidationError.unless (PrivateKey.ofScalar D (.ofNat _ k))
  back s := s.d.val
  pk := .refl _
  sk_back _ := unless_eq_ok.2 (ofScalar_eq_some.2 (GF.ofNat_val _))

theorem serializeInteger (hn : width D.n = Sec1.mlen (.prime D.n)) (k : ℕ) :
    (Rfc9180.NIST.SerializePrivateKey D k).toList = serializeInteger D k := (encode_eq hn _).symm

variable [GF.OddPrime p] [D.Valid] (hp : width p = Sec1.mlen (.prime p)) (hn : width D.n = Sec1.mlen (.prime D.n))

theorem mul_mod (one : D.h = 1) (k : ℕ) {P} (h : D.OnCurve P) : D.mul (k % D.n) P = D.mul k P := by
  have : D.n • (⟨P, h⟩ : D.Point) = 0 := by rw [← one_mul D.n, ← one, ← Domain.Valid.card, card_nsmul_eq_zero']
  rw [← Curve.Point.val_nsmul _ ⟨P, h⟩, ← Curve.Point.val_nsmul _ ⟨P, h⟩, ← nsmul_eq_mod_nsmul k this]

include hp hn in
theorem nist (one : D.h = 1) : Groups (group D) (Rfc9180.NIST.group D) (nistKeys D) := by
  have zero {k} (h : PrivateKey.ofScalar D (.ofNat _ k) = none) : D.n ∣ k :=
    Nat.dvd_of_mod_eq_zero (congrArg GF.val (ofScalar_eq_none.1 h))
  have scalar {k s} (h : PrivateKey.ofScalar D (.ofNat _ k) = some s) : s.d.val = k % D.n :=
    (congrArg GF.val (ofScalar_eq_some.1 h)).symm
  have ser (P) : (Rfc9180.NIST.SerializePublicKey P).toList = (group D).SerializePublicKey P :=
    (List.take_of_length_le (by simp [Sec1.length_pointToOctets])).trans (SerializePublicKey_eq hp P).symm
  refine ⟨⟨hp, by simp only; omega, hn⟩, fun k => ?_, fun k P => ?_, ser, fun M => ?_, fun k s h => ?_, fun M => ?_⟩
  · simp only [nistKeys]
    rcases h : PrivateKey.ofScalar D _ with _ | s
    · simp [(Rfc9180.NIST.pk_eq_none_iff D k).2 (zero h)]
    · simp [Rfc9180.NIST.pk, ← mul_mod D one k Domain.Valid.onCurve, ← scalar h, s.eq]
  · simp only [nistKeys, Equiv.refl_apply]
    by_cases on : D.OnCurve (some P)
    · rcases h : PrivateKey.ofScalar D _ with _ | s
      · simp [(Rfc9180.NIST.DH_eq_none_iff D one k on).2 (zero h), bytes]
      · simp [Rfc9180.NIST.DH_of_onCurve D k on, validate, on, scalar h, mul_mod D one k on, bytes, Function.comp_def,
          encode_eq hp]
    · rw [Option.eq_none_iff_forall_ne_some.2 fun _ e => on (Rfc9180.NIST.DH_validates D e)]
      cases PrivateKey.ofScalar D _ <;> simp [validate, on, bytes]
  · ext P
    rw [toOption_eq_some, ← octetsToPoint_eq hp]
    simp [nistKeys, Rfc9180.NIST.DeserializePublicKey, Option.join_eq_some_iff]; rfl
  · rw [encode_eq hn, ← ofScalar_eq_some.1 (unless_eq_ok.1 h)]
    exact congrArg (fun a => (Sec1.elementToOctets (K := .prime D.n) a).toList)
      (GF.ext ((val_mod ..).trans (by rw [GF.val_ofNat]; omega)))
  · simp only [Rfc9180.NIST.DeserializePrivateKey, Sec1.octetsToElement_eq, decode, toOption_map, toOption_bind,
      toOption_unless]
    rw [show Fq.ofNat? _ _ = GF.ofNat? D.n (OS2IP (M.cast hn.symm)) from rfl]
    rcases GF.ofNat? .. with _ | d
    · rfl
    rcases h : PrivateKey.ofScalar D d with _ | s
    · simp [ofScalar_eq_none.1 h, ofScalar_eq_none.2]
    · have : d ≠ 0 := fun e => by simp [ofScalar_eq_none.2 e] at h
      simp [this, h, nistKeys, ← ofScalar_eq_some.1 h]

theorem nistCandidate {n N : ℕ} (e : width n = N) (F : Rfc9180.KDF) (suite_id prk) (c : Fin 256) (h sizes) :
    Rfc9180.NIST.candidate F suite_id N (bitmask n) prk sizes c =
      (OS2IP (Rfc9180.LabeledExpand F suite_id prk "candidate" (I2OSP 1 c) (width n) h)).val % 2 ^ (n.log2 + 1) := by
  subst e; simp only [← OS2IP_mask, Rfc9180.NIST.candidate, i2osp]; rfl

theorem search {ι} (l : List ι) (bytes : ι → Vector Byte (width D.n)) (v : ι → ℕ)
    (hv : ∀ c, v c = (OS2IP (bytes c)).val % 2 ^ (D.n.log2 + 1)) :
    ((l.map v).find? (fun sk => 0 < sk ∧ sk < D.n) >>= fun sk => do return (sk, ← Rfc9180.NIST.pk D sk)) =
      (l.findSome? fun c => candidate D (bytes c)).map fun s => (s.d.val, s.Q) := by
  induction l with
  | nil => rfl
  | cons c l ih =>
    have none := hv c ▸ candidate_eq_none (bytes := bytes c)
    rw [List.map_cons, List.find?_cons, List.findSome?_cons]
    rcases h : candidate D (bytes c) with _ | s
    · rw [decide_eq_false (by have := none.1 h; omega)]; exact ih
    · rw [decide_eq_true (by have := mt none.2 (by simp [h]); omega), hv, candidate_eq_some.1 h]
      simp [Rfc9180.NIST.pk, s.eq]

include hn in
theorem nistDerive (id) (F : Rfc9180.KDF) (ikm h sizes) :
    Rfc9180.NIST.DeriveKeyPair D F (Rfc9180.KEM.suite_id id) (bitmask D.n) ikm h sizes =
      ((DHKEM (code id) (group D) (kdf F)).DeriveKeyPair ikm).toOption.map fun s => (s.d.val, s.Q) := by
  have len := (length_suite_id (code id) 0 0).1
  simp only [LabeledExtract, LabeledExpand, Rfc9180.NIST.DeriveKeyPair, Rfc9180.NIST.rejectionSampling_eq,
    kem_suite_id]
  rw [dif_yes (by simp [len]; omega), ok_eq_pure, pure_bind]
  simp (disch := simp [len]; omega) only [dif_yes, ok_eq_pure, map_pure, List.findSomeM?_pure, pure_bind,
    toOption_unless]
  exact search D _ _ _ fun c => (nistCandidate hn _ _ _ _ (by simp; omega) _).trans (by simp only [kem_suite_id]; rfl)

end

def xdhKeys (w : ℕ) : Keys (Vector Byte w) (Vector Byte w) (Vector Byte w) (Vector Byte w) :=
  ⟨.ok, id, .refl _, fun _ => rfl⟩

theorem clamps :
    Rfc9180.XDH.clamp25519 = X25519.SerializePrivateKey ∧ Rfc9180.XDH.clamp448 = X448.SerializePrivateKey := by
  constructor <;> funext k <;> refine Vector.toList_inj.1 (natOfBytesLE_injective (by simp) ?_)
  exacts [(clamp_eq.1 k).symm, (clamp_eq.2 k).symm]

open Rfc7748 in
theorem xdh :
    Groups Rfc9180Second.X25519
      (Rfc9180.XDH.group publicKey25519 sharedSecret25519 Rfc9180.XDH.clamp25519 curve25519.order) (xdhKeys _) ∧
    Groups Rfc9180Second.X448
      (Rfc9180.XDH.group publicKey448 sharedSecret448 Rfc9180.XDH.clamp448 curve448.order) (xdhKeys _) := by
  have key {w X base clamp DH order}
      (h : ∀ k u, (montgomery w X base clamp order).DH k u = Error.ValidationError.unless (DH k u)) :
      Groups (montgomery w X base clamp order) (Rfc9180.XDH.group (X · base) DH clamp order) (xdhKeys w) :=
    ⟨⟨rfl, rfl, rfl⟩, fun _ => rfl,
      fun s P => congrArg bytes ((toOption_unless ..).symm.trans (congrArg _ (h s P).symm)),
      fun _ => rfl, fun _ => rfl, by rintro _ _ ⟨⟩; rfl, fun M => by
        simp [Rfc9180.XDH.DeserializePrivateKey, OS2IP, natOfBytesBE, Nat.dvd_iff_mod_eq_zero, guard, xdhKeys]
        split <;> simp [*]⟩
  rw [clamps.1, clamps.2]
  exact ⟨key DH_eq.1, key DH_eq.2⟩

theorem xdhDerive (id X base clamp order) (F : Rfc9180.KDF) (ikm h sizes) :
    some (Rfc9180.XDH.DeriveKeyPair (X · base) F (Rfc9180.KEM.suite_id id) ikm h sizes) =
      ((DHKEM (code id) (montgomery w X base clamp order) (kdf F)).DeriveKeyPair ikm).toOption.map
        fun s => (s, X s base) := by
  have len := (length_suite_id (code id) 0 0).1
  simp only [LabeledExtract, LabeledExpand, Rfc9180.XDH.DeriveKeyPair, kem_suite_id]
  rw [dif_yes (by simp [len]; omega), ok_eq_pure, pure_bind, dif_yes (by simp [len]; omega)]
  rfl

theorem table2 :
    Row 0x0010 P256 HKDF_SHA256 Rfc9180.DHKEM_P256 (nistKeys _) (Option.map (·.cast (by decide +kernel))) ∧
    Row 0x0011 P384 HKDF_SHA384 Rfc9180.DHKEM_P384 (nistKeys _) (Option.map (·.cast (by decide +kernel))) ∧
    Row 0x0012 P521 HKDF_SHA512 Rfc9180.DHKEM_P521 (nistKeys _) (Option.map (·.cast (by decide +kernel))) ∧
    Row 0x0020 X25519 HKDF_SHA256 Rfc9180.DHKEM_X25519 (xdhKeys _) (Option.map (·.cast rfl)) ∧
    Row 0x0021 X448 HKDF_SHA512 Rfc9180.DHKEM_X448 (xdhKeys _) (Option.map (·.cast rfl)) := by
  have masks := orders_eq.2
  simp only [List.map, List.cons.injEq] at masks
  have g {p} [NeZero p] [GF.OddPrime p] (D : Domain (.prime p)) [D.Valid] (hp hn) :=
    nist D (widths p hp _) (widths _ hn _)
  refine ⟨variant (g _ (by simp) (by simp) rfl) (hkdf ..) fun ikm h => ?_,
    variant (g _ (by simp) (by simp) rfl) (hkdf ..) fun ikm h => ?_,
    variant (g _ (by simp) (by simp) rfl) (hkdf ..) fun ikm h => ?_,
    variant xdh.1 (hkdf ..) fun ikm h => ?_, variant xdh.2 (hkdf ..) fun ikm h => ?_⟩
  · rw [← masks.1, nistDerive _ (widths _ (by simp) _), hkdf]; rfl
  · rw [← masks.2.1, nistDerive _ (widths _ (by simp) _), hkdf]; rfl
  · rw [← masks.2.2.1, nistDerive _ (widths _ (by simp) _), hkdf]; rfl
  · exact (xdhDerive ..).trans (by rw [hkdf]; rfl)
  · exact (xdhDerive ..).trans (by rw [hkdf]; rfl)

end Standards.Rfc9180Second.Agree
