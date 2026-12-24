import Standards.Rfc9001.Lemmas
import Theorems.Rfc8439
import Theorems.Rfc9001Second
import Theorems.Rfc9846Second.Agree

/-! The two texts of RFC 9001 agree. -/
namespace Standards.Rfc9001Second.Agree
open Rfc9846Second Rfc9846Second.Agree
open Rfc9846 (label empty iv_length iv_length_admissible SuiteHash Secret)
open Rfc9001 hiding sample protect unprotect keyPhase retrySecret ConnectionID nonce Suite

/-! ## 5.4.3, 5.4.4 Header protection algorithms -/

abbrev masking (HP : HeaderProtection) (h : 16 = HP.sample_length) : Masking :=
  ⟨HP.key_length, fun key sample => HP.header_protection key (sample.cast h)⟩

theorem aes : aes Fips197.AES_128 = masking AES_128_ECB rfl ∧ aes Fips197.AES_256 = masking AES_256_ECB rfl := by
  constructor <;> refine congrArg (Masking.mk _) (funext₂ fun key sample => ?_) <;> ext1 <;> simp

theorem chacha : chacha = masking ChaCha20 rfl := by
  refine congrArg (Masking.mk _) (funext₂ fun key sample => ?_)
  have e := value_append (sample.toList.drop 4).reverse (sample.toList.take 4).reverse
  have := value_lt (sample.toList.take 4).reverse
  rw [← List.reverse_append, List.take_append_drop, ← Vector.toList_reverse] at e
  simp only [List.length_reverse, List.length_take, Vector.length_toList] at e this
  simp only [Vector.cast_rfl]
  congr 1
  · refine BitVec.eq_of_toNat_eq ((Rfc8439.val_words ..).trans ?_).symm
    rw [← List.reverse_reverse (List.take ..), ← natOfBytesBE, ← value_eq]
    simp [List.take_take] at *; omega
  · rw [Vector.reverse_eq_iff, ← digits_value (Vector.reverse (first 12 _ _)), Vector.toList_reverse (xs := first ..),
      toList_first, List.take_of_length_le (by simp)]
    congr 1; simp at *; omega

abbrev protectionOf (S : Rfc9001.Suite) (h : 16 = S.HP.sample_length) (c : Option ℕ) (i : ℕ) : Protection :=
  ⟨suiteOf S.toCipherSuite, masking S.HP h, c, i⟩

theorem protection : protection (code AES_128_GCM.VALUE) = protectionOf AES_128_GCM rfl (some 46) 104 ∧
    protection (code AES_256_GCM.VALUE) = protectionOf AES_256_GCM rfl (some 46) 104 ∧
    protection (code CHACHA20_POLY1305.VALUE) = protectionOf CHACHA20_POLY1305 rfl none 72 ∧
    protection (code AES_128_CCM.VALUE) = protectionOf AES_128_CCM rfl (some 43) 43 ∧
    initialProtection = protectionOf initialSuite rfl (some 46) 104 ∧
    ∀ c, (protection c).isSome ↔ c ∈ suites.map (code ·.VALUE) := by
  simp only [protectionOf, ← aes.1, ← aes.2, ← chacha, true_and]
  refine ⟨rfl, rfl, rfl, rfl, fun c => ?_⟩
  change _ ↔ c ∈ [[0x13, 1], [0x13, 2], [0x13, 3], [0x13, 4]]
  unfold Rfc9001Second.protection
  split
  iterate 4 exact iff_of_true rfl (by decide)
  cases Rfc9846Second.suite c <;> simp_all

theorem limits (S h n) : ∀ c, (protectionOf S h (some 46) 104).mayEncrypt n = confidentialityGCM n ∧
    (protectionOf S h c 104).mayFail n = integrityGCM n ∧ (protectionOf S h c 72).mayFail n = integrityChaCha20 n ∧
    (protectionOf S h (some 43) 43).mayEncrypt n = confidentialityCCM n ∧
    (protectionOf S h c 43).mayFail n = integrityCCM n := fun _ => by
  have (k : ℕ) : decide (n ^ 2 ≤ 2 ^ (k * 2)) = decide (n ≤ 2 ^ k) := by
    rw [pow_mul, decide_eq_decide, Nat.pow_le_pow_iff_left two_ne_zero]
  exact ⟨this 23, this 52, this 36, rfl, rfl⟩

/-! ## 5.1, 5.2, 6 Keys -/

variable (S : Rfc9001.Suite)

theorem packetKeys (s : Secret S.HASH) : packetKeys (suiteOf S.toCipherSuite) s = some ⟨key S s, iv S s⟩ := by
  refine Option.bind_eq_some_iff.2 ⟨key S s, ExpandLabel S.HASH s (label "quic key") empty .., ?_⟩
  exact Option.bind_eq_some_iff.2 ⟨_, ExpandLabel S.HASH s (label "quic iv") empty .., rfl⟩

theorem headerKey (h c i) (s : Secret S.HASH) : headerKey (protectionOf S h c i) s = some (hp S s) :=
  ExpandLabel S.HASH s (label "quic hp") empty ..

theorem initialSalt : initialSalt = initial_salt := digits_eq ..

theorem initial (id : Rfc9001.ConnectionID) : initialPRK ⟨id, id.2.2⟩ = some (initial_secret id) ∧
    initialSecret ⟨id, id.2.2⟩ .client = some (client_initial_secret (initial_secret id)) ∧
    initialSecret ⟨id, id.2.2⟩ .server = some (server_initial_secret (initial_secret id)) := by
  have : initialPRK ⟨id, id.2.2⟩ = some (initial_secret id) := by
    rw [initialPRK, initialSalt]; exact Extract _ _ _ (by have := id.2; simp; omega)
  simp only [initialSecret, this, Option.bind_eq_bind, Option.bind_some]
  exact ⟨trivial, ExpandLabel _ (initial_secret id) (label "client in") empty 32 (by decide),
    ExpandLabel _ (initial_secret id) (label "server in") empty 32 (by decide)⟩

theorem generation (H : Hash) [SuiteHash H] (s n) : generation H s n = some (secret H s n) := by
  induction n with
  | zero => rfl
  | succ n ih => exact (congrArg (·.bind fun x => KDF H x "quic ku" H.L) ih).trans (ExpandLabel H _ (label "quic ku") empty ..)

theorem keysAt (h c i s n) : keysAt (protectionOf S h c i) s n =
    some (⟨(keys S s n).1, (keys S s n).2.1⟩, (keys S s n).2.2) := by
  simp only [Rfc9001Second.keysAt, generation, packetKeys, headerKey, Option.bind_eq_bind, Option.bind_some]; rfl

theorem phase (n) : phase n = Rfc9001.keyPhase n := (keyPhase_eq n).symm

/-! ## 5.3, 5.4 Packets -/

theorem nonce (iv : Vector Byte (iv_length S.AEAD)) (pn : PacketNumber) : nonce iv pn.toNat = Rfc9001.nonce S iv pn := by
  rw [Rfc9001.nonce_eq, ← Rfc9846Second.Agree.nonce, BitVec.toNat_setWidth_of_le (by omega)]

theorem offset (first version) (d s : ConnectionID) (token length number payload) :
    Packet.offset ⟨first, d.val, number, payload⟩ = pn_offset.short d ∧
    Packet.offset ⟨first, longMiddle version d s token length, number, payload⟩ = pn_offset.long d s length token :=
  ⟨rfl, by rw [offset_long]; cases token <;> rfl⟩

theorem numberLength : ∀ b, numberLength b = pn_length b := by decide +kernel

theorem firstMask (mask b) : b ^^^ firstMask mask b = maskFirstByte b mask[0] := by
  have : ∀ b : Byte, isLong b ↔ b &&& 0x80 = 0x80 := by decide +kernel
  simp only [firstMask_eq, maskFirstByte, this]; split <;> rfl

theorem sample {n} (X : Vector Byte n) (offset) :
    sample X offset = if h : Sampled n offset 16 then some (Rfc9001.sample X offset 16 h) else none := by
  simp [sample_eq, Rfc9001.sample]

variable {offset : ℕ} (hp : Vector Byte S.HP.key_length)

section
variable {n : ℕ} (X : Vector Byte n) (hs : Sampled n offset S.HP.sample_length)

private theorem mask (h : 16 = _) : S.HP.header_protection hp ((Rfc9001.sample X offset 16 (h ▸ hs)).cast h) =
    S.HP.header_protection hp (Rfc9001.sample X offset _ hs) :=
  congrArg _ (Vector.toList_inj.1 (by simp [Vector.toList_cast, Rfc9001.sample, ← h]))

theorem apply (h0 : 0 < offset) : masked (S.HP.header_protection hp (Rfc9001.sample X offset _ hs))
    (X[0]'(by omega)) offset X = applyHeaderProtection S.HP hp X offset hs := by
  refine List.ext_getElem (by simp) fun j _ hj => ?_
  simp only [masked, spread, List.getElem_mapIdx, Vector.getElem_toList, getElem_apply _ _ _ hs h0, numberLength]
  split_ifs with a
  · subst a; exact firstMask ..
  · rfl
  · simp

theorem remove (h0 : 0 < offset) : masked (S.HP.header_protection hp (Rfc9001.sample X offset _ hs))
    ((removeHeaderProtection S.HP hp X offset hs)[0]'(by omega)) offset X =
      removeHeaderProtection S.HP hp X offset hs := by
  have := apply S hp (removeHeaderProtection S.HP hp X offset hs) hs h0
  rw [apply_remove _ _ _ _ h0, sample_remove _ _ _ _ h0] at this
  rw [← this, masked_masked]

end

variable (key : Vector Byte S.AEAD.K_LEN) (iv : Vector Byte (iv_length S.AEAD))

private theorem low (p : Packet) :
    natOfBytesBE (p.header.drop p.offset) = p.number.val % 2 ^ (8 * (p.header.length - p.offset)) := by
  rw [length_header, Nat.add_sub_cancel_left, Packet.header, List.drop_left' (by simp [Packet.offset]; omega), ← value_eq,
    value_digits, pow_mul]; rfl

/-- The first text takes packets of at most 2^16 bytes. -/
theorem protect (h c i) (p : Packet) (size : p.header.length + p.payload.length ≤ 2 ^ 16) :
    protect (protectionOf S h c i) hp ⟨key, iv⟩ p = if hs : Sampled _ p.offset S.HP.sample_length then
      some (Rfc9001.protect S key iv hp (.ofFin p.number) p.header p.payload p.offset
        ⟨size, hs, by simp [length_header, numberLength]; simp [Packet.header], low p⟩).toList else none := by
  have := S.sizes; have := iv_length_admissible S.AEAD
  have e : S.AEAD.tryEncrypt key (Rfc9846Second.nonce iv p.number) p.payload p.header =
      some (encrypt S key iv (.ofFin p.number) p.header p.payload size) := by
    rw [show Rfc9846Second.nonce iv p.number = _ from nonce S iv (.ofFin p.number)]
    exact dif_yes (by simp; omega) ..
  let P := first p.header.length p.header ++ encrypt S key iv (.ofFin p.number) p.header p.payload size
  have whole : p.header ++ (encrypt S key iv (.ofFin p.number) p.header p.payload size).toList = P := by simp [P]
  refine (congrArg (Option.bind · _) e).trans ?_
  simp only [Option.bind_eq_bind, Option.bind_some, whole, sample, h]
  split <;> [rename_i hs; rfl]
  rw [Option.bind_some, mask S hp P hs h, Rfc9001.protect, ← apply S hp P hs (by simp [Packet.offset]),
    show P[0]'_ = p.first from (Vector.getElem_append_left (by simp [Packet.header])).trans (getElem_first ..)]
  rfl

/-- The recovery of RFC 9000, which the first text has in place of an argument. -/
def recover (expected : ℕ) (x : Bytes) : Option Number :=
  let pn := DecodePacketNumber expected (natOfBytesBE x) (8 * x.length)
  if h : pn < 2 ^ 62 then some ⟨pn, h⟩ else none

theorem unmask (h c i) (h0 : 0 < offset) (X : Bytes) (hs P)
    (hP : P = removeHeaderProtection S.HP hp (first X.length X) offset hs) :
    unmask (protectionOf S h c i) hp offset X = some ⟨P[0]'(by omega), (P.toList.take offset).tail,
      first _ (P.toList.drop offset) (by have := pn_length_le (P[0]'(by omega)); simp [numberLength]; omega),
      P.toList.drop (offset + pn_length (P[0]'(by omega)))⟩ := by
  have whole : (first X.length X).toList = X := by simp
  have sampled := sample (first X.length X) offset
  have removed := remove S hp (first X.length X) hs h0
  have zero := getElem_remove S.HP hp (first X.length X) hs h0 0 (by omega)
  have head : X.head? = some ((first X.length X)[0]'(by omega)) := by simp [List.head?_eq_getElem?]
  simp only [whole, h, hs, ↓reduceDIte, ↓reduceIte, ← firstMask, ← hP] at sampled removed zero
  simp only [Rfc9001Second.unmask, sampled, head, Option.bind_eq_bind, Option.bind_some]
  generalize hm : S.HP.header_protection hp (Vector.cast ..) = m
  obtain rfl := (mask S hp _ hs h).symm.trans hm
  generalize hb : _ ^^^ Rfc9001Second.firstMask .. = b
  obtain rfl := zero.trans hb
  have := pn_length_le (P[0]'(by omega))
  simp [removed, Rfc9846Second.cut, numberLength, guard, h0.ne', show offset ≤ X.length by omega,
    show pn_length (P[0]'(by omega)) ≤ X.length - offset by omega]

theorem unprotect (h c i) {e : ℕ} (he : e < 2 ^ 62) (h0 : 0 < offset) (X : Bytes) :
    (unprotect (protectionOf S h c i) hp (recover e) (fun _ _ => some ⟨key, iv⟩) offset X).map
      (fun p => (.ofFin p.number, p.header, p.payload)) = Rfc9001.unprotect S key iv hp e X offset := by
  unfold Rfc9001Second.unprotect Rfc9001.unprotect
  split <;> rename_i hs
  · simp [Rfc9001Second.unmask, sample_eq, h, hs]
  rw [unmask S hp h c i h0 X (not_not.1 hs) _ rfl]
  simp only [Option.bind_eq_bind, Option.bind_some, toList_first, numberLength, BitVec.ofNatLT_eq_ofNat]
  generalize removeHeaderProtection .. = P
  have := pn_length_le (P[0]'(by omega))
  obtain ⟨k, hk⟩ : ∃ k, 8 * pn_length (P[0]'(by omega)) = k + 1 :=
    ⟨8 * pn_length (P[0]'(by omega)) - 1, by unfold pn_length; omega⟩
  generalize hE : (P.toList.drop offset).take (pn_length _) = E
  have length : E.length = pn_length (P[0]'(by omega)) := by simp [← hE]; omega
  have header : P.toList.take (offset + pn_length (P[0]'(by omega))) = P[0]'(by omega) :: (P.toList.take offset).tail ++ E := by
    rw [List.take_add, hE, ← List.cons_head_tail (l := P.toList.take offset) (List.ne_nil_of_length_pos (by simp; omega))]
    simp [List.head_eq_getElem]
  have number : (P.toList.take (offset + pn_length (P[0]'(by omega)))).drop offset = E := by
    rw [List.take_add, hE, List.drop_left' (by simp; omega)]
  have closest := DecodePacketNumber_closest (t := natOfBytesBE E) (k := k) he
    (by rw [← hk, pow_mul, ← length, ← value_eq]; exact value_lt E) (by omega)
  rw [number]
  simp only [recover, length, header, hk, closest.1, not_true, ↓reduceDIte, Option.bind_some, decrypt, ← nonce,
    Option.map_bind, Function.comp_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt closest.1]
  refine Option.bind_congr fun _ _ => congrArg some (Prod.ext (BitVec.ofNatLT_eq_ofNat _) (Prod.ext ?_ rfl))
  refine congrArg (P[0]'(by omega) :: (P.toList.take offset).tail ++ ·)
    (value_injective (X := digits _ (DecodePacketNumber ..)) (by simp [length, numberLength]) ?_)
  rw [value_digits, numberLength, value_eq, show 256 = 2 ^ 8 from rfl, ← pow_mul]
  simpa only [hk] using closest.2.1

/-! ## 5.8 Retry packet integrity -/

theorem retryKeys : retryKeys.key = retryKey ∧ retryKeys.iv = retryNonce ∧ retrySecret = Rfc9001.retrySecret :=
  ⟨digits_eq .., digits_eq .., digits_eq ..⟩

theorem pseudoPacket (id : Rfc9001.ConnectionID) (retry) : pseudoPacket ⟨id, id.2.2⟩ retry = retryPseudoPacket id retry := by
  simp [Rfc9001Second.pseudoPacket, retryPseudoPacket, digits, BitVec.ofNatLT_eq_ofNat, Vector.toList_ofFn]

theorem retryTag (id : Rfc9001.ConnectionID) (retry h) :
    retryTag ⟨id, id.2.2⟩ retry = some (retryIntegrityTag id retry h) := by
  rw [Rfc9001Second.retryTag, pseudoPacket, retryKeys.1, retryKeys.2.1]
  exact dif_yes ..

theorem retryValid (id : Rfc9001.ConnectionID) (X h) : retryValid ⟨id, id.2.2⟩ X = validRetry id X h := by
  rw [Bool.eq_iff_iff, retryValid_iff, validRetry_iff]
  refine exists_congr fun retry => ⟨?_, fun ⟨h, e⟩ => ⟨_, retryTag id retry h, e⟩⟩
  rintro ⟨tag, e, rfl⟩
  have h' : retry.length ≤ 2 ^ 16 := by simp at h; omega
  exact ⟨h', by rw [Option.some.inj (e.symm.trans (retryTag id retry h'))]⟩

end Standards.Rfc9001Second.Agree
