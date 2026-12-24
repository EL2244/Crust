import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Data.Nat.Log
import Mathlib.Order.Bounds.Defs
import Mathlib.Tactic.NormNum
import Standards.Rfc5116.Lemmas
import Standards.Rfc8554.Lemmas
import Standards.Rfc9605Second
import Standards.Sp80038a.Lemmas
import Theorems.Rfc8017.Primitives

/-! # RFC 9605, second text: the definitions as mathematics, and the readings compared -/
namespace Standards.Rfc9605Second
open Rfc8554 (bytesBE_natOfBytesBE natOfBytesBE_lt)

/-! ## 4.3 SFrame header -/

namespace Compact

theorem toNat_half (c : Compact) : c.half.toNat = match c with | short v => v.val | long k _ => 8 + k.val := by
  cases c with
  | short v => revert v; decide
  | long k d => simp only [half]; clear d; revert k; decide

theorem toNat_value (c : Compact) :
    c.value.toNat = match c with | short v => v.val | long _ digits => natOfBytesBE digits := by
  cases c with
  | short v => exact Nat.mod_eq_of_lt (by omega)
  | long k d =>
    exact Nat.mod_eq_of_lt ((natOfBytesBE_lt d).trans_le (Nat.pow_le_pow_right (by omega) (by omega)))

private theorem log_bounds {x : ℕ} (h : x ≠ 0) : 256 ^ (x.log2 / 8) ≤ x ∧ x < 2 ^ (8 * (x.log2 / 8 + 1)) :=
  ⟨by rw [show 256 = 2 ^ 8 from rfl, ← pow_mul]
      exact (Nat.pow_le_pow_right (by omega) (Nat.mul_div_le ..)).trans (Nat.log2_self_le h),
   (Nat.log2_lt h).1 (by omega)⟩

private theorem digits_of {x : BitVec 64} (h : ¬x.toNat < 8) :
    natOfBytesBE (bytesBE (n := x.toNat.log2 / 8 + 1) (x.setWidth _)) = x.toNat := by
  rw [natOfBytesBE_bytesBE, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (log_bounds (by omega)).2]

@[simp] theorem value_of (x : BitVec 64) : (of x).value = x := by
  apply BitVec.eq_of_toNat_eq; unfold of; split <;> rw [toNat_value]
  exact digits_of ‹_›

theorem minimal_of (x : BitVec 64) : (of x).Minimal := by
  unfold of; split
  · trivial
  · simp only [Minimal, digits_of ‹_›]; exact ⟨by omega, (log_bounds (by omega)).1⟩

theorem of_value {c : Compact} (h : c.Minimal) : of c.value = c := by
  have e := c.toNat_value
  cases c with
  | short v => simp [of, e]
  | long k d =>
    obtain ⟨h₁, h₂⟩ := h
    have l := natOfBytesBE_lt d
    have : (natOfBytesBE d).log2 / 8 = k := by
      rw [show 256 = 2 ^ 8 from rfl, ← pow_mul, ← Nat.le_log2 (by omega)] at h₂
      rw [← Nat.log2_lt (by omega)] at l; omega
    dsimp only at e
    generalize (long _ d).value = x at e
    simp only [of, dif_no (show ¬x.toNat < 8 by omega)]
    have key (n : Fin 8) (hn : n = k) : long n (bytesBE (x.setWidth _)) = long k d := by
      subst hn; rw [← BitVec.ofNat_toNat, e, bytesBE_natOfBytesBE]
    exact key _ (Fin.ext (by rw [← this, ← e]))

/-- Each value has one minimal form. -/
def minimalEquiv : BitVec 64 ≃ {c : Compact // c.Minimal} :=
  ⟨fun x => ⟨of x, minimal_of x⟩, fun c => c.1.value, value_of, fun c => Subtype.ext (of_value c.2)⟩

/-- What a sender appends are the digits in base 256. -/
theorem appended_of (x : BitVec 64) :
    (of x).appended.map (·.toNat) = if x.toNat < 8 then [] else (Nat.digits 256 x.toNat).reverse := by
  have ofDigits (X : Bytes) : Nat.ofDigits 256 (X.map (·.toNat)) = natOfBytesLE X := by
    induction X <;> simp_all [Nat.ofDigits_cons, natOfBytesLE]
  unfold of; split
  · rfl
  · rename_i h
    have e := digits_of h
    have b := log_bounds (x := x.toNat) (by omega)
    rw [← List.reverse_inj, List.reverse_reverse, ← List.map_reverse]
    refine Nat.ofDigits_inj_of_len_eq (b := 256) (by omega) ?_ ?_ (fun _ => Nat.digits_lt_base (by omega)) ?_
    · rw [Nat.length_digits _ _ (by omega) (by omega), Nat.log_eq_of_pow_le_of_lt_pow b.1 (by rw [pow_mul] at b; exact b.2)]
      simp [appended]
    · simp only [List.forall_mem_map]; exact fun b _ => b.isLt
    · rw [ofDigits, Nat.ofDigits_digits]; exact e

/-- The minimal forms are those with the fewest bytes. -/
theorem minimal_iff (c : Compact) :
    c.Minimal ↔ ∀ c' : Compact, c'.value = c.value → c.appended.length ≤ c'.appended.length := by
  have key {a b : Compact} (h : a.Minimal) (e : b.value = a.value) :
      a.appended.length ≤ b.appended.length ∧ (b.appended.length ≤ a.appended.length → b.Minimal) := by
    have e := congrArg BitVec.toNat e
    simp only [toNat_value] at e
    rcases a with _ | ⟨k, a⟩ <;> rcases b with _ | ⟨l, b⟩ <;> simp only [appended, Minimal] at *
    · simp
    · simp
    · omega
    · have := natOfBytesBE_lt b
      rw [pow_mul, e] at this
      have := (Nat.pow_lt_pow_iff_right (by omega)).1 (h.2.trans_lt this)
      simp only [Vector.length_toList, e]
      exact ⟨by omega, fun le => ⟨h.1, (Nat.pow_le_pow_right (by omega) (by omega)).trans h.2⟩⟩
  exact ⟨fun h _ e => (key h e).1, fun h => (key (minimal_of c.value) (by simp)).2 (h _ (by simp))⟩

theorem read_eq_some {half X c rest} : read half X = some (c, rest) ↔ half = c.half ∧ X = c.appended ++ rest := by
  have flag : ∀ (h : BitVec 4) (k : Fin 8), (h = 0#1 ++ BitVec.ofFin (w := 3) k ↔ h.msb = false ∧ (h.setWidth 3).toFin = k) ∧
    (h = 1#1 ++ BitVec.ofFin (w := 3) k ↔ h.msb = true ∧ (h.setWidth 3).toFin = k) := by decide
  cases c with
  | short v => cases h : half.msb <;> simp [read, Compact.half, appended, flag, h]
  | long k d =>
    simp only [read, Compact.half, appended, flag]
    cases h : half.msb
    · simp
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, true_and]
      constructor
      · intro e; split at e
        · simp only [Option.some.injEq, Prod.mk.injEq, long.injEq] at e
          obtain ⟨⟨rfl, e⟩, rfl⟩ := e; cases e; simp
        · cases e
      · rintro ⟨rfl, rfl⟩; simp [← Vector.toList_inj]

end Compact

/-- A string has one reading as a header and a rest. -/
theorem split_eq_some {X H rest} : split X = some (H, rest) ↔ X = H.bytes ++ rest := by
  have halves : ∀ (c : Byte) (a b : BitVec 4), c = a ++ b ↔ c.extractLsb' 4 4 = a ∧ c.extractLsb' 0 4 = b := by
    intro c a b; constructor
    · rintro rfl; constructor <;> ext i hi <;> grind
    · rintro ⟨rfl, rfl⟩; revert c; decide
  obtain ⟨K, C⟩ := H
  cases X <;> simp [split, Header.bytes, Option.bind_eq_some_iff, Compact.read_eq_some, halves]
  grind

theorem length_header (H : Header) : 1 ≤ H.bytes.length ∧ H.bytes.length ≤ 17 := by
  obtain ⟨_ | _, _ | _⟩ := H <;> simp [Header.bytes, Compact.appended] <;> omega

/-! ## 4.4 Encryption schema -/

private theorem bytesBE_xor {n : ℕ} (x y : BitVec (8 * n)) : bytesBE (x ^^^ y) = bytesBE x ^^^ bytesBE y := by
  ext i hi : 1; rw [getElem_xor_bytes]; ext; simp [bytesBE, bytesLE]

/-- The pseudocode, as corrected. -/
theorem nonce_eq {Nn : ℕ} (salt : Vector Byte Nn) (CTR : BitVec 64) :
    nonce salt CTR = salt ^^^ bytesBE (CTR.setWidth _) := by
  rw [nonce, BitVec.ofNat_xor, bytesBE_xor, bytesBE_natOfBytesBE, BitVec.ofNat_toNat]

theorem nonce_injective {Nn : ℕ} (h : 8 ≤ Nn) (salt : Vector Byte Nn) : (nonce salt).Injective := fun a b e => by
  have (x : BitVec 64) : natOfBytesBE (nonce salt x) = natOfBytesBE salt ^^^ x.toNat := by
    rw [nonce, natOfBytesBE_bytesBE]
    exact Nat.mod_eq_of_lt (Nat.xor_lt_two_pow (natOfBytesBE_lt _) (x.isLt.trans_le (Nat.pow_le_pow_right (by omega) (by omega))))
  exact BitVec.eq_of_toNat_eq (by simpa [this, ← Nat.xor_assoc] using congrArg (natOfBytesBE salt ^^^ natOfBytesBE ·.toList) e)

def AEAD.Correct {Nk Nn Nt} (A : AEAD Nk Nn Nt) : Prop :=
  ∀ key nonce aad pt ct, A.Encrypt key nonce aad pt = some ct → A.Decrypt key nonce aad ct = some pt

variable {S : Suite}

theorem decrypt_encrypt (correct : S.AEAD.Correct) {c : Client S} {base_key KID CTR metadata plaintext X strict}
    (key : c KID = some (.receiving base_key)) (e : encrypt base_key KID CTR metadata plaintext = some X) :
    c.decrypt strict metadata X = .ok plaintext := by
  obtain ⟨ct, e', rfl⟩ := Option.map_eq_some_iff.1 e
  have : (Header.of KID CTR).Minimal := ⟨Compact.minimal_of _, Compact.minimal_of _⟩
  have hK : (Header.of KID CTR).KID.value = KID := Compact.value_of _
  simp only [Client.decrypt, split_eq_some.2 rfl, this, hK, key, keyed] at e' ⊢
  simp [correct _ _ _ _ _ e']

/-- The two receivers differ only on headers that are not minimal. -/
theorem decrypt_strict (c : Client S) (metadata : Bytes) (H : Header) (rest : Bytes) :
    c.decrypt true metadata (H.bytes ++ rest) =
      if H.Minimal then c.decrypt false metadata (H.bytes ++ rest) else .error .discard := by
  simp only [Client.decrypt, split_eq_some.2 rfl]; split <;> simp_all

theorem length_encrypt {base_key : BaseKey S} {KID CTR metadata plaintext X}
    (e : encrypt base_key KID CTR metadata plaintext = some X) : X.length =
      plaintext.length + (1 + (Compact.of CTR).appended.length + (Compact.of KID).appended.length + S.Nt) := by
  obtain ⟨ct, -, rfl⟩ := Option.map_eq_some_iff.1 e
  simp [Header.bytes, Header.of]; omega

/-- The KID and CTR of each ciphertext in a run of requests, of which some may be refused. -/
def Client.used (c : Client S) : List (BitVec 64 × Bytes × Bytes) → List (BitVec 64 × BitVec 64)
  | [] => []
  | (KID, metadata, plaintext) :: rest =>
    match c.send KID metadata plaintext with
    | .ok (X, c) => ((split X).map fun (H, _) => (H.KID.value, H.CTR.value)).toList ++ c.used rest
    | .error _ => c.used rest

theorem used_nodup (c : Client S) (requests) : (c.used requests).Nodup := by
  suffices (c.used requests).Nodup ∧ ∀ p ∈ c.used requests, ∃ b n, c p.1 = some (.sending b n) ∧ n.val ≤ p.2.toNat from this.1
  fun_induction Client.used c requests with
  | case1 => simp
  | case3 _ _ _ _ _ _ _ ih => exact ih
  | case2 c KID metadata plaintext rest X c' e ih =>
    unfold Client.send at e
    split at e <;> [split at e; cases e] <;> [split at e; cases e] <;> cases e
    rename_i b n hc hn _ hX
    obtain ⟨ct, -, rfl⟩ := Option.map_eq_some_iff.1 hX
    simp only [split_eq_some.2 rfl, Header.of, Compact.value_of, Option.map_some, Option.toList_some, List.singleton_append,
      List.nodup_cons, List.forall_mem_cons, ih.1, and_true]
    refine ⟨fun m => ?_, ⟨b, n, hc, by simp⟩, fun p m => ?_⟩
    · obtain ⟨_, _, e, le⟩ := ih.2 _ m
      simp only [Client.set, ↓reduceIte] at e; cases e; simp at le
    · obtain ⟨b', n', e, le⟩ := ih.2 _ m
      unfold Client.set at e; split at e
      · cases e; exact ⟨b, n, by simp [*], by simp at le; omega⟩
      · exact ⟨b', n', e, le⟩

/-- A member that sends and receives under one base key, as in 5.2, does not meet the first reading. -/
theorem not_oneUse (base_key : BaseKey S) {mine theirs : BitVec 64} (h : mine ≠ theirs) :
    ¬((Client.create.addSendKey mine base_key).addRecvKey theirs base_key).OneUse := fun one =>
  one mine theirs base_key 0 base_key (by simp [Client.addRecvKey, Client.addSendKey, Client.set, h])
    (by simp [Client.addRecvKey, Client.set]) rfl

/-! ## 4.5 Cipher suites -/

theorem counterBlock_eq (nonce : Vector Byte 12) {j : ℕ} (h : j < 2 ^ 32) : counterBlock nonce j = counterBlock32 nonce j := by
  have append (X Y : Bytes) : natOfBytesLE (X ++ Y) = natOfBytesLE X + 256 ^ X.length * natOfBytesLE Y := by
    induction X <;> simp_all [natOfBytesLE]; ring
  have := natOfBytesBE_bytesBE (n := 4) (.ofNat 32 j)
  rw [← bytesBE_natOfBytesBE (counterBlock32 nonce j), counterBlock]
  simp only [natOfBytesBE, counterBlock32, Vector.toList_append, List.reverse_append, append] at this ⊢
  simp [this, Nat.mod_eq_of_lt (show j < 4294967296 from h), Nat.add_comm, Nat.mul_comm]

variable (cipher : Vector Byte 16 → Vector Byte 16) (nonce : Vector Byte 12)

theorem getElem_CTR_mode (X : Bytes) (i : ℕ) (h : i < X.length) :
    (CTR_mode cipher nonce X)[i] = X[i] ^^^ (cipher (counterBlock nonce (i / 16)))[i % 16] := by
  rw [CTR_mode, getElem_xor_bytes]; simp

theorem CTR_mode_CTR_mode (X : Bytes) : (CTR_mode cipher nonce (CTR_mode cipher nonce X)).toList = X :=
  List.ext_getElem (by simp) fun i h _ => by simp [getElem_CTR_mode, BitVec.xor_assoc]

open Sp80038a in
/-- It is the mode of SP 800-38A with these counter blocks. -/
theorem CTR_mode_eq (X : Bytes) (h) (T : Vector (Block 128) _)
    (hT : ∀ j hj, (T[j]'hj).toList = bitsOfBytesMsb (counterBlock nonce j)) :
    bitsOfBytesMsb (CTR_mode cipher nonce X) =
      (CTR_Encryption (onBits (n := 16) cipher) T (.ofBits 128 (bitsOfBytesMsb X) h)).toBits.toList := by
  have := count_rest 128 h
  refine List.ext_getElem (by simp at *; omega) fun i hi _ => ?_
  have hi' : i < 8 * X.length := by simpa using hi
  have := le_ceilDiv_mul len(bitsOfBytesMsb X) 128
  rw [Vector.getElem_toList, getElem_CTR_Encryption _ _ _ _ _ (by simp [count] at *; omega)]
  have bit {n} {V : Vector Bool n} {L} (e : V.toList = L) (k : ℕ) (hk : k < n) : V[k] = L[k]'(by simpa [← e] using hk) := by simp [← e]
  rw [bit (toBits_ofBits ..), bit (bitsOfBytesMsb_onBits (n := 16) cipher _ _ (hT _ _))]
  simp only [getElem_bitsOfBytesMsb]
  simp [getElem_CTR_mode, Nat.div_div_eq_div_mul, show i % 128 / 8 = i / 8 % 16 by omega, show i % 128 % 8 = i % 8 by omega]

namespace Compound
variable (P : Compound)

theorem subkeys (key) : P.enc_key key ++ P.auth_key key = key := by
  ext i hi : 1; simp only [Vector.getElem_append, enc_key, auth_key, Vector.getElem_ofFn]; split <;> congr 1; omega

/-- Decryption is the inverse of encryption. -/
theorem Decrypt_eq_some {key nonce aad X pt} :
    P.AEAD.Decrypt key nonce aad X = some pt ↔ (P.AEAD.Encrypt key nonce aad pt).map (·.toList) = some X := by
  simp only [AEAD]
  constructor
  · intro e
    split at e <;> [split at e; cases e] <;> cases e
    rename_i h e
    rw [dif_yes (by simpa [Nat.min_eq_left] using h.2)]
    simp only [Option.map_some, Vector.toList_append, CTR_mode_CTR_mode]
    exact congrArg some e.symm
  · intro e
    split at e <;> cases e
    rename_i h
    rw [dif_yes (by simpa using h), if_yes (by simp)]
    have congr {a b : Bytes} (e : a = b) {c n} : (CTR_mode c n a).toList = (CTR_mode c n b).toList := e ▸ rfl
    exact congrArg some ((congr (by simp)).trans (CTR_mode_CTR_mode ..))

end Compound

theorem correct {value S} (h : registry value = some S) : S.AEAD.Correct := by
  have c (P : Compound) : P.AEAD.Correct := fun _ _ _ _ _ e => P.Decrypt_eq_some.2 (by rw [e]; rfl)
  have r (X : Rfc5116.AEAD) (h) [X.Correct] : (AEAD.ofRfc5116 X h).Correct := fun _ _ _ _ _ e => by
    obtain ⟨_, e', rfl⟩ := Option.map_eq_some_iff.1 e
    exact Rfc5116.AEAD.tryDecrypt_tryEncrypt _ _ _ _ _ e'
  have := List.mem_of_find?_eq_some h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at this
  rcases this with rfl | rfl | rfl | rfl | rfl
  exacts [c _, c _, c _, r _ fun _ => rfl, r _ fun _ => rfl]

/-! ## 5 Key management -/

theorem ratcheted_eq (base_key : BaseKey S) (i : ℕ) : ratcheted base_key i = ratchet^[i] base_key := by
  induction i <;> simp_all [ratcheted, Nat.repeat, Function.iterate_succ_apply']

private theorem toNat_append {m n} (x : BitVec m) (y : BitVec n) : (x ++ y).toNat = x.toNat <<< n + y.toNat := by
  rw [BitVec.toNat_append, Nat.shiftLeft_add_eq_or_of_lt y.isLt]

theorem toNat_senderKID (R key_generation ratchet_step h) : (senderKID R key_generation ratchet_step h).toNat =
    (key_generation.toNat <<< R) + ratchet_step % (1 <<< R) := by
  simp only [senderKID, BitVec.toNat_cast, toNat_append, BitVec.toNat_ofNat, Nat.one_shiftLeft]

theorem indexBits_eq (group_size : ℕ) : indexBits group_size = Nat.clog 2 group_size := by
  unfold indexBits; split
  · rw [Nat.clog_of_right_le_one ‹_›]
  · refine ((Nat.clog_le_iff_le_pow (by omega)).2 ?_).antisymm' ((Nat.lt_clog_iff_pow_lt (by omega)).2 ?_)
    · have := @Nat.lt_log2_self (group_size - 1); omega
    · have := Nat.log2_self_le (n := group_size - 1) (by omega); omega

theorem isLeast_indexBits (group_size : ℕ) : IsLeast {S | group_size ≤ 1 <<< S} (indexBits group_size) := by
  simp [IsLeast, lowerBounds, indexBits_eq, Nat.one_shiftLeft, ← Nat.clog_le_iff_le_pow]

theorem toNat_mlsKID (S E context sender_index epoch h) : (mlsKID S E context sender_index epoch h).toNat =
    (context.toNat <<< (S + E)) + (sender_index.toNat <<< E) + epoch % (1 <<< E) := by
  simp only [mlsKID, BitVec.toNat_cast, toNat_append, BitVec.toNat_ofNat, Nat.shiftLeft_eq]; ring_nf

/-- The KID values of two members differ, whatever contexts they choose. -/
theorem mlsKID_eq_iff {S E context context' index index' epoch epoch' h} :
    mlsKID S E context index epoch h = mlsKID S E context' index' epoch' h ↔
      context = context' ∧ index = index' ∧ epoch ≡ epoch' [MOD 2 ^ E] := by
  have inj {m n} {x x' : BitVec m} {y y' : BitVec n} : x ++ y = x' ++ y' ↔ x = x' ∧ y = y' :=
    ⟨fun e => ⟨by simpa [BitVec.extractLsb'_append_eq_left] using congrArg (·.extractLsb' n m) e,
      by simpa [BitVec.extractLsb'_append_eq_right] using congrArg (·.extractLsb' 0 n) e⟩, by rintro ⟨rfl, rfl⟩; rfl⟩
  rw [mlsKID, mlsKID, BitVec.toNat_eq, BitVec.toNat_cast, BitVec.toNat_cast, ← BitVec.toNat_eq, inj, inj, and_assoc,
    BitVec.toNat_eq (x := .ofNat ..)]; rfl

/-- A KID finds the epoch that was introduced last among those with its low-order bits. -/
theorem find_introduce {α} {S E context index e h} (t : Epochs E α) (epoch x) :
    (t.introduce epoch x).find (mlsKID S E context index e h) =
      if e ≡ epoch [MOD 2 ^ E] then some x else t.find (mlsKID S E context index e h) := by
  have : (mlsKID S E context index e h).setWidth E = .ofNat E e := by
    ext i hi; simp [mlsKID, BitVec.getLsbD_append, hi]
  simp only [Epochs.find, Epochs.introduce, this, BitVec.toNat_eq (x := .ofNat ..), BitVec.toNat_ofNat, Nat.ModEq]

/-! ## 7 and appendix B -/

theorem rate_example : attacker_success_rate (2 ^ 20) 4 = 1 / 2 ^ 12 := by norm_num [attacker_success_rate]

/-- The columns of overhead in kbps, to one decimal place, by ciphertexts per second. -/
theorem overhead_tables : ∀ row ∈ [(25 / 3, 1.4), (50, 8.6), (100, 17.2), (7.5, 1.3), (15, 2.6), (30, 5.2), (60, 10.3),
    (180, 30.9), (780, 134.1)], |OverheadKbps 3 2 16 row.1 - row.2| < 0.05 := by
  norm_num [OverheadKbps, abs_lt]

end Standards.Rfc9605Second
