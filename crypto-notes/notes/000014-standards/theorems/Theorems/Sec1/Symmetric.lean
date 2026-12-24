import Standards.Rfc3394.Lemmas
import Standards.Sp80038a.Lemmas
import Theorems.Fips198
import Theorems.Sec1.Conversions

/-! Sections 3.5 to 3.10: hash functions, key derivation, the symmetric schemes and random numbers. -/
namespace Standards.Sec1

private theorem toList_whole {α : Type} (X : List α) : (whole X).toList = X := by simp

private theorem bits_whole (M : Bytes) : (octetsToBits (whole M)).toList = bitsOfBytesMsb M := by
  rw [octetsToBits_eq, toList_whole]

private theorem octets_whole {X : Bits} {M : Bytes} (e : X = bitsOfBytesMsb M) : (bitsToOctets (whole X)).toList = M :=
  bitsOfBytesMsb_inj (by
    rw [← octetsToBits_eq, octetsToBits_bitsToOctets, toList_whole, e, length_bitsOfBytesMsb, ceilDiv_octets]; simp)

/-! ## 3.5 -/

private theorem hashFunction_eq {B L max max'} {H H' sizes sizes'} (e : ∀ M h h', H M h = H' M h') (M : Bytes) (h h') :
    hashFunction B L max H sizes M h = Hash.ofBitsMsb B L max' H' sizes' M h' := by
  refine Vector.toList_inj.1 ((Vector.toList_cast (ceilDiv_octets L)).trans ((bitsToOctets_eq _).trans ?_))
  simp only [bits_whole]; rw [e]

/-- The five functions are those of FIPS 180-4, on messages that are one octet short of its limit. -/
theorem hash_eq_fips180 (M : Bytes) :
    (∀ h, SHA1 M h = Fips180.SHA1.bytes M (Nat.lt_of_lt_pred h)) ∧
    (∀ h, SHA224 M h = Fips180.SHA224.bytes M (Nat.lt_of_lt_pred h)) ∧
    (∀ h, SHA256 M h = Fips180.SHA256.bytes M (Nat.lt_of_lt_pred h)) ∧
    (∀ h, SHA384 M h = Fips180.SHA384.bytes M (Nat.lt_of_lt_pred h)) ∧
    (∀ h, SHA512 M h = Fips180.SHA512.bytes M (Nat.lt_of_lt_pred h)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> intro h <;> refine hashFunction_eq ?_ M h _ <;> intros <;> with_reducible rfl

theorem hash_eq_none_iff (H : Hash) (M : Bytes) : hash H M = none ↔ H.max ≤ M.length := by simp [hash]

/-! ## 3.6.1 -/

theorem KDF_eq_none_iff (H : Hash) (Z l S) :
    ANSI_X9_63_KDF H Z l S = none ↔ H.max ≤ Z.length + S.length + 4 ∨ H.L * (2 ^ 32 - 1) ≤ l := by
  simp only [ANSI_X9_63_KDF]; split_ifs <;> simp <;> omega

/-- Octet `i` of the key is octet `i mod hashlen` of the hash value with the counter `⌊i / hashlen⌋ + 1`. -/
theorem getElem_KDF {H : Hash} {Z l S K} (e : ANSI_X9_63_KDF H Z l S = some K) (i : ℕ) (hi : i < l) :
    ∃ h h', K[i] = (H (Z ++ integerToOctets (i / H.L + 1) 4 h ++ S) h')[i % H.L]'(Nat.mod_lt _ H.sizes.1) := by
  simp only [ANSI_X9_63_KDF] at e
  split_ifs at e with h₁ h₂
  cases e
  have : i / H.L < 2 ^ 32 - 1 := Nat.div_lt_of_lt_mul (hi.trans h₂)
  exact ⟨by omega, by simp; omega, by simp⟩

/-- A shorter key is a prefix of a longer one. -/
theorem KDF_prefix {H : Hash} {Z l l' S K} (e : ANSI_X9_63_KDF H Z l S = some K) (h : l' ≤ l) :
    ANSI_X9_63_KDF H Z l' S = some (leftmost l' K.toList) := by
  obtain ⟨K', e'⟩ := Option.ne_none_iff_exists'.1 (mt (KDF_eq_none_iff H Z l' S).1 fun n =>
    nomatch e.symm.trans ((KDF_eq_none_iff H Z l S).2 (by omega)))
  rw [e']; congr; ext1 i hi
  obtain ⟨_, _, a⟩ := getElem_KDF e i (by omega)
  obtain ⟨_, _, b⟩ := getElem_KDF e' i hi
  simp [a, b]

/-! ## 3.7 -/

theorem MAC.check_iff (S : MAC) (K M D) : S.check K M D ↔ (S.tag K M).map (·.toList) = some D := by
  simp only [check, tag]
  cases S.mac .. with
  | none => simp
  | some D' =>
    simp only [Id.run_pure, decide_eq_true_eq, bits_whole, Option.bind_eq_bind, Option.bind_some, Option.pure_def,
      Option.map_some, Option.some.injEq, Vector.toList_cast, bitsToOctets_eq]
    exact ⟨fun e => bitsOfBytesMsb_inj ((bitsOfBytesMsb_bytesOfBitsMsb _).trans e),
      fun e => e ▸ (bitsOfBytesMsb_bytesOfBitsMsb _).symm⟩

/-- The tag is the leftmost `x / 8` octets of HMAC as RFC 2104 defines it. -/
theorem HMAC_tag {B L x max : ℕ} (H : Fips198.HashFunction B L) (h) (hm : 8 * max ≤ 2 ^ B) (sizes) (K : Vector Byte L)
    (M : Bytes) (h') : ((HMAC B L @H x h).tag K M).map (·.toList) =
      some ((Rfc2104.HMAC (.ofBitsMsb B L max (fun M _ => H M) sizes) K M h').toList.take (x / 8)) := by
  have lt : (octetsToBits (whole M)).toList.length < 2 ^ B - 8 * B := by have := h'.2; simp at this ⊢; omega
  have := Fips198.HMAC_Msb (@H) hm sizes K M (by simp; omega) (by simp at lt ⊢; omega) h'
  simp only [MAC.tag, dif_yes lt, Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.map_some,
    Vector.toList_cast, bitsToOctets_eq, Option.some.injEq]
  refine bitsOfBytesMsb_inj ?_
  rw [bitsOfBytesMsb_bytesOfBitsMsb, bitsOfBytesMsb_take, ← this, Fips198.truncate, toList_first]
  congr 3
  exacts [octetsToBits_eq K, bits_whole M]

/-! ## 3.8, 3.9 -/

/-- A ciphertext has the length of the message, and decrypts to it under the same key. -/
def ENC.Correct (S : ENC) : Prop := ∀ M K C, S.encrypt M K = some C →
  ∃ e : M.length = C.length, S.decrypt C (K.cast (congrArg _ e)) = some M

private theorem ENC.correct {S : ENC} (h : ∀ l K (M : Vector Bool (8 * l)) C, S.enc K M = some C →
    ∃ C' : Vector Bool (8 * l), C = C' ∧ S.dec K C' = some M.toList) : S.Correct := fun M K C e => by
  obtain ⟨_, e', ⟨⟩⟩ := Option.bind_eq_some_iff.1 e
  obtain ⟨C', rfl, d⟩ := h _ _ _ _ e'
  have c : (bitsToOctets (whole C'.toList)).toList = bytesOfBitsMsb C' := octets_whole (bitsOfBytesMsb_bytesOfBitsMsb _).symm
  have dec {l l'} (e : l = l') (K : Vector Byte (S.enckeylen l)) (X : Vector Bool (8 * l)) (Y : Vector Bool (8 * l'))
      (h : X.toList = Y.toList) : S.dec (octetsToBits (K.cast (congrArg _ e))) Y = S.dec (octetsToBits K) X := by
    subst e; rw [Vector.toList_inj.1 h]; rfl
  have len := Vector.length_toList.symm.trans (congrArg List.length c).symm
  refine ⟨len, ?_⟩
  rw [decrypt, dec len K C' _ (by rw [bits_whole, c, bitsOfBytesMsb_bytesOfBitsMsb]), d]
  exact congrArg some (octets_whole (bits_whole M))

theorem XOR_correct : XOR.Correct :=
  ENC.correct fun _ K M _ e => ⟨K ^^^ M, (Option.some.inj e).symm, by
    simp only [Option.some.injEq, Vector.toList_inj]; ext; simp⟩

section
open Sp80038a
variable (Nk : ℕ) {Nr : ℕ} [Fips197.Combination Nk Nr]

theorem AES_CBC_correct : (AES_CBC Nk).Correct := ENC.correct fun l K M C e => by
  have key {n} (C : Vector (Block 128) n) (hn : 1 ≤ n) (f) : onBlocks f C.flatten = some (f C hn).flatten.toList := by
    have seg (m) (h : C.flatten.toList.length = m * 128) (hm : 1 ≤ m) :
        (f (segments m 128 C.flatten h) hm).flatten.toList = (f C hn).flatten.toList := by
      obtain rfl : n = m := by simpa using h
      rw [segments_flatten]
    rw [onBlocks, dif_yes (by simp; omega), seg]
  simp only [onBlocks] at e
  split_ifs at e with h; cases e
  refine ⟨Vector.cast (by simpa using h.2.symm) _, (Vector.toList_cast ..).symm, ?_⟩
  simp only [Vector.toList_cast]
  rw [key _ h.1, CBC_Decryption_Encryption (CIPH_K := AES Nk K) (CIPH_K_inv := AES_1 Nk K) (inv := Rfc3394.AES_1_AES _), flatten_segments]

theorem AES_CTR_correct : (AES_CTR Nk).Correct := ENC.correct fun l K M C e => by
  have key (X : Bits) (h) : (CTR_Encryption (AES Nk K) (counterBlocks _ h) (.ofBits 128 X h)).toBits.toList =
      X.mapIdx fun i b => b ^^ (AES Nk K (Nat.repeat increment (i / 128) (zeros 128)))[i % 128]'(Nat.mod_lt _ (by decide)) := by
    have len := (count_rest 128 h).1
    refine List.ext_getElem (by simp at len ⊢; omega) fun i h₁ h₂ => ?_
    have lt : i / 128 < count X.length 128 := by simp at h₂; unfold count ceilDiv; omega
    rw [Vector.getElem_toList, getElem_CTR_Encryption _ _ _ _ _ lt, List.getElem_mapIdx,
      show (counterBlocks _ h)[i / 128] = _ from term_counters increment (zeros 128) _ (i / 128 + 1) (by omega)]
    congr 1
    exact List.getElem_of_eq (toBits_ofBits X h) (by simpa using h₂)
  simp only at e ⊢
  split_ifs at e with h; cases e
  refine ⟨Vector.cast (by simpa using (count_rest 128 h).1.symm) _, (Vector.toList_cast ..).symm, ?_⟩
  rw [dif_yes (by simpa using h), CTR_Decryption_eq, key, Vector.toList_cast, key]
  exact congrArg some (List.ext_getElem (by simp) (by simp))

end

/-- A wrapped key unwraps to the key, and nothing else does. -/
def WRAP.Correct (S : WRAP) : Prop := ∀ K C W, S.wrap K C = some W ↔ S.unwrap K W = some C

private theorem WRAP.correct {S : WRAP} (bits : ∀ K C W, S.wrapBits K C = some W ↔ S.unwrapBits K W = some C)
    (whole_octets : ∀ K C W, S.wrapBits K C = some W → 8 ∣ C.length ∧ 8 ∣ W.length) : S.Correct := fun K C W => by
  have octets {X : Bits} {M} (h : 8 ∣ X.length) (e : (bitsToOctets (whole X)).toList = M) : X = bitsOfBytesMsb M := by
    rw [← e, ← octetsToBits_eq, octetsToBits_bitsToOctets, show 8 * ceilDiv X.length 8 - X.length = 0 by
      unfold ceilDiv; omega]; simp
  simp only [wrap, unwrap, bits_whole, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq]
  constructor <;> rintro ⟨X, e, e'⟩
  · exact ⟨_, octets (whole_octets _ _ _ e).2 e' ▸ (bits ..).1 e, octets_whole rfl⟩
  · exact ⟨_, octets (whole_octets _ _ _ ((bits ..).2 e)).1 e' ▸ (bits ..).2 e, octets_whole rfl⟩

theorem AES_KW_correct (Nk : ℕ) {Nr : ℕ} [Fips197.Combination Nk Nr] : (AES_KW Nk).Correct := by
  have wrap (K) {n} (P : Vector Rfc3394.Block64 n) (h) : (AES_KW Nk).wrapBits K P.flatten =
      some (Rfc3394.wrap (bytesOfBitsMsb K) Rfc3394.defaultIV P h).flatten.toList := by
    have seg (m) (h₁ : P.flatten.toList.length = m * 64) (h₂) : (Rfc3394.wrap (bytesOfBitsMsb K) Rfc3394.defaultIV
        (Sp80038a.segments m 64 P.flatten h₁) h₂).flatten.toList = 
        (Rfc3394.wrap (bytesOfBitsMsb K) Rfc3394.defaultIV P h).flatten.toList := by
      obtain rfl : n = m := by simpa using h₁
      rw [Sp80038a.segments_flatten]
    exact (dif_yes (by simpa using h) ..).trans (congrArg some (seg ..))
  have unwrap (K) {n} (C : Vector Rfc3394.Block64 (n + 1)) (h) : (AES_KW Nk).unwrapBits K C.flatten =
      (Rfc3394.unwrap (bytesOfBitsMsb K) Rfc3394.defaultIV C h).map (·.flatten.toList) := by
    have seg (m) (h₁ : C.flatten.toList.length = (m + 1) * 64) (h₂) : (Rfc3394.unwrap (bytesOfBitsMsb K) Rfc3394.defaultIV
        (Sp80038a.segments (m + 1) 64 C.flatten h₁) h₂).map (·.flatten.toList) =
        (Rfc3394.unwrap (bytesOfBitsMsb K) Rfc3394.defaultIV C h).map (·.flatten.toList) := by
      obtain rfl : n = m := by simpa using h₁
      rw [Sp80038a.segments_flatten]
    exact (dif_yes (by simpa using h) ..).trans (seg ..)
  refine WRAP.correct (fun K C W => ?_) fun K C W e => ?_
  · constructor <;> intro e <;> simp only at e <;> split_ifs at e with h
    · cases e
      rw [unwrap _ _ h.2, (Rfc3394.unwrap_eq_some ..).2 rfl, Option.map_some, Sp80038a.flatten_segments]
    · obtain ⟨P, e', rfl⟩ := Option.map_eq_some_iff.1 e
      rw [wrap _ _ h.2, (Rfc3394.unwrap_eq_some ..).1 e', Sp80038a.flatten_segments]
  · simp only at e; split_ifs at e with h; cases e
    simp only [Vector.length_toList]; omega

/-! ## 3.10.3 -/

variable {n m : ℕ} [NeZero (n - 1)] {draw : ℕ → Option (Vector Bool m)} {h : clog2 (n - 1) ≤ m}

/-- The strings that are not drawn again. -/
def Good (n : ℕ) (B : Vector Bool m) : Prop := natOfBitsMsb B < 2 ^ m / (n - 1) * (n - 1)

/-- The first good string gives the number, unless the generator fails before. -/
theorem randomNumber_of_first {i j : ℕ} (hj : i ≤ j) (before : ∀ k, i ≤ k → k < j → ∃ B, draw k = some B ∧ ¬Good n B) :
    (draw j = none → randomNumber n m draw i h = some none) ∧ ∀ B, draw j = some B → Good n B →
      ∃ d, randomNumber n m draw i h = some (some d) ∧ d.val = 1 + natOfBitsMsb B % (n - 1) := by
  induction hj using Nat.decreasingInduction with
  | self =>
    rw [randomNumber]
    refine ⟨fun e => by simp [e], fun B e g => ?_⟩
    simp only [e, if_yes (show natOfBitsMsb B < _ from g)]
    exact ⟨_, rfl, congrArg _ (congrArg Int.toNat (Int.natCast_mod ..).symm)⟩
  | of_succ k lt ih =>
    obtain ⟨B, e, g⟩ := before k le_rfl lt
    rw [randomNumber]
    simp only [e, if_no (show ¬natOfBitsMsb B < _ from g)]
    exact ih fun k' a => before k' (by omega)

omit draw h in
/-- Each number in the interval comes from the same number `q` of good strings. -/
theorem card_good (d : Interval n) :
    Nat.card {B : Vector Bool m // Good n B ∧ 1 + natOfBitsMsb B % (n - 1) = d} = 2 ^ m / (n - 1) := by
  have pos := NeZero.pos (n - 1)
  have lt (c : Fin (2 ^ m / (n - 1))) : (n - 1) * c + (d - 1) < 2 ^ m / (n - 1) * (n - 1) := by
    have := Nat.mul_le_mul_left (n - 1) (Nat.succ_le_of_lt c.2); have := d.2
    rw [Nat.mul_succ] at *; rw [Nat.mul_comm (_ / _)]; omega
  have val (c) := Sp800186.bitStringToInteger_integerToBitString m _ ((lt c).trans_le (Nat.div_mul_le_self ..))
  let f (c : Fin (2 ^ m / (n - 1))) : {B : Vector Bool m // Good n B ∧ 1 + natOfBitsMsb B % (n - 1) = d} :=
    ⟨_, (val c).trans_lt (lt c), by
      rw [show natOfBitsMsb _ = _ from val c, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]; omega⟩
  rw [← Nat.card_eq_of_bijective f ⟨fun c c' e => ?_, fun ⟨B, g, e⟩ =>
    ⟨⟨natOfBitsMsb B / (n - 1), Nat.div_lt_of_lt_mul (Nat.mul_comm .. ▸ g)⟩, Subtype.ext ?_⟩⟩, Nat.card_fin]
  · have : (n - 1) * c + (d - 1) = (n - 1) * c' + (d - 1) :=
      (val c).symm.trans ((congrArg (natOfBitsMsb ∘ Vector.toList) (congrArg Subtype.val e)).trans (val c'))
    exact Fin.ext (Nat.eq_of_mul_eq_mul_left pos (by omega))
  · refine .trans ?_ (Sp800186.integerToBitString_bitStringToInteger B)
    have := Nat.div_add_mod (natOfBitsMsb B) (n - 1)
    simp only [f, Sp800186.bitStringToInteger]; congr 1; omega

/-- At least half of the strings are good. -/
theorem two_pow_le_two_mul (h : clog2 (n - 1) ≤ m) : 2 ^ m ≤ 2 * (2 ^ m / (n - 1) * (n - 1)) := by
  have le := (le_two_pow_clog2 (n - 1)).trans (Nat.pow_le_pow_right two_pos h)
  have := Nat.mul_le_mul_right (n - 1) (Nat.div_pos le (NeZero.pos _))
  have := Nat.div_add_mod' (2 ^ m) (n - 1); have := Nat.mod_lt (2 ^ m) (NeZero.pos (n - 1))
  omega

end Standards.Sec1
