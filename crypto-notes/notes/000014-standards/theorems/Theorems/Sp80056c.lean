import Standards.Fips198.Lemmas
import Standards.Rfc5869.Lemmas
import Standards.Sp800185.Lemmas
import Standards.Sp80056c.Lemmas
import Theorems.Sp800108

/-! What SP 800-56C asserts in its tables, notes and appendix, and where the two-step method is HKDF. -/
namespace Standards.Sp80056c
open Sp800108 Rfc5869
set_option exponentiation.threshold 2040

/-! ## Definitions -/

theorem examples_bits : natOfBitsMsb [0, 1, 0, 1] = 5 ∧ bits [0x9D] = [1, 0, 0, 1, 1, 1, 0, 1] ∧
    bits [0b01100101, 0b01000011] = [0, 1, 1, 0, 0, 1, 0, 1, 0, 1, 0, 0, 0, 0, 1, 1] := by decide +kernel

/-! ## One-step key derivation -/

theorem regroup_S : regroup S = Sp800185.ascii "KDF" := by decide

theorem default_salt_bits :
    bits (KMAC.default_salt .KMAC128) = zeros 1312 ∧ bits (KMAC.default_salt .KMAC256) = zeros 1056 := by decide +kernel

/-- The limit on the salt in bytes, as in `Option3`, in bits, as in the text, and as the limit on keys of KMAC. -/
theorem salt_bits (salt : Bytes) : (salt.length ≤ 2 ^ 2037 - 1 ↔ (bits salt).length ≤ 2 ^ 2040 - 8) ∧
    (salt.length ≤ 2 ^ 2037 - 1 ↔ (bits salt).length < 2 ^ 2040) := by
  simp; omega

theorem blocks_SHA3 : SHA3_224.B = Fips202.SHA3_224.B ∧ SHA3_256.B = Fips202.SHA3_256.B ∧
    SHA3_384.B = Fips202.SHA3_384.B ∧ SHA3_512.B = Fips202.SHA3_512.B := by decide

/-- The bounds on `max_H_inputBits` for HMAC are those of FIPS 198-1. -/
theorem bounds_HMAC :
    (∀ hash ∈ [SHA_1, SHA_224, SHA_256], (HMAC_hash hash).max - 1 = 2 ^ 64 - 513) ∧
    ∀ hash ∈ [SHA_512_224, SHA_512_256, SHA_384, SHA_512], (HMAC_hash hash).max - 1 = 2 ^ 128 - 1025 := by
  simp [SHA_1, SHA_224, SHA_256, SHA_512_224, SHA_512_256, SHA_384, SHA_512]

/-- A salt of 4 bytes less than a block is encoded in two blocks, and one of 5 bytes less in one. -/
theorem encoded_salt (K : Bits) (h : K.length < 2 ^ 2040) :
    (K.length = 8 * 164 → (Sp800185.bytepad (Sp800185.encode_string K h) 168).length = 8 * (2 * 168)) ∧
    (K.length = 8 * 163 → (Sp800185.bytepad (Sp800185.encode_string K h) 168).length = 8 * 168) ∧
    (K.length = 8 * 132 → (Sp800185.bytepad (Sp800185.encode_string K h) 136).length = 8 * (2 * 136)) ∧
    (K.length = 8 * 131 → (Sp800185.bytepad (Sp800185.encode_string K h) 136).length = 8 * 136) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> intro e <;>
    simp [Sp800185.bytepad_eq, Sp800185.encode_string, Sp800185.left_encode_eq, Sp800185.digits, e] <;> decide

variable {L : Nat}

/-- To replace `Z` with `Z || T` is to replace `FixedInfo` with `T || FixedInfo`. -/
theorem OneStep.KDM_hybrid (A : Auxiliary L) (Z T : Bytes) (FixedInfo : Bits) :
    KDM A (hybrid Z T) FixedInfo = KDM A Z (bits T ++ FixedInfo) := by
  refine Option.map_injective (fun _ _ => Vector.toList_inj.1) ?_
  simp only [KDM_eq, K, hybrid, bitsOfBytesMsb_append, List.append_assoc, List.length_append, length_bitsOfBytesMsb,
    Nat.mul_add, Nat.add_assoc]

/-- On whole bytes, Option 3 is KMAC as SP 800-185 applies it to bytes. -/
theorem Option3_H (v : Variant) (n max : Nat) (salt default_salt x : Bytes)
    (h : default_salt ≠ [] ∧ (effective default_salt salt).length ≤ 2 ^ 2037 - 1 ∧ 8 * n < 2 ^ 2040) (allowed hx h') :
    ((Option3 (L := L) v (8 * n) max salt default_salt h allowed).H (bits x) hx).toList = bits (bytesOfBitsLsb
      (v.KMAC (bitsOfBytesLsb (effective default_salt salt)) (bitsOfBytesLsb x) (8 * n) (Sp800185.ascii "KDF") h')) := by
  simp only [Option3, regrouped_bits, regroup_bits, regroup_S]

/-- Option 2 is the counter mode of SP 800-108 under the salt. -/
theorem OneStep.KDM_eq_CounterMode (hash : ApprovedHash) (max : Nat) (salt default_salt : Bytes)
    (h : default_salt ≠ [] ∧ 8 * (effective default_salt salt).length < 2 ^ hash.B ∧ max < 2 ^ hash.B - 8 * hash.B)
    (Z : Bytes) (FixedInfo : Bits) (pos : 0 < L)
    (fits : 32 + 8 * Z.length + FixedInfo.length ≤ max) (hK h') :
    KDM (Option2 hash max salt default_salt h) Z FixedInfo =
      CounterMode.KDF (HMAC_hash hash) {fields := [.value, .counter, .Label, .Context]} {r := 32}
        ⟨bits (effective default_salt salt), hK⟩ ⟨bits Z, FixedInfo, []⟩ L h' := by
  refine Option.map_injective (fun _ _ => Vector.toList_inj.1) ?_
  rw [KDM_eq, CounterMode.KDF_eq]
  by_cases hL : L ≤ (2 ^ 32 - 1) * (8 * hash.L)
  · rw [dif_yes ⟨pos, hL, fits⟩, if_yes hL]
    refine congrArg (fun f => some (List.take L (List.flatMap f _))) (funext fun i => ?_)
    exact congrArg Vector.toList (PRF_congr (HMAC_hash hash) _ (by simp [Order.input, Field.data, Counter.binary])
      (by simp; omega))
  · rw [dif_no fun h => hL h.2.1, if_no hL]

/-! ## Two-step key derivation -/

theorem MAC_HMAC_isSome (hash : ApprovedHash) (salt Z) :
    ((Extraction.HMAC hash).MAC salt Z).isSome ↔ 8 * hash.B + 8 * Z.length < 2 ^ hash.B := by
  dsimp only; split <;> simp <;> omega

/-- `KDK` is a whole output of the hash function. -/
theorem length_KDK (hash : ApprovedHash) (salt Z) :
    ∀ KDK ∈ (Extraction.HMAC hash).MAC salt Z, KDK.1.length = 8 * hash.L := by
  dsimp only; split <;> rintro _ ⟨⟩; simp

/-- The PRF takes every input that the expansion gives it. -/
def Expansion.Fits (PRF : Family) (o : Order) : {mode : Mode} → Expansion mode → Prop
  | .counter c, e => c.r + (o.fixed e.FixedInfo).length < PRF.max
  | .feedback c, e => e.IV.length + optionalLength c + (o.fixed e.FixedInfo).length < PRF.max ∧
      (e.L > PRF.h → PRF.h + optionalLength c + (o.fixed e.FixedInfo).length < PRF.max)
  | .doublePipeline c, e => PRF.h + optionalLength c + (o.fixed e.FixedInfo).length < PRF.max

/-- Footnote 13: the greatest `n`. -/
def Mode.most : Mode → Nat
  | .counter c => 2 ^ c.r - 1
  | _ => 2 ^ 32 - 1

theorem KDF_isSome (PRF : Family) (o KDK) {mode} (e : Expansion mode) :
    (KDF PRF o KDK e).isSome ↔ e.Fits PRF o ∧ ceilDiv e.L PRF.h ≤ mode.most := by
  have := ceilDiv_le_iff (m := e.L) (n := PRF.h) (k := 1)
  cases mode <;> simp only [KDF, Expansion.Fits, Mode.most, CounterMode.KDF, FeedbackMode.KDF, DoublePipelineMode.KDF] <;>
    split <;> (try split) <;> simp at * <;> omega

/-- CMAC has no limit on its input, and the output does not depend on the one that is set. -/
theorem KDF_CMAC_max {w b} [Sp80038b.BlockSize b] (CIPH : Vector Bool w → Vector Bool b → Vector Bool b) {max max'}
    (o KDK) {mode} (e : Expansion mode) (h : e.Fits (CMAC CIPH max) o) (h' : e.Fits (CMAC CIPH max') o) :
    KDF (CMAC CIPH max) o KDK e = KDF (CMAC CIPH max') o KDK e := by
  have one := ceilDiv_le_iff (m := e.L) (n := b) (k := 1)
  refine Option.map_injective (fun _ _ => Vector.toList_inj.1) ?_
  cases mode <;> simp only [Expansion.Fits] at h h'
  · rw [KDF, KDF, dif_yes h, dif_yes h', CounterMode.KDF_eq, CounterMode.KDF_eq]
  · have K (c i h h') : FeedbackMode.K (CMAC CIPH max) o KDK e.FixedInfo c e.IV i h =
        FeedbackMode.K (CMAC CIPH max') o KDK e.FixedInfo c e.IV i h' := by
      induction i with
      | zero => rfl
      | succ i ih => exact congrArg (fun K => (Sp80038b.CMAC _ (o.input K _ _) b).toList) (ih ..)
    rw [KDF, KDF, dif_yes ⟨h.1, by dsimp only; omega⟩, dif_yes ⟨h'.1, by dsimp only; omega⟩,
      FeedbackMode.KDF_eq, FeedbackMode.KDF_eq]
    congr 4; funext; exact K ..
  · have A (c i h h') : (DoublePipelineMode.A (CMAC CIPH max) o KDK e.FixedInfo c h i).1 =
        (DoublePipelineMode.A (CMAC CIPH max') o KDK e.FixedInfo c h' i).1 := by
      induction i with
      | zero => rfl
      | succ i ih => exact congrArg (fun A => (Sp80038b.CMAC _ A b).toList) ih
    rw [KDF, KDF, dif_yes h, dif_yes h', DoublePipelineMode.KDF_eq, DoublePipelineMode.KDF_eq]
    simp only [DoublePipelineMode.K, A _ _ h h']

/-- Every expansion fits below some limit. -/
theorem exists_max {w b} [Sp80038b.BlockSize b] (CIPH : Vector Bool w → Vector Bool b → Vector Bool b) (o) {mode}
    (e : Expansion mode) : ∃ max, e.Fits (CMAC CIPH max) o := by
  cases mode with
  | feedback c => exact ⟨e.IV.length + b + optionalLength c + (o.fixed e.FixedInfo).length + 1, by
      simp only [Expansion.Fits]; omega⟩
  | counter c => exact ⟨c.r + (o.fixed e.FixedInfo).length + 1, Nat.lt_succ_self _⟩
  | doublePipeline c => exact ⟨b + optionalLength c + (o.fixed e.FixedInfo).length + 1, Nat.lt_succ_self _⟩

/-- The outputs are those of 5.1, and there are none if one expansion fails. -/
theorem Multiple.KDM_eq (E : Extraction) (o : Order) {mode : Mode} (Z : Bytes) (es : List (Expansion mode)) (salt h) :
    (KDM E o Z es salt h).map Outputs.toList = es.mapM fun e => (TwoStep.KDM E o Z e salt).map (·.toList) := by
  unfold KDM TwoStep.KDM
  cases E.MAC salt Z with
  | none => match es, h with | _ :: _, _ => simp
  | some KDK => exact for_eq ..

/-! ## HKDF -/

/-- `G` is `hash` on whole bytes. -/
structure OnBytes (hash : ApprovedHash) (G : Hash) : Prop where
  B : hash.B = G.B
  L : hash.L = G.L
  max : 8 * G.max ≤ 2 ^ G.B
  eq : ∀ M h h', (hash.hash (bits M) h).toList = bits (G M h')

theorem onBytes_SHA2 : OnBytes SHA_1 Fips180.SHA1.bytes ∧ OnBytes SHA_224 Fips180.SHA224.bytes ∧
    OnBytes SHA_256 Fips180.SHA256.bytes ∧ OnBytes SHA_512_224 Fips180.SHA512_224.bytes ∧
    OnBytes SHA_512_256 Fips180.SHA512_256.bytes ∧ OnBytes SHA_384 Fips180.SHA384.bytes ∧
    OnBytes SHA_512 Fips180.SHA512.bytes := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    exact ⟨rfl, rfl, by decide, fun _ _ _ => (bitsOfBytesMsb_bytesOfBitsMsb _).symm⟩

theorem onBytes_SHA3 (max : Nat) (h : 172 < max ∧ max ≤ 2 ^ 69) :
    OnBytes SHA3_224 (.ofBitsLsb 144 28 max (fun M _ => Fips202.SHA3_224 M) (by omega)) ∧
    OnBytes SHA3_256 (.ofBitsLsb 136 32 max (fun M _ => Fips202.SHA3_256 M) (by omega)) ∧
    OnBytes SHA3_384 (.ofBitsLsb 104 48 max (fun M _ => Fips202.SHA3_384 M) (by omega)) ∧
    OnBytes SHA3_512 (.ofBitsLsb 72 64 max (fun M _ => Fips202.SHA3_512 M) (by omega)) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> exact ⟨rfl, rfl, by dsimp only; omega, fun _ _ _ => regrouped_bits _ _⟩

variable {hash : ApprovedHash} {G : Hash} (on : OnBytes hash G)
include on

private theorem HMAC_bits {K text : Bytes} {K' text' : Bits} (eK : K' = bits K) (e : text' = bits text) (hK h h') :
    ((HMAC_hash hash).PRF ⟨K', hK⟩ text' h).toList = bits (Rfc2104.HMAC G K text h') := by
  subst eK e
  obtain ⟨B, L, limit, f, sizes⟩ := hash
  obtain ⟨rfl, rfl, -, eq⟩ : B = G.B ∧ L = G.L ∧ _ ∧ ∀ M h h', (f (bits M) h).toList = bits (G M h') :=
    ⟨on.B, on.L, on.max, on.eq⟩
  exact Fips198.HMAC_eq_Rfc2104 (fun _ _ => by ext; simp) G _ (fun _ _ _ => eq ..) ..

variable (o : Order) (D : Fixed) (info : Bytes) (after : ∀ value i, o.input value i D = value ++ bits info ++ i)
include after

private theorem K_eq_T {PRK : Bytes} {KDK : Bits} (e : KDK = bits PRK) (hK h') {n : Nat} (hn) (i : Nat) (hi : i < n) (h) :
    FeedbackMode.K (HMAC_hash hash) o ⟨KDK, hK⟩ D (some {r := 8}) [] (i + 1) h = bits (T G PRK info h' n hn)[i] := by
  have octet (j : Nat) : (optional (some {r := 8}) j).toList = bits [.ofNat 8 j] := (List.append_nil _).symm
  induction i with
  | zero =>
    rw [getElem_T_zero]
    exact HMAC_bits on e (by rw [after, octet]; exact (bitsOfBytesMsb_append ..).symm) ..
  | succ i ih =>
    rw [getElem_T_succ, FeedbackMode.K_succ (h₁ := by omega)]
    · exact HMAC_bits on e (by rw [after, octet, ih (by omega)]; simp) ..
    · simpa [ih (by omega), on.L] using h.2 (by omega)

/-- With HMAC, feedback mode, an empty IV and a counter of 8 bits after the fixed data, the two-step method gives
the first `L` bits of HKDF, wherever HKDF is defined. -/
theorem TwoStep.KDM_eq_HKDF (salt : (Extraction.HMAC hash).Salt) (Z : Bytes) (L n : Nat) (pos : 0 < L) (hL : L ≤ 8 * n)
    (h₁ h₂ h₃) : (KDM (.HMAC hash) o Z (mode := .feedback (some {r := 8})) ⟨L, [], D, pos⟩ salt).map (·.toList) =
      some ((bits (HKDF_Expand G (HKDF_Extract G salt Z h₁) info n h₂ h₃)).take L) := by
  have := on.max; have := on.B; have := on.L; have := G.sizes
  have : NeZero G.L := ⟨by omega⟩
  have fixed : (o.fixed D).length = 8 * info.length := by simp [Order.fixed, after]
  have hZ : 8 * Z.length < 2 ^ hash.B - 8 * hash.B := by rw [on.B]; omega
  have hD (n) : FeedbackMode.Fits (HMAC_hash hash) o (some {r := 8}) D [] n := by
    simp only [FeedbackMode.Fits, on.B]; simp [optionalLength]; omega
  simp only [KDM, dif_yes hZ, Option.bind_eq_bind, Option.bind_some, KDF, dif_yes (hD _)]
  rw [FeedbackMode.KDF_eq, if_yes (by dsimp only; omega),
    flatMap_finRange _ fun i => FeedbackMode.K _ o _ D _ [] (i + 1) (hD _)]
  have : NeZero (8 * hash.L) := ⟨by omega⟩
  have le := le_ceilDiv_mul n G.L
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (show ceilDiv L (8 * hash.L) ≤ ceilDiv n G.L from
    ceilDiv_le (by rw [on.L, Nat.mul_left_comm]; omega))
  have all := fun i hi => K_eq_T on o D info after (HMAC_bits on rfl rfl (by simp [salt.2.2]) (by simpa) h₁)
    (by have := hash.room; simp; omega) h₃ (ceilDiv_le h₂.2) i hi (hD _)
  simp only [HKDF_Expand, toList_first, bits, bitsOfBytesMsb_take, List.take_take, Nat.min_eq_left hL]
  rw [show bitsOfBytesMsb (T G _ info h₃ _ (ceilDiv_le h₂.2)).flatten.toList = (List.range (ceilDiv n G.L)).flatMap _ from ?_,
    hk, List.range_add, List.flatMap_append, List.take_append_of_le_length]
  · rw [← flatMap_finRange, ← FeedbackMode.toList_for (h := hD _), Vector.length_toList, Nat.mul_comm]; exact le_ceilDiv_mul ..
  · rw [show ∀ {a b} (X : Vector (Vector Byte a) b), X.flatten.toList = X.toList.flatMap (·.toList) by
      intro _ _ ⟨⟨X⟩, _⟩; simp [Vector.flatten, List.flatMap_def, Function.comp_def]; rfl,
      bitsOfBytesMsb, List.flatMap_assoc, List.flatMap_def, List.flatMap_def]
    exact congrArg _ (List.ext_getElem (by simp) fun i hi _ => by
      simp only [List.getElem_map, List.getElem_range, Vector.getElem_toList]; exact (all i _).symm)

omit after in
/-- The default salt gives the key that HKDF extracts with an empty salt or with none. -/
theorem default_salt_HKDF (Z : Bytes) (h h' h'') :
    HKDF_Extract G (Extraction.HMAC hash).default_salt Z h = HKDF_Extract G [] Z h' ∧
    HKDF_Extract G (Extraction.HMAC hash).default_salt Z h = HKDF_Extract G (IKM := Z) (h := h'') := by
  have := Rfc2104.HMAC_append_zeros G [] Z hash.B (by simp [on.B]) h'
  exact ⟨this, this.trans (HKDF_Extract_default ..).symm⟩

omit on after in
/-- The premises hold for SHA-256, with `info` as `Context`. -/
theorem TwoStep.KDM_eq_HKDF_SHA256 (salt : (Extraction.HMAC SHA_256).Salt) (Z : Bytes) (n : Nat) (hn : 0 < n ∧ n ≤ 255 * 32)
    (h : 64 + Z.length < 2 ^ 61 ∧ 97 + info.length < 2 ^ 61) :
    (KDM (.HMAC SHA_256) {fields := [.value, .Context, .counter]} Z (mode := .feedback (some {r := 8}))
      ⟨8 * n, [], ⟨[], bits info, []⟩, by omega⟩ salt).map (·.toList) =
      some (bits (HKDF_Expand Fips180.SHA256.bytes (HKDF_Extract Fips180.SHA256.bytes salt Z
        (by have : 8 * salt.1.length < 2 ^ 64 := salt.2.2; bound)) info n)) := by
  rw [KDM_eq_HKDF onBytes_SHA2.2.2.1 (n := n) (info := info) (after := by simp [Order.input, Field.data]) (hL := Nat.le_refl _),
    List.take_of_length_le (by simp)]

omit on after in
/-- Test case 1 of RFC 5869, evaluated by the kernel through the twin of SHA-256. -/
theorem TwoStep.KDM_case1 : (KDM (.HMAC SHA_256) {fields := [.value, .Context, .counter]} (.replicate 22 0x0b)
      (mode := .feedback (some {r := 8})) ⟨8 * 42, [], ⟨[], bits (bytesBE (n := 10) 0xf0f1f2f3f4f5f6f7f8f9), []⟩, by omega⟩
      ⟨bytesBE (n := 13) 0x000102030405060708090a0b0c, by decide +kernel⟩).map (·.toList) = some (bits (bytesBE (n := 42)
        0x3cb25f25faacd57a90434f64d0362f2a2d2d0a90cf1a5a4c5db02d56ecc4c5bf34007208d5b887185865)) := by
  rw [KDM_eq_HKDF (G := Fips180.Fast.SHA256.bytes) (Fips180.Fast.SHA256.bytes_eq ▸ onBytes_SHA2.2.2.1) (n := 42)
    (info := bytesBE (n := 10) 0xf0f1f2f3f4f5f6f7f8f9) (after := by simp [Order.input, Field.data]) (hL := Nat.le_refl _)
    (h₁ := by decide +kernel) (h₂ := by simp [Fips180.Fast.SHA256.bytes]) (h₃ := by simp [Fips180.Fast.SHA256.bytes])]
  decide +kernel

omit on after in
/-- The printed order of SP 800-108 does not put the counter last. -/
theorem printed_not_after : ¬∀ value i, printed.input value i D = value ++ bits info ++ i := fun h => by
  have h₀ := h [] [false]; have h₁ := h [] [true]
  rw [input_printed] at h₀ h₁
  cases e : bits info <;> simp_all

omit on after in
/-- Unlike HKDF, the method gives more than 255 blocks. -/
theorem TwoStep.KDM_isSome_feedback (c salt Z) (e : Expansion (.feedback c)) : (KDM (.HMAC hash) o Z e salt).isSome ↔
    8 * hash.B + 8 * Z.length < 2 ^ hash.B ∧ e.L ≤ (2 ^ 32 - 1) * (8 * hash.L) ∧ e.Fits (HMAC_hash hash) o := by
  rw [← MAC_HMAC_isSome hash salt, KDM]
  cases (Extraction.HMAC hash).MAC salt Z with
  | none => simp
  | some KDK => exact (KDF_isSome (HMAC_hash hash) o KDK e).trans (by rw [@ceilDiv_le_iff _ _ _ (_), and_comm]; simp [Mode.most])

end Standards.Sp80056c
