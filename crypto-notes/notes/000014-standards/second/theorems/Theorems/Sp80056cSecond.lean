import Theorems.Sp800108Second
import Standards.Fips198.Lemmas
import Standards.Rfc5869.Lemmas
import Standards.Sp80056cSecond.Agree

/-! The methods of SP 800-56C as relations, and the two-step method as HKDF. -/
namespace Standards.Sp80056cSecond
open Finset Sp800108Second Rfc5869

/-! ## One step -/

def OneStep.Derives (p : OneStep) (Z : Bytes) (salt : p.aux.Given) (FixedInfo : Bits) {L : ℕ} (X : Vector Bool L) :
    Prop :=
  let reps := iterations (p.aux.H_outputBits L) L
  0 < L ∧ reps < 2 ^ 32 ∧ 32 + 8 * Z.length + FixedInfo.length ≤ p.max_H_inputBits ∧ ∃ K : ℕ → Bits,
    (∀ i ∈ Icc 1 reps, Maps (p.aux.H L salt) (bitsMsb (.ofNat 32 i) ++ bitsOfBytesMsb Z ++ FixedInfo) (K i)) ∧
    Begins X K reps

theorem OneStep.KDM_iff (p : OneStep) (Z salt L FixedInfo X) :
    p.KDM Z salt L FixedInfo = .ok X ↔ p.Derives Z salt FixedInfo X := by
  by_cases hL : L = 0
  · simp [KDM, Derives, hL, throw, throwThe, MonadExceptOf.throw]
  have : NeZero L := ⟨hL⟩
  have := counterMode_iff (p.aux.H L salt) [.counter, .fixed (bits Z ++ FixedInfo)] (X := X) ⟨.bigEndian 32, by decide⟩
  simp only [counterMode, derive_eq_ok, CounterMode, Template.fill, List.flatMap_cons, List.flatMap_nil,
    List.append_nil, ← List.append_assoc, iterations, ← ceilDiv_eq] at this
  have length : ((Binary.bigEndian 32).digits 0 ++ bits Z ++ FixedInfo : Bits).length =
      32 + 8 * Z.length + FixedInfo.length := by simp [bits_eq, Binary.bigEndian]; omega
  simp only [KDM, Derives, hL, ↓reduceDIte, length, iterations, ← ceilDiv_eq, ← digits_bigEndian, ← bits_eq]
  split_ifs with a b
  · simp; omega
  · simp; omega
  · refine .trans ?_ ⟨fun c => ⟨by omega, (this.1 ⟨by exact Nat.le_of_not_lt a, c⟩).1, by omega,
      (this.1 ⟨by exact Nat.le_of_not_lt a, c⟩).2⟩, fun c => (this.2 ⟨c.2.1, c.2.2.2⟩).2⟩
    cases leftmost (h := p.aux.H_outputBits L) L _ <;> simp [throw, throwThe, MonadExceptOf.throw, pure, Except.pure]

/-- A.3: replacing `Z` with `Z || T` is replacing `FixedInfo` with `T || FixedInfo`. -/
theorem OneStep.KDM_hybrid (p : OneStep) (Z T salt L FixedInfo) :
    p.KDM (hybrid Z T) salt L FixedInfo = p.KDM Z salt L (bits T ++ FixedInfo) := by
  simp [KDM, hybrid, bits_eq]

/-- HMAC puts one block before its message. -/
theorem SHA.mostHMAC_eq (f : SHA) : f.mostHMAC = f.most.map (· - 8 * f.block) := by cases f <;> rfl

/-! ## Two steps -/

theorem TwoStep.multiple_iff (p : TwoStep) (Z) {m} (q : Fin m → Request p.mode) (salt h X) :
    p.multiple Z q salt h = .ok X ↔ ∀ i, p.KDM Z (q i) salt = .ok (X i) := by
  simp only [multiple, KDM]
  cases p.extract Z salt with
  | ok K => exact all_eq_ok ..
  | error e => simpa [Except.bind] using ⟨⟨0, by omega⟩⟩

theorem Agree.Distinct (p : TwoStep) {m} (q : Fin m → Request p.mode) (fits : ∀ i, (q i).Fits p.format) : p.Distinct q ↔
    ((List.ofFn fun i => (q i).first p.format).map fun e => p.format.first.fixed e.FixedInfo).Nodup := by
  simp [TwoStep.Distinct, Agree.fixedInfo p _ (fits _), List.map_ofFn, List.nodup_ofFn, Function.Injective, eq_comm]

/-- The precondition of either text gives that of the other. -/
theorem Agree.multiple_both (p : TwoStep) (E : Sp80056c.Extraction) (Z) {m} (q : Fin m → Request p.mode) (salt salt')
    (fits : ∀ i, (q i).Fits p.format)
    (each : ∀ i, (p.KDM Z (q i) salt).toOption = Sp80056c.TwoStep.KDM E p.format.first Z ((q i).first p.format) salt') :
    let A h := (p.multiple Z q salt h).toOption.map fun X => List.ofFn fun i => (X i).toList
    let B h := (Sp80056c.Multiple.KDM E p.format.first Z (List.ofFn fun i => (q i).first p.format) salt' h).map
      Sp80056c.Outputs.toList
    (∀ h, A h = B ⟨by simpa using h.1, (Agree.Distinct p q fits).1 h.2⟩) ∧
      ∀ h, A ⟨by simpa using h.1, (Agree.Distinct p q fits).2 h.2⟩ = B h :=
  ⟨fun _ => Agree.multiple (each := each) .., fun _ => Agree.multiple (each := each) ..⟩

/-- The hash function on bytes. FIPS 198-1 limits the inputs of SHA-3 in HMAC to fewer than `2 ^ block` bits. -/
abbrev SHA.bytes : SHA → Hash
  | SHA1 => Fips180.SHA1.bytes | SHA224 => Fips180.SHA224.bytes | SHA256 => Fips180.SHA256.bytes
  | SHA512_224 => Fips180.SHA512_224.bytes | SHA512_256 => Fips180.SHA512_256.bytes
  | SHA384 => Fips180.SHA384.bytes | SHA512 => Fips180.SHA512.bytes
  | SHA3_224 => .ofBitsLsb 144 28 (2 ^ 141) fun M _ => Fips202.SHA3_224 M
  | SHA3_256 => .ofBitsLsb 136 32 (2 ^ 133) fun M _ => Fips202.SHA3_256 M
  | SHA3_384 => .ofBitsLsb 104 48 (2 ^ 101) fun M _ => Fips202.SHA3_384 M
  | SHA3_512 => .ofBitsLsb 72 64 (2 ^ 69) fun M _ => Fips202.SHA3_512 M

theorem SHA.HMAC_bytes (f : SHA) (K x : Bytes) (h) :
    Maps (f.HMAC (bits K)) (bits x) (bits (Rfc2104.HMAC f.bytes K x h)) := by
  have general (G : Hash) (H : Fips198.HashFunction G.B G.L) (hG : 8 * G.max ≤ 2 ^ G.B)
      (hH : ∀ M h h', (H (bitsOfBytesMsb M) h).toList = bitsOfBytesMsb (G M h')) (h) :
      Maps (PRF.hmac (@H) (bits K)) (bits x) (bits (Rfc2104.HMAC G K x h)) := by
    have := G.sizes
    simp only [bits_eq, maps_iff, PRF.hmac]
    rw [dif_yes (by simp; omega)]
    exact congrArg _ (Fips198.HMAC_eq_Rfc2104 (fun _ _ => by ext; simp) G (@H) hH K x _ _ h)
  have lsb {n : ℕ} (H : Bits → Vector Bool (8 * n)) (M : Bytes) :
      (turned H (bitsOfBytesMsb M)).toList = bitsOfBytesMsb (bytesOfBitsLsb (H (bitsOfBytesLsb M))) := by
    rw [turned, ← turn'_toList, turn'_bitsOfBytesMsb, ← turn'_bitsOfBytesLsb, bitsOfBytesLsb_bytesOfBitsLsb]
  have size : 8 * f.bytes.max ≤ 2 ^ f.bytes.B := by cases f <;> decide
  cases f
  iterate 7 exact general (bytes _) _ size (fun M _ _ => (bitsOfBytesMsb_bytesOfBitsMsb _).symm) h
  iterate 4 exact general (bytes _) _ size (fun M _ _ => lsb _ M) h

/-- HMAC, feedback mode with a counter of one byte, and the order `K(i - 1) || Context || [i]_2`. -/
def hkdf (f : SHA) : TwoStep :=
  ⟨.hmac f, .feedback (some ⟨.bigEndian 8, by decide⟩), {L₂ := .bigEndian 0, order := [.chain, .context, .counter]}⟩

/-- `L` bytes, the empty `IV`, and `info` as the context. -/
def hkdf.request (f : SHA) (info : Bytes) (L : ℕ) (h : 0 < L) : Request (hkdf f).mode :=
  ⟨8 * L, by omega, [], [], bits info⟩

theorem extract_eq_HKDF (f : SHA) (IKM : Bytes) (salt : Salt) (h) :
    ((hkdf f).extract IKM salt).map (·.toList) = .ok (bits (HKDF_Extract f.bytes salt IKM h)) := by
  obtain ⟨v, e, hv⟩ := f.HMAC_bytes salt IKM h
  simp only [TwoStep.extract, hkdf, Extractor.MAC, e, HKDF_Extract, ← hv]; rfl

/-- The default salts differ in length and give the same key. -/
theorem extract_default (f : SHA) (IKM : Bytes) (h) :
    ((hkdf f).extract IKM f.defaultSalt).map (·.toList) = .ok (bits (HKDF_Extract f.bytes (IKM := IKM) (h := h))) := by
  have := f.bytes.sizes
  have e : f.defaultSalt.val = [] ++ .replicate f.bytes.B 0 := by cases f <;> rfl
  rw [extract_eq_HKDF f IKM _ (by simp [e]; omega), HKDF_Extract_default]
  simp only [HKDF_Extract, e]
  rw [Rfc2104.HMAC_append_zeros _ _ _ _ (by simp)]

theorem expand_eq_HKDF (f : SHA) (K_DK : Vector Bool (8 * f.output)) (PRK info : Bytes) (e : K_DK.toList = bits PRK)
    (L : ℕ) (pos hL h) :
    ((hkdf f).expand K_DK (hkdf.request f info L pos)).map (·.toList) = .ok (bits (HKDF_Expand f.bytes PRK info L hL h)) := by
  have size : f.bytes.L = f.output := by cases f <;> rfl
  have := f.bytes.sizes
  have : NeZero f.bytes.L := ⟨by omega⟩
  have : NeZero (8 * f.output) := ⟨by omega⟩
  have n : ceilDiv (8 * L) (8 * f.output) = ceilDiv L f.bytes.L := by
    rw [ceilDiv_eq, ceilDiv_eq, size]; congr 1; push_cast; rw [mul_div_mul_left _ _ (by norm_num)]
  have bound := ceilDiv_le hL.2
  let Ts := T f.bytes PRK info h _ bound
  let K : ℕ → Bits | 0 => [] | i + 1 => if c : i < ceilDiv L f.bytes.L then bits Ts[i] else []
  have octet (i : ℕ) : ((Binary.bigEndian 8).digits i).toList = bits [.ofNat 8 i] := by
    simp [digits_bigEndian, bits_eq, bitsOfBytesMsb]; rfl
  have : feedbackMode (f.HMAC K_DK) [.chain, .fixed (bits info), .counter] (some ⟨.bigEndian 8, by decide⟩) [] (8 * L) =
      .ok (first _ (bits (HKDF_Expand f.bytes PRK info L hL h)) (by simp [bits_eq])) := by
    refine (feedbackMode_iff ..).2 ⟨?_, K, rfl, ?_, ?_⟩ <;> rw [iterations, ← ceilDiv_eq, n]
    · omega
    · intro i hi
      simp only [mem_Icc] at hi
      simp only [e, Template.fill, Sp800108Second.optional, Option.elim, List.flatMap_cons, List.flatMap_nil, List.append_nil, octet]
      match i with
      | 1 =>
        simp only [K, show 0 < ceilDiv L f.bytes.L from hi.2, ↓reduceDIte, Ts, getElem_T_zero]
        convert f.HMAC_bytes PRK (info ++ [0x01]) (by simp; omega) using 1
        simp [bits_eq]
      | i + 2 =>
        simp only [K, show i + 1 < ceilDiv L f.bytes.L from hi.2, show i < ceilDiv L f.bytes.L by omega,
          ↓reduceDIte, Nat.add_one_sub_one]
        rw [getElem_T_succ]
        convert f.HMAC_bytes PRK (Ts[i].toList ++ info ++ [.ofNat 8 (i + 2)]) (by simp; omega) using 1
        simp [bits_eq]
    · have : concat K (ceilDiv L f.bytes.L) = bitsOfBytesMsb Ts.flatten.toList := by
        have len (i) (a : 0 < i) (b : i ≤ ceilDiv L f.bytes.L) : (K i).length = 8 * f.bytes.L := by
          obtain ⟨i, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
          simp [K, bits_eq, show i < _ from b]
        refine List.ext_getElem (by simp [length_concat len]; ring) fun j hj _ => ?_
        rw [length_concat len] at hj
        have := Nat.div_lt_of_lt_mul (mul_comm _ (8 * f.bytes.L) ▸ hj)
        rw [List.getElem_eq_iff, getElem?_concat len hj, List.getElem?_eq_getElem
          (by rw [len _ (Nat.succ_pos _) this]; exact Nat.mod_lt _ (by omega))]
        simp [K, this, bits_eq, getElem_bitsOfBytesMsb, Nat.div_div_eq_div_mul, Nat.mod_mul_right_div_self]
      rw [begins_iff, this, ← bitsOfBytesMsb_take]
      simp [bits_eq, HKDF_Expand, Ts, List.take_of_length_le]
  refine (congrArg (fun r => (Except.mapError Error.expansion r).map (·.toList)) this).trans ?_
  simp [Except.mapError, Except.map, List.take_of_length_le, bits_eq]

/-- With these choices the two-step method is HKDF, wherever HKDF gives an output that is not empty. -/
theorem KDM_eq_HKDF (f : SHA) (IKM info : Bytes) (salt : Salt) (L : ℕ) (pos h hL h') :
    ((hkdf f).KDM IKM (hkdf.request f info L pos) salt).map (·.toList) =
      .ok (bits (HKDF_Expand f.bytes (HKDF_Extract f.bytes salt IKM h) info L hL h')) := by
  have := extract_eq_HKDF f IKM salt h
  rw [TwoStep.KDM]
  cases e : (hkdf f).extract IKM salt <;> simp only [e, Except.map, reduceCtorEq, Except.ok.injEq] at this
  exact expand_eq_HKDF f _ _ info this L pos hL h'

theorem KDM_default_eq_HKDF (f : SHA) (IKM info : Bytes) (L : ℕ) (pos h hL h') :
    ((hkdf f).KDM IKM (hkdf.request f info L pos)).map (·.toList) =
      .ok (bits (HKDF_Expand f.bytes (HKDF_Extract f.bytes (IKM := IKM) (h := h)) info L hL h')) := by
  have := extract_default f IKM h
  rw [TwoStep.KDM]
  cases e : (hkdf f).extract IKM f.defaultSalt <;> simp only [e, Except.map, reduceCtorEq, Except.ok.injEq] at this
  exact (congrArg (fun r => (Except.bind r _).map _) e).trans (expand_eq_HKDF f _ _ info this L pos hL h')

end Standards.Sp80056cSecond
