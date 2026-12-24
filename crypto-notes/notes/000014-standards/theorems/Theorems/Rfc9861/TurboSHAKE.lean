import Standards.Rfc9861.Lemmas
import Theorems.Fips202.Sponge
import Theorems.Fips202.State

/-! RFC 9861, sections 1, 2 and 7. -/
namespace Standards.Rfc9861
open Fips202 (KECCAK_p SPONGE pad10s1)

/-- 1.1. -/
theorem example_notation : ([0xFF, 0xFF] : Bytes).length = 2 ∧ ([0x10] ++ [0xF1] : Bytes) = [0x10, 0xF1] ∧
    zeroBytes 7 = #v[0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00] ∧ zeroBytes 0 = #v[] := by decide

theorem example_slice : let s := [0xA5, 0xC6, 0xD7]
    slice s 0 1 = #v[0xA5] ∧ slice s 1 3 = #v[0xC6, 0xD7] ∧
    (sliceFrom s 0).toList = [0xA5, 0xC6, 0xD7] ∧ (sliceFrom s 2).toList = [0xD7] := by decide

/-! ## 2.1 -/

theorem TurboSHAKE_prefix (r M D hr) {L₁ L₂ : ℕ} (h : L₁ ≤ L₂) :
    TurboSHAKE r M D L₁ hr = first L₁ (TurboSHAKE r M D L₂ hr) := by
  have : NeZero r := ⟨by omega⟩
  ext1 i hi; simp [getElem_TurboSHAKE]

theorem TurboSHAKE128_prefix (M D hD) {L₁ L₂ : ℕ} (h : L₁ ≤ L₂) :
    TurboSHAKE128 M D L₁ hD = first L₁ (TurboSHAKE128 M D L₂ hD) := TurboSHAKE_prefix _ _ _ _ h

theorem TurboSHAKE256_prefix (M D hD) {L₁ L₂ : ℕ} (h : L₁ ≤ L₂) :
    TurboSHAKE256 M D L₁ hD = first L₁ (TurboSHAKE256 M D L₂ hD) := TurboSHAKE_prefix _ _ _ _ h

/-! ## 2.2 -/

/-- The padded input is the least positive multiple of the rate that holds `M || D`. -/
theorem length_pad (r : ℕ) [NeZero r] (M D) : (pad r M D).length = r * (M.length / r + 1) := by
  have hr := NeZero.pos r
  have h := (mod_eq_iff (-(M.length + 1)) r ⟨r - 1 - M.length % r, by omega⟩).2 (by
    have := Nat.div_add_mod M.length r; have := Nat.mod_lt M.length hr
    refine ⟨-(M.length / r + 1 : ℕ), ?_⟩
    push_cast [Nat.cast_sub (show M.length % r ≤ r - 1 by omega), Nat.cast_sub hr]
    have := Int.mul_ediv_add_emod M.length r; linarith)
  have := Nat.div_add_mod M.length r; have := Nat.mod_lt M.length hr
  simp only [pad_eq, h, List.length_append, length_ending, Nat.mul_succ]; omega

/-- The bits of `D` below the highest that is set. -/
def suffix (D : Byte) : Bits := (bitsLsb D).toList.take D.toNat.log2

private theorem bits_append (X Y : Bytes) : bitsOfBytesLsb (X ++ Y) = bitsOfBytesLsb X ++ bitsOfBytesLsb Y :=
  List.flatMap_append

private theorem bits_ending (D : Byte) (hD : IsSeparator D) (k : ℕ) : (suffix D).length ≤ 6 ∧
    bitsOfBytesLsb (ending D k) = suffix D ++ ([1] ++ .replicate (8 * k + 6 - (suffix D).length) 0 ++ [1]) := by
  have key : ∀ D : Byte, IsSeparator D → (suffix D).length ≤ 6 ∧
      bitsOfBytesLsb [D ^^^ 0x80] = suffix D ++ ([1] ++ .replicate (6 - (suffix D).length) 0 ++ [1]) ∧
      bitsOfBytesLsb [D] = suffix D ++ ([1] ++ .replicate (7 - (suffix D).length) 0) := by decide +kernel
  have zeros (k : ℕ) : bitsOfBytesLsb (.replicate k 0) = .replicate (8 * k) 0 := by
    induction k with
    | zero => rfl
    | succ k ih => rw [List.replicate_succ', bits_append, ih, Nat.mul_succ, List.replicate_add]; rfl
  obtain ⟨h, h0, h1⟩ := key D hD
  refine ⟨h, ?_⟩
  cases k with
  | zero => exact h0
  | succ k =>
    rw [ending, ← List.singleton_append, bits_append, bits_append, h1, zeros,
      show bitsOfBytesLsb [0x80] = .replicate 7 0 ++ [1] by decide,
      show 8 * (k + 1) + 6 - (suffix D).length = 7 - (suffix D).length + 8 * k + 7 by omega]
    simp only [List.replicate_add, List.append_assoc]

/-- The padded input is the message, the suffix that `D` encodes, and `pad10*1`. -/
theorem bits_pad (r : ℕ) [NeZero r] (M D) (hD : IsSeparator D) :
    let N := bitsOfBytesLsb M ++ suffix D
    bitsOfBytesLsb (pad r M D) = N ++ pad10s1 (8 * r) N.length := by
  intro N
  obtain ⟨k, hk⟩ : ∃ k, k = -(M.length + 1) mod r := ⟨_, rfl⟩
  obtain ⟨h, e⟩ := bits_ending D hD k
  have : -(N.length : ℤ) - 2 = 8 * -(M.length + 1) + (6 - (suffix D).length) := by
    simp only [N, List.length_append, length_bitsOfBytesLsb]; omega
  have : (-N.length - 2) mod (8 * r) = ⟨8 * k + 6 - (suffix D).length, by omega⟩ := by
    obtain ⟨c, hc⟩ := (mod_eq_iff ..).1 hk.symm
    exact (mod_eq_iff ..).2 ⟨c, by
      rw [this]; push_cast [Nat.cast_sub (show (suffix D).length ≤ 8 * k + 6 by omega)]; linarith⟩
  simp only [pad_eq, ← hk, bits_append, e, pad10s1, this, N, Vector.toList_replicate, List.append_assoc]

/-- The pair `(M, D)` is determined by the padded input. -/
theorem pad_injective (r : ℕ) [NeZero r] {M M' D D'} (hD : IsSeparator D) (hD' : IsSeparator D')
    (h : pad r M D = pad r M' D') : M = M' ∧ D = D' := by
  have e := Fips202.padded_injective (8 * r) ((bits_pad r M D hD).symm.trans (h ▸ bits_pad r M' D' hD'))
  have len := congrArg List.length e
  have := (bits_ending D hD 0).1; have := (bits_ending D' hD' 0).1
  simp only [List.length_append, length_bitsOfBytesLsb] at len
  obtain ⟨h1, h2⟩ := List.append_inj e (by simp only [length_bitsOfBytesLsb]; omega)
  refine ⟨bitsOfBytesLsb_injective h1, ?_⟩
  have := bitsOfBytesLsb_injective ((bits_ending D hD 0).2.trans (h2 ▸ (bits_ending D' hD' 0).2.symm))
  simpa [ending] using this

/-- Why `D` cannot be `00`: two messages would have one padded input. -/
theorem pad_00 : pad 168 [] 0x00 = pad 168 [0x00] 0x00 := by decide +kernel

/-- Why `D` cannot have its highest bit set: as the last byte of a block, it would cancel the last bit of padding. -/
theorem pad_80 : pad 168 (.replicate 167 0x00) 0x81 = .replicate 167 0x00 ++ [0x01] := by decide +kernel

/-- The state as a string of bits. -/
def bits (S : Vector Byte 200) : Vector Bool 1600 := .ofFn fun i => S[i.val / 8].getLsbD (i.val % 8)

private theorem toList_bits (S : Vector Byte 200) : (bits S).toList = bitsOfBytesLsb S := by
  refine List.ext_getElem? fun i => ?_
  rw [getElem?_bitsOfBytesLsb]
  by_cases h : i < 1600
  · simp [bits, h, show i / 8 < 200 by omega]
  · simp [h, show ¬ i / 8 < 200 by omega]

/-- `KP` is KECCAK-p[1600, 12]. -/
theorem bits_KP (S : Vector Byte 200) : bits (KP S) = KECCAK_p 1600 12 (bits S) := by
  rw [← Vector.toList_inj, toList_bits, KP, bitsOfBytesLsb_bytesOfBitsLsb]
  refine congrArg (fun X => (KECCAK_p 1600 12 X).toList) ?_
  rw [← Vector.toList_inj, toList_first, ← toList_bits, List.take_of_length_le (by simp)]

/-- `KP` is the last 12 of the rounds 0 to 23 of KECCAK-f[1600]. -/
theorem KP_last_rounds (S : Vector Byte 200) : bits (KP S) = Fips202.rounds 12 23 (bits S) := by
  rw [bits_KP, Fips202.KECCAK_p_eq]; rfl

theorem bits_injective : Function.Injective bits := fun S T h =>
  Vector.toList_inj.1 (bitsOfBytesLsb_injective (by rw [← toList_bits, h, toList_bits]))

theorem TurboSHAKE_eq_SPONGE (r M D L) (hr : 0 < r ∧ r < 200) (hD : IsSeparator D) : TurboSHAKE r M D L hr =
    bytesOfBitsLsb (SPONGE (KECCAK_p 1600 12) pad10s1 (8 * r) (bitsOfBytesLsb M ++ suffix D) (8 * L)) := by
  have : NeZero r := ⟨by omega⟩
  have state (P : Bytes) : bits (absorb KP r (P.length / r) (zeroBytes 200) P) =
      Fips202.absorb (KECCAK_p 1600 12) (8 * r) (by omega) (bitsOfBytesLsb P) := by
    have cast (m n : ℕ) (e : m = n) (f : Vector Bool 1600 → Fin n → Vector Bool 1600) (S) :
        (List.finRange n).foldl f S = (List.finRange m).foldl (fun S i => f S (i.cast e)) S := by subst e; rfl
    rw [absorb_eq, ← foldl_finRange, Fips202.absorb,
      cast (P.length / r) _ (by rw [length_bitsOfBytesLsb, Nat.mul_div_mul_left _ _ (by omega)]),
      show zeros 1600 = bits (zeroBytes 200) by ext i; simp [bits]]
    refine (List.foldl_hom bits fun S i => ?_).symm
    rw [bits_KP]; refine congrArg _ ?_
    ext j hj
    have := Nat.mul_le_mul_left r i.isLt; have := Nat.mul_div_le P.length r
    simp only [bits, Standards.getElem_xor, getElem_xor, Vector.getElem_ofFn, Vector.getElem_cast, getElem_extend,
      BitVec.getLsbD_xor, Vector.getElem_append]
    congr 1
    split
    · rw [getElem_block, List.getElem_eq_iff, getElem?_bitsOfBytesLsb]
      have : r * i + j / 8 < P.length := by simp only [Nat.mul_succ] at *; omega
      simp [Nat.mul_assoc, Nat.mul_add_div, show j / 8 < r by omega, this]
    · simp [show r ≤ j / 8 by omega]
  have rep (k S) : bits (Nat.repeat KP k S) = Nat.repeat (KECCAK_p 1600 12) k (bits S) := by
    induction k <;> simp_all [Nat.repeat, bits_KP]
  rw [← Vector.toList_inj]
  apply bitsOfBytesLsb_injective
  rw [bitsOfBytesLsb_bytesOfBitsLsb]
  refine List.ext_getElem? fun i => ?_
  rw [getElem?_bitsOfBytesLsb]
  by_cases h : i < 8 * L
  · have := Nat.mod_lt (i / 8) hr.1
    simp only [Vector.getElem?_toList, Vector.getElem?_eq_getElem h,
      Vector.getElem?_eq_getElem (show i / 8 < L by omega), Fips202.getElem_SPONGE, getElem_TurboSHAKE,
      ← bits_pad r M D hD, ← state, ← rep, stream]
    simp [bits, Nat.mod_mul_right_div_self, Nat.div_div_eq_div_mul, show i / 8 % r < 200 by omega]
  · simp [h, show ¬ i / 8 < L by omega]

/-- Table 1 and 7: TurboSHAKE128 is Keccak[r = 1344, c = 256] on 12 rounds. -/
theorem TurboSHAKE128_eq_SPONGE (M D L hD) : TurboSHAKE128 M D L hD =
    bytesOfBitsLsb (SPONGE (KECCAK_p 1600 12) pad10s1 (1600 - 256) (bitsOfBytesLsb M ++ suffix D) (8 * L)) :=
  TurboSHAKE_eq_SPONGE 168 M D L _ hD

/-- Table 1 and 7: TurboSHAKE256 is Keccak[r = 1088, c = 512] on 12 rounds. -/
theorem TurboSHAKE256_eq_SPONGE (M D L hD) : TurboSHAKE256 M D L hD =
    bytesOfBitsLsb (SPONGE (KECCAK_p 1600 12) pad10s1 (1600 - 512) (bitsOfBytesLsb M ++ suffix D) (8 * L)) :=
  TurboSHAKE_eq_SPONGE 136 M D L _ hD

/-- With the default `D`, the functions are SHAKE128 and SHAKE256 on 12 rounds. -/
theorem TurboSHAKE128_default (M L) : TurboSHAKE128 M (L := L) =
    bytesOfBitsLsb (SPONGE (KECCAK_p 1600 12) pad10s1 (1600 - 256) (bitsOfBytesLsb M ++ [1, 1, 1, 1]) (8 * L)) :=
  TurboSHAKE128_eq_SPONGE ..

theorem TurboSHAKE256_default (M L) : TurboSHAKE256 M (L := L) =
    bytesOfBitsLsb (SPONGE (KECCAK_p 1600 12) pad10s1 (1600 - 512) (bitsOfBytesLsb M ++ [1, 1, 1, 1]) (8 * L)) :=
  TurboSHAKE256_eq_SPONGE ..

end Standards.Rfc9861
