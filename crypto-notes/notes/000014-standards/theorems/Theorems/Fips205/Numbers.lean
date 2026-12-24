import Mathlib.Analysis.SpecialFunctions.Log.Base
import Standards.Fips205.Lemmas
import Theorems.Basic

/-! FIPS 205: integers, digits and the parameters. -/
namespace Standards.Fips205

/-- The shifts and the examples of 2.3. -/
theorem symbols : (∀ a b : ℕ, a >>> b = a / 2 ^ b ∧ a <<< b = a * 2 ^ b) ∧
    ceilDiv 5 1 = 5 ∧ ceilDiv 53 10 = 6 ∧ 53 / 10 = 5 ∧ (23 mod 7).val = 2 ∧ 3 * 5 = 15 ∧ 2 ^ 5 = 32 ∧ Nat.log2 16 = 4 ∧ 0x73 >>> 4 = 7 ∧
    0x73 <<< 4 = 0x730 ∧ 115 ^^^ 1 = 114 :=
  ⟨fun _ _ => ⟨Nat.shiftRight_eq_div_pow .., Nat.shiftLeft_eq ..⟩, by decide⟩

theorem Trunc_eq_slice {s : ℕ} (X : 𝔹 s) (ℓ : ℕ) (pre : ℓ ≤ s) : Trunc ℓ X = slice X 0 ℓ := by
  ext1; simp

theorem toInt_eq_sum {n : ℕ} (X : 𝔹 n) : toInt X = ∑ i : Fin n, X[i].toNat * 256 ^ (n - 1 - i) := by
  obtain ⟨⟨X⟩, rfl⟩ := X
  rw [toInt_eq, natOfBytesBE_eq]; rfl

/-- Digit `j` is the `j`-th string of `b` bits, read with the most significant bit first. -/
theorem base_2b_eq_bits {ℓ : ℕ} (X : 𝔹 ℓ) (b out_len pre) (j : ℕ) (hj : j < out_len) :
    (base_2b X b out_len pre)[j].val = natOfBitsMsb (((bitsOfBytesMsb X).drop (j * b)).take b) := by
  have : (j + 1) * b ≤ 8 * ℓ := by
    have := le_ceilDiv_mul (out_len * b) 8; have := Nat.mul_le_mul_right b hj; rw [Nat.succ_eq_add_one] at this; omega
  rw [Nat.add_one_mul] at this
  refine Nat.eq_of_testBit_eq fun i => ?_
  rw [getElem_base_2b, Nat.add_one_mul j, toInt_eq, ← natOfBitsMsb_bitsOfBytesMsb, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight,
    natOfBitsMsb, natOfBitsMsb, testBit_natOfBitsLsb, testBit_natOfBitsLsb]
  by_cases hi : i < b
  · rw [List.getElem?_reverse (by simp; omega), List.getElem?_reverse (by simp; omega), List.getElem?_take_of_lt
      (by simp; omega), List.getElem?_drop]
    simp only [hi, decide_true, Bool.true_and]
    congr 2; simp; omega
  · rw [List.getElem?_eq_none (l := List.reverse (List.take ..)) (by simp; omega)]; simp [hi]

/-- Algorithm 4 with `total` in a word of `W` bits, as `(in, bits, total)` after step 9 and as the list of results. -/
def Word.while {W : ℕ} (X : Bytes) (b «in» bits : ℕ) (total : BitVec W) : ℕ × ℕ × BitVec W :=
  if bits < b then Word.while X b («in» + 1) (bits + 8) (total <<< 8 + ((X.drop «in»).headD 0).setWidth W)
  else («in», bits, total)
termination_by b - bits

def Word.for {W : ℕ} (X : Bytes) (b «in» bits : ℕ) (total : BitVec W) : ℕ → List ℕ
  | 0 => []
  | left + 1 =>
    let («in», bits, total) := Word.while X b «in» bits total
    (total >>> (bits - b)).toNat % 2 ^ b :: Word.for X b «in» (bits - b) total left

/-- A word of `b + 7` bits is enough for `total`. -/
theorem base_2b_width {ℓ W : ℕ} (X : 𝔹 ℓ) (b out_len pre) (wide : b + 7 ≤ W) :
    (base_2b X b out_len pre).toList.map Fin.val = Word.for X b 0 0 (0 : BitVec W) out_len := by
  have inner (i bits total pre) (h : bits ≤ b + 7) : let s := (base_2b.while X b i bits total pre).1
      Word.while X b i bits (.ofNat W total) = (s.1, s.2.1, .ofNat W s.2.2) ∧ s.2.1 ≤ b + 7 := by
    fun_induction base_2b.while X b i bits total pre with
    | case1 i bits total pre more total' s post eq ih =>
      rw [Word.while, if_yes more, show _ + _ = BitVec.ofNat W total' from BitVec.eq_of_toNat_eq (by
        simp [total', show i < ℓ by omega, Nat.shiftLeft_eq])]
      simpa [eq] using ih (by omega)
    | case2 i bits total pre more => exact ⟨by rw [Word.while, if_no more], h⟩
  suffices ∀ out i bits total baseb pre, bits ≤ 7 → (base_2b.for X b out i bits total baseb pre).toList.map Fin.val =
      (baseb.toList.map Fin.val).take out ++ Word.for X b i bits (.ofNat W total) (out_len - out) by
    simpa [base_2b] using this 0 0 0 0 0 _ (by omega)
  intro out i bits total baseb pre h
  fun_induction base_2b.for X b out i bits total baseb pre with
  | case1 out i bits total baseb pre more _ _ i' bits' total' post eq bits'' baseb' ih =>
    have := inner i bits total (by omega) (by omega)
    simp only [eq] at this
    rw [ih (by omega), show out_len - out = out_len - (out + 1) + 1 by omega, Word.for, this.1,
      List.take_succ_eq_append_getElem (by simpa), List.append_assoc]
    congr 1
    · simp [baseb', Vector.toList_set, List.map_set, List.take_set_of_le]
    · simp only [baseb', List.getElem_map, Vector.getElem_toList, Vector.getElem_set_self, val_mod,
        List.singleton_append]
      congr 1
      norm_cast
      refine Nat.eq_of_testBit_eq fun j => ?_
      simp only [Int.toNat_natCast, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.testBit_mod_two_pow,
        Nat.testBit_shiftRight]
      by_cases hj : j < b <;> simp [hj, bits'']; omega
  | case2 => rw [List.take_of_length_le (by simp; omega), Nat.sub_eq_zero_of_le (by omega), Word.for, List.append_nil]

/-- A word of `b + 6` bits is not enough. -/
theorem narrow_word :
    Word.for [0xff, 0xff] 3 0 0 (0 : BitVec 9) 3 ≠ (base_2b #v[0xff, 0xff] 3 3 (by decide)).toList.map Fin.val := by
  rw [base_2b_width (W := 10) _ _ _ _ le_rfl]; decide +kernel

/-- Algorithm 1 computes Equation 5.3, for all `n` and all positive `lg_w`. -/
theorem gen_len₂_eq_log (n b : ℕ) [NeZero b] (pre) :
    gen_len₂ n b pre = (ceilDiv (8 * n) b * (2 ^ b - 1)).log2 / b + 1 := by
  have loop (w x l c pre) (e : c = w ^ l) (hl : l ≤ Nat.log w x + 1) (pos : 0 < l) :
      gen_len₂.while w x l c pre = Nat.log w x + 1 := by
    fun_induction gen_len₂.while w x l c pre with
    | case1 l c pre h ih =>
      exact ih (by rw [e, pow_succ]) (Nat.succ_le_succ (Nat.le_log_of_pow_le pre.1 (e ▸ h))) (by omega)
    | case2 l c pre h => have := Nat.log_lt_of_lt_pow' (by omega) (e ▸ Nat.lt_of_not_le h); omega
  rw [gen_len₂, loop _ _ _ _ _ (pow_one _).symm (by omega) (by omega), Nat.log2_eq_log_two, Nat.log_pow_left,
    ceilDiv, Nat.add_sub_assoc pre]

section
variable [P : Parameters]

theorem gen_len₂_eq : gen_len₂ n lg_w (Nat.pos_of_neZero _) = len₂ := gen_len₂_eq_log ..

theorem len₁_eq : len₁ = ⌈(8 * n / lg_w : ℚ)⌉₊ := by simpa [len₁] using ceilDiv_eq (8 * n) lg_w

theorem len₂_eq : len₂ = ⌊Real.logb 2 (len₁ * (w - 1)) / lg_w⌋₊ + 1 := by
  have := Real.natFloor_logb_natCast 2 (len₁ * (w - 1))
  rw [Nat.cast_mul, Nat.cast_pred (Nat.two_pow_pos _), Nat.cast_ofNat] at this
  rw [Nat.floor_div_natCast, this, len₂, Nat.log2_eq_log_two]

theorem len_of_lg_w_eq_four (e : lg_w = 4) : w = 16 ∧ len₁ = 2 * n ∧ len₂ = 3 ∧ len = 2 * n + 3 := by
  have hn := P.range.1
  have e₁ : len₁ = 2 * n := by have := sizes.1; rw [e] at this; omega
  have e₂ : len₂ = 3 := by
    rw [len₂, e₁, w, e]; simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
    rcases hn with h | h | h <;> rw [h] <;> decide
  exact ⟨by rw [w, e], e₁, e₂, by rw [len, e₁, e₂]⟩

/-- The digest has the `h + k * a` bits that are used, and less than a byte more in each of its parts. -/
theorem m_bounds : h + k * a ≤ 8 * m ∧ 8 * m ≤ h + k * a + 21 := by
  have := Nat.div_le_self h d
  simp only [m, h', ceilDiv]; omega

end

/-- Table 2: `h′`, `m`, the category and the lengths of a public key and a signature, and `len₂ = 3` (3.1). -/
theorem table2 : ∀ x ∈ [
      (SLH_DSA_SHA2_128s, 9, 30, 1, 32, 7856), (SLH_DSA_SHAKE_128s, 9, 30, 1, 32, 7856),
      (SLH_DSA_SHA2_128f, 3, 34, 1, 32, 17088), (SLH_DSA_SHAKE_128f, 3, 34, 1, 32, 17088),
      (SLH_DSA_SHA2_192s, 9, 39, 3, 48, 16224), (SLH_DSA_SHAKE_192s, 9, 39, 3, 48, 16224),
      (SLH_DSA_SHA2_192f, 3, 42, 3, 48, 35664), (SLH_DSA_SHAKE_192f, 3, 42, 3, 48, 35664),
      (SLH_DSA_SHA2_256s, 8, 47, 5, 64, 29792), (SLH_DSA_SHAKE_256s, 8, 47, 5, 64, 29792),
      (SLH_DSA_SHA2_256f, 4, 49, 5, 64, 49856), (SLH_DSA_SHAKE_256f, 4, 49, 5, 64, 49856)],
    let _ := x.1
    ∀ (PK : PublicKey) (SIG : Signature),
      (h', m, category, PK.bytes.toList.length, SIG.toList.length) = x.2 ∧ len₂ = 3 := by
  simp only [List.forall_mem_cons, Vector.length_toList]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by simp⟩ <;> exact fun _ _ => by decide

/-- The values in footnotes 3, 4 and 7, and a word of 32 bits is enough in Algorithm 4. -/
theorem values : ∀ P ∈ [row128s, row128f, row192s, row192f, row256s, row256f],
    P.h ∈ [63, 64, 66, 68] ∧ P.d ∈ [7, 8, 17, 22] ∧ P.lg_w = 4 ∧ P.a ∈ [6, 8, 9, 12, 14] ∧ P.a + 7 ≤ 32 := by decide

/-- Footnotes 22 and 23: `2^64` signatures take over 58 years, and `(h + k a) / 2` is below `8 n` except in 128f. -/
theorem costs : 58 * (366 * 24 * 3600) * 10 ^ 10 < 2 ^ 64 ∧
    [row128s, row128f, row192s, row192f, row256s, row256f].map (fun P => decide (P.h + P.k * P.a < 2 * (8 * P.n))) =
      [true, false, true, true, true, true] := by decide

end Standards.Fips205
