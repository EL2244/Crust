import Standards.Sp80038b.Lemmas
import Theorems.Sp80038d
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.FieldTheory.PrimitiveElement

/-! What SP 800-38B asserts of `R_b`, the subkeys and the formatted message, and the numbers in its appendices. -/
namespace Standards.Sp80038b
open Sp80038a Polynomial
variable {n : ℕ}

theorem concatenation_example : ([0, 0, 1] ++ [1, 0, 1, 1, 1] : Bits) = [0, 0, 1, 1, 0, 1, 1, 1] := rfl

/-! ## The constant -/

/-- The polynomial `u^b + c_(b-1) u^(b-1) + … + c_0` of the string `c_(b-1) … c_0`. -/
noncomputable def represented (c : Vector Bool n) : (ZMod 2)[X] := modulus (value c)

theorem coeff_represented (c : Vector Bool n) (i : ℕ) :
    (represented c).coeff i = if h : i < n then bit c[n - 1 - i] else if i = n then 1 else 0 := by
  rw [represented, modulus, coeff_add, coeff_X_pow, coeff_polynomial]
  split_ifs with e h h
  · omega
  · simp [BitVec.getLsbD_of_ge _ _ e.ge, bit]
  · conv => rhs; rw [← bitsMsb_value c, getElem_bitsMsb]
    simp [show n - 1 - (n - 1 - i) = i by omega, h]
  · simp [BitVec.getLsbD_of_ge _ _ (not_lt.1 h), bit]

/-- `f x`, in a form that makes the kernel evaluate `x` first. -/
private def strictly {α : Type} (x : ℕ) (f : ℕ → α) : α :=
  match x with
  | 0 => f 0
  | x + 1 => f (x + 1)

private theorem strictly_eq {α : Type} (x : ℕ) (f : ℕ → α) : strictly x f = f x := by cases x <;> rfl

/-- `multiple`, with each value evaluated at once. -/
private def multiple' (r b : BitVec n) (c : ℕ) : ℕ → BitVec n
  | 0 => 0
  | k + 1 => strictly (double r b).toNat fun b' => strictly (c / 2) fun c' =>
      (if c % 2 = 1 then b else 0) ^^^ multiple' r (.ofNat n b') c' k

private theorem multiple'_eq (r b : BitVec n) (c k : ℕ) : multiple' r b c k = multiple r b c k := by
  induction k generalizing b c <;> simp [multiple', multiple, strictly_eq, *]

/-- Whether the polynomial with the bits of `g` as coefficients is a proper factor of `X^n + r`. -/
private def hasFactor (r : BitVec n) (g : ℕ) : Bool := strictly g fun g => strictly g.log2 fun d =>
  strictly (2 ^ n + r.toNat) fun c => 0 < d && d < n && multiple' (.ofNat d g) 1 c (n + 1) == 0

private theorem not_hasFactor (r : BitVec n) (irr : Irreducible (modulus r)) (g : ℕ) : ¬hasFactor r g := by
  simp only [hasFactor, strictly_eq, multiple'_eq, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
  rintro ⟨⟨pos, lt⟩, zero⟩
  have e : polynomial (.ofNat (n + 1) (2 ^ n + r.toNat)) = modulus r := by
    ext i
    rw [modulus, coeff_add, coeff_X_pow, coeff_polynomial, coeff_polynomial, BitVec.getLsbD_ofNat]
    rcases Nat.lt_trichotomy i n with h | rfl | h
    · simp [Nat.testBit_two_pow_add_gt h, h.ne, h.le, BitVec.testBit_toNat]
    · simp [Nat.testBit_two_pow_add_eq, BitVec.testBit_toNat, bit]
    · simp [h.ne', BitVec.getLsbD_of_ge _ _ h.le, show ¬i < n + 1 by omega, bit]
  have := congrArg (residue (.ofNat g.log2 g)) zero
  rw [residue_multiple, residue_one _ pos, one_mul, e, residue, show polynomial (0 : BitVec _) = 0 from polynomial_zero,
    map_zero, AdjoinRoot.mk_eq_zero] at this
  have deg {m : ℕ} (x : BitVec m) : (modulus x).natDegree = m := natDegree_eq_of_degree_eq_some (degree_modulus x)
  rcases irr.dvd_iff.1 this with unit | same
  · exact not_isUnit_of_natDegree_pos _ (by rwa [deg]) unit
  · have := natDegree_eq_of_degree_eq (degree_eq_degree_of_associated same)
    rw [deg, deg] at this; omega

/-- An irreducible polynomial of degree at least 2 has no root, so it has a constant term and an odd number of terms. -/
private theorem terms_of_irreducible (hn : 2 ≤ n) (c : Vector Bool n) (irr : Irreducible (represented c)) :
    c[n - 1] = true ∧ Even (c.count true) := by
  have deg : (represented c).natDegree = n := natDegree_eq_of_degree_eq_some (degree_modulus _)
  have root (x : ZMod 2) : (represented c).eval x ≠ 0 := irr.not_isRoot_of_natDegree_ne_one (by omega)
  constructor
  · have := root 0
    rw [← coeff_zero_eq_eval_zero, coeff_represented, dif_yes (by omega)] at this
    simpa [bit] using this
  · have count (l : Bits) : (l.map bit).sum = (l.count true : ZMod 2) := by
      induction l with
      | nil => rfl
      | cons x l ih => cases x <;> simp [bit, ← ih, add_comm]
    have := root 1
    rw [eval_eq_sum_range, deg, Finset.sum_range_succ, coeff_represented, dif_no (by omega), if_yes rfl,
      ← Finset.sum_range_reflect, Finset.sum_range] at this
    have e : ∑ i : Fin n, (represented c).coeff (n - 1 - i) * 1 ^ (n - 1 - i) = (c.toList.map bit).sum := by
      rw [← List.ofFn_getElem_eq_map, List.sum_ofFn]
      refine Fintype.sum_equiv (finCongr (by simp)) _ _ fun i => ?_
      simp [coeff_represented, show n - 1 - i < n by omega, show n - 1 - (n - 1 - i) = i by omega]
    rw [e, count, Vector.count_toList, one_pow] at this
    rw [← ZMod.natCast_eq_zero_iff_even]
    revert this; generalize (c.count true : ZMod 2) = x; revert x; decide

private theorem position (l : Bits) (h : l.count true = 1) : ∃ k < len(l), ∀ i hi, l[i]'hi = decide (i = k) := by
  induction l with
  | nil => simp at h
  | cons x l ih =>
    cases x
    · obtain ⟨k, hk, e⟩ := ih (by simpa using h)
      exact ⟨k + 1, by simpa, fun i hi => by cases i <;> simp [e]⟩
    · have : true ∉ l := by simpa [List.count_eq_zero] using h
      exact ⟨0, by simp, fun i hi => by cases i <;> simp [ne_of_mem_of_not_mem (List.getElem_mem _) this]⟩

private theorem first_of_checks (hn : 2 ≤ n) (r : Vector Bool n) (four : r.count true = 4)
    (three : ∀ k < n - 1, ∃ g, hasFactor (.twoPow n (n - 1 - k) ||| .twoPow n 0) g)
    (less : ∀ x < int r, x % 2 = 1 → ∃ g, hasFactor (.ofNat n x) g)
    (c : Vector Bool n) (irr : Irreducible (represented c)) :
    r.count true ≤ c.count true ∧ (r.count true = c.count true → int r ≤ int c) := by
  obtain ⟨last, even⟩ := terms_of_irreducible hn c irr
  have no := not_hasFactor _ irr
  refine ⟨?_, fun _ => not_lt.1 fun lt => ?_⟩
  · by_contra lt
    have split : c.toList = c.toList.take (n - 1) ++ [true] := by
      rw [← last, ← Vector.getElem_toList (by simp; omega), ← List.take_succ_eq_append_getElem,
        List.take_of_length_le (by simp; omega)]
    have := congrArg (List.count true) split
    simp only [Vector.count_toList, List.count_append, List.count_singleton_self] at this
    obtain ⟨k, hk, e⟩ := position (c.toList.take (n - 1)) (by obtain ⟨j, hj⟩ := even; omega)
    have hk : k < n - 1 := by simp at hk; omega
    have : value c = .twoPow n (n - 1 - k) ||| .twoPow n 0 := bitsMsb_inj (by
      ext i hi
      simp only [bitsMsb_value, getElem_bitsMsb, BitVec.getElem_or, BitVec.getElem_twoPow]
      by_cases h : i = n - 1
      · simp [h, last]
      · rw [← Vector.getElem_toList (by simpa), ← List.getElem_take (j := n - 1) (h := by simp; omega), e]
        simp [show ¬n - 1 - i = 0 by omega, show (n - 1 - i = n - 1 - k) = (i = k) by simp; omega])
    exact (three k hk).elim (this ▸ no)
  · refine (less _ lt ?_).elim no
    have := testBit_natOfBitsLsb c.toList.reverse 0
    rw [List.getElem?_reverse (by simp; omega)] at this
    simpa [int, natOfBitsMsb, Nat.testBit_zero, show n - 1 < n by omega, last] using this

/-- A factor of each polynomial with three terms, in the order of the strings. -/
private def factors₁₂₈ : List ℕ := [
  0x7, 0x19, 0xb, 0x7, 0x7c5, 0xd, 0x7, 0x12d, 0x315, 0x7, 0x5e9131, 0x61, 0x7, 0x3b, 0x67, 0x7, 0xb, 0x2f, 0x7,
  0xd, 0x13, 0x7, 0x945, 0xb, 0x7, 0x331, 0xd, 0x7, 0xed5d, 0x2542e3b, 0x7, 0x19, 0x64d9a89, 0x7, 0x17b, 0x13, 0x7,
  0xb, 0xd3, 0x7, 0xd, 0x1b90e2eed, 0x7, 0x44d5, 0xb, 0x7, 0x19, 0xd, 0x7, 0x73, 0x13, 0x7, 0x43, 0x1c05, 0x7, 0x25,
  0x301, 0x7, 0xb, 0xa15, 0x7, 0xd, 0x28aa8a00515545, 0x7, 0x28aaa280145545, 0xb, 0x7, 0xa85, 0xd, 0x7, 0x203, 0x29,
  0x7, 0x1407, 0x61, 0x7, 0x19, 0x67, 0x7, 0xb, 0x13, 0x7, 0xd, 0x5591, 0x7, 0x16ee8e13b, 0xb, 0x7, 0xcb, 0xd, 0x7,
  0x19, 0x1bd, 0x7, 0x48acd93, 0x13, 0x7, 0x371d0a9, 0xbab7, 0x7, 0xb, 0x233, 0x7, 0xd, 0xa29, 0x7, 0x19, 0xb, 0x7,
  0x3d, 0xd, 0x7, 0x73, 0x37, 0x7, 0x43, 0x4644bd, 0x7, 0x2a3, 0x169, 0x7, 0xb, 0x51f, 0x7, 0xd, 0x13, 0x7]

private def factors₆₄ : List ℕ := [
  0x19, 0x7, 0xd, 0x12d, 0x7, 0x61, 0x3b, 0x7, 0x2f, 0xd, 0x7, 0xb, 0x331, 0x7, 0x2542e3b, 0x19, 0x7, 0x13, 0xb,
  0x7, 0x1b90e2eed, 0x44d5, 0x7, 0xd, 0x73, 0x7, 0x1c05, 0x25, 0x7, 0xa15, 0xd, 0x7, 0xb, 0xa85, 0x7, 0x29, 0x1407,
  0x7, 0x67, 0xb, 0x7, 0x5591, 0x16ee8e13b, 0x7, 0xd, 0x19, 0x7, 0x13, 0x371d0a9, 0x7, 0x233, 0xd, 0x7, 0xb, 0x3d,
  0x7, 0x37, 0x43, 0x7, 0x169, 0xb, 0x7, 0x13]

/-- A factor of `X^b + r` for each odd number `r` below `R_b`. -/
private def lower₁₂₈ : List ℕ := [
  0x3, 0x7, 0x13, 0x3, 0xd, 0x3, 0x3, 0xb, 0x7, 0x3, 0x3, 0x19, 0x3, 0x2f5, 0x38f, 0x3, 0x51f, 0x3, 0x3, 0x7, 0x3,
  0x3b, 0x3d, 0x3, 0x3, 0x41d, 0x7, 0x3, 0x29, 0x3, 0x3, 0x2f, 0xb, 0x3, 0x3, 0x43, 0x3, 0x7, 0x49, 0x3, 0x3, 0x57,
  0xd, 0x3, 0x7, 0x3, 0x3, 0x5b, 0x3, 0x67, 0x61, 0x3, 0x6d, 0x3, 0x3, 0x7, 0x75, 0x3, 0x3, 0x73, 0x3, 0xb, 0x7,
  0x3, 0x7, 0x3, 0x3]

private def lower₆₄ : List ℕ := [0x3, 0x13, 0x7, 0x3, 0xb, 0x3, 0x3, 0xd, 0x169, 0x3, 0x3, 0x7, 0x3]

/-- `r` represents an irreducible polynomial of degree `n`. No such polynomial has fewer terms, and among those with
as many terms it comes first. -/
def IsFirst (r : Vector Bool n) : Prop := Irreducible (represented r) ∧ ∀ c : Vector Bool n,
  Irreducible (represented c) → r.count true ≤ c.count true ∧ (r.count true = c.count true → int r ≤ int c)

/-- The number of bits determines the string. -/
theorem existsUnique_first (hn : 1 ≤ n) : ∃! r : Vector Bool n, IsFirst r := by
  have : Finite (Vector Bool n) := .of_injective (fun X (i : Fin n) => X[i]) fun _ _ e =>
    Vector.ext fun i hi => congrFun e ⟨i, hi⟩
  obtain ⟨x, hx⟩ := Field.exists_primitive_element_of_finite_top (ZMod 2) (GaloisField 2 n)
  have int_x : IsIntegral (ZMod 2) x := .of_finite ..
  have deg : (minpoly (ZMod 2) x).natDegree = n :=
    ((Field.primitive_element_iff_minpoly_natDegree_eq ..).1 hx).trans (GaloisField.finrank 2 (by omega))
  have monic := minpoly.monic int_x
  obtain ⟨c, hc⟩ := exists_polynomial (n := n) (p := minpoly (ZMod 2) x - X ^ n) (by
    have : (minpoly (ZMod 2) x).degree = n := by rw [degree_eq_natDegree monic.ne_zero, deg]
    exact this ▸ degree_sub_lt_left (by simp [this]) monic.ne_zero (by simp [monic.leadingCoeff]))
  have irr : Irreducible (represented (bitsMsb c)) := by
    rw [represented, bitsMsb_inj (bitsMsb_value (bitsMsb c)), modulus, hc, add_sub_cancel]
    exact minpoly.irreducible int_x
  obtain ⟨r, hr, least⟩ := Set.exists_min_image {c : Vector Bool n | Irreducible (represented c)}
    (fun c => toLex (c.count true, int c)) (Set.toFinite _) ⟨_, irr⟩
  have first : IsFirst r := ⟨hr, fun c hc => by have := Prod.Lex.toLex_le_toLex.1 (least c hc); omega⟩
  exact ⟨r, first, fun r' h => int_injective (by have := h.2 r hr; have := first.2 r' h.1; omega)⟩

private theorem three₁₂₈ : ∀ k < 128 - 1,
    hasFactor (.twoPow 128 (128 - 1 - k) ||| .twoPow 128 0) (factors₁₂₈.getD k 0) := by decide +kernel

private theorem less₁₂₈ : ∀ x < 0x87, x % 2 = 1 → hasFactor (.ofNat 128 x) (lower₁₂₈.getD (x / 2) 0) := by
  decide +kernel

theorem first_R₁₂₈ : IsFirst R₁₂₈ := by
  refine ⟨?_, first_of_checks (by decide) _ (by decide +kernel) (fun k hk => ⟨_, three₁₂₈ k hk⟩)
    fun x hx h => ⟨_, less₁₂₈ x (hx.trans_eq (by decide +kernel)) h⟩⟩
  rw [represented, show value R₁₂₈ = 0x87#128 by decide +kernel, ← Sp80038d.polynomialOfBits_R.2]
  exact Sp80038d.irreducible_R

theorem first_R₆₄ : IsFirst R₆₄ := by
  refine ⟨?_, first_of_checks (by decide) _ (by decide +kernel)
    (fun k hk => ⟨factors₆₄.getD k 0, ?_⟩) fun x hx h => ⟨lower₆₄.getD (x / 2) 0, ?_⟩⟩
  · rw [represented, show value R₆₄ = 0x1b#64 by decide +kernel]
    exact irreducible_modulus _ 0x53cad161bf5a89c7 32 (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
  · revert k; decide +kernel
  · rw [show int R₆₄ = 0x1b by decide +kernel] at hx; revert x; decide +kernel

theorem first_R (b : ℕ) [BlockSize b] : IsFirst (R b) := by
  rcases BlockSize.eq b with rfl | rfl
  · exact first_R₁₂₈
  · exact first_R₆₄

/-! ## Subkeys and MAC generation -/

variable {b : ℕ} [BlockSize b] (CIPH_K : Block b → Block b)

/-- `K1` and `K2` are the products of `L` with `u` and `u²` in the field that `R_b` determines. -/
theorem SUBK_field :
    let φ (X : Block b) : AdjoinRoot (represented (R b)) := .mk _ (polynomial (value X))
    let u : AdjoinRoot (represented (R b)) := .root _
    φ (SUBK CIPH_K).1 = u * φ (CIPH_K (zeros b)) ∧ φ (SUBK CIPH_K).2 = u ^ 2 * φ (CIPH_K (zeros b)) := by
  have inv (x : BitVec b) : value (bitsMsb x) = x := bitsMsb_inj (bitsMsb_value _)
  simp only [SUBK_eq, inv]
  exact ⟨residue_double .., (residue_double ..).trans (by rw [residue_double, ← mul_assoc, ← sq]; rfl)⟩

omit [BlockSize b] in
private theorem chain_push (M : Vector (Block b) n) (x : Block b) : chain CIPH_K (M.push x) = CIPH_K (chain CIPH_K M ^^^ x) := by
  simp [chain, Vector.toList_push]

/-- If the length is a positive multiple of the block size, the final block is masked with `K1`, and the MAC is cut
from the final block of CBC encryption with the zero IV. -/
theorem CMAC_complete (M : Vector (Block b) n) (Mn : Block b) (Tlen h) : CMAC CIPH_K (M.flatten ++ Mn) Tlen h =
    MSB Tlen (CBC_Encryption CIPH_K (zeros b) (M.push ((SUBK CIPH_K).1 ^^^ Mn)))⟦n + 1⟧ := by
  have := NeZero.pos b
  rw [CMAC_eq (n := n + 1) _ _ _ _ M Mn rfl (by omega) (by omega)]
  simp [← chain_eq_CBC, chain_push]

/-- Otherwise the final string is padded as in Appendix A of SP 800-38A and masked with `K2`. -/
theorem CMAC_partial (M : Vector (Block b) n) (Mn' : Bits) (lt : len(Mn') < b) (hn : Mn' = [] → n = 0) (Tlen h) :
    ∃ hp, CMAC CIPH_K (M.flatten ++ Mn') Tlen h =
      MSB Tlen (CBC_Encryption CIPH_K (zeros b) (M.push ((SUBK CIPH_K).2 ^^^ first b (pad b Mn') hp)))⟦n + 1⟧ := by
  rw [CMAC_eq (n := n + 1) _ _ _ _ M (first len(Mn') Mn') (by simp) (by omega) ⟨lt.le, by simpa⟩]
  have : (-(len(Mn') + 1) mod b).val = b - len(Mn') - 1 := by
    rw [val_mod, ← Int.add_emod_right, Int.emod_eq_of_lt] <;> omega
  refine ⟨by simp only [pad, List.length_append, Vector.length_toList, this, List.length_singleton]; omega, ?_⟩
  simp only [← chain_eq_CBC, chain_push, dif_no lt.ne]
  congr 5
  rw [← Vector.toList_inj, toList_first, List.take_of_length_le (by
    simp only [pad, List.length_append, Vector.length_toList, this, List.length_singleton]; omega),
    Vector.toList_cast]
  simp only [pad, Vector.toList_append, Vector.toList_replicate, this]; simp

/-! ## Appendices -/

/-- One in `2^Tlen` of the strings of `Tlen` bits is valid for a message. -/
theorem card_valid (Tlen : ℕ) (M : Bits) (h) :
    Nat.card {T' : Vector Bool Tlen // VER CIPH_K Tlen M T' h} * 2 ^ Tlen = Nat.card (Vector Bool Tlen) := by
  simp [VER_iff, Vector.toList_inj, Sp80038d.card_strings]

theorem lg_example : Real.logb 2 (2 ^ 10) = 10 := by simp [Real.logb_pow]

/-- The inequality as printed, and what it says: `MaxInvalids` guesses cover at most the share `Risk` of all MACs. -/
theorem SufficientLength_iff (Tlen MaxInvalids : ℕ) (Risk : ℚ) (h) :
    (SufficientLength Tlen MaxInvalids Risk h ↔ Tlen ≥ Real.logb 2 (MaxInvalids / Risk)) ∧
    (SufficientLength Tlen MaxInvalids Risk h ↔ MaxInvalids / 2 ^ Tlen ≤ Risk) := by
  have pos : (0 : ℝ) < MaxInvalids / Risk := div_pos (by exact_mod_cast h.1) (by exact_mod_cast h.2)
  constructor
  · rw [ge_iff_le, Real.logb_le_iff_le_rpow one_lt_two pos, Real.rpow_natCast, SufficientLength, ge_iff_le]
    exact_mod_cast Iff.rfl
  · rw [SufficientLength, ge_iff_le, div_le_iff₀ h.2, div_le_iff₀ (by positivity), mul_comm]

theorem SufficientLength_example (Tlen : ℕ) :
    SufficientLength Tlen (2 ^ 10) (2 ^ (-20 : ℤ)) (by norm_num) ↔ Tlen ≥ 30 := by
  rw [SufficientLength, show ((2 ^ 10 : ℕ) : ℚ) / 2 ^ (-20 : ℤ) = 2 ^ 30 by norm_num]
  exact pow_le_pow_iff_right₀ one_lt_two

/-- Collisions exist, since there are more messages than MACs. -/
theorem exists_collision : ∃ M M' : Bits, M ≠ M' ∧ CMAC CIPH_K M b = CMAC CIPH_K M' b :=
  have : Finite (Block b) := .of_injective (fun X (i : Fin b) => X[i]) fun _ _ e =>
    Vector.ext fun i hi => congrFun e ⟨i, hi⟩
  Finite.exists_ne_map_eq_of_infinite fun M : Bits => CMAC CIPH_K M b

/-- The sizes in bytes, and the number of pairs of messages relative to the `2^b` values of an untruncated MAC. -/
theorem messageSpan_examples : messageSpan 128 * 16 = 2 ^ 22 * 2 ^ 30 ∧ messageSpan 64 * 8 = 16 * 2 ^ 20 ∧
    (messageSpan 128).choose 2 * 10 ^ 9 < 2 ^ 128 ∧ (messageSpan 64).choose 2 * 10 ^ 6 < 2 ^ 64 := by
  simp only [Nat.choose_two_right]; decide

end Standards.Sp80038b
