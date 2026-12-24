import Theorems.Basic
import Theorems.Domain
import Standards.Sp800186
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity

/-! E.3, E.4 for prime fields, and appendix F. -/
namespace Standards.Sp800186
variable {p : ℕ} [NeZero p] [hp : GF.OddPrime p]

/-! ## E.3 -/

theorem factorTwos_spec {k : ℕ} (h : k ≠ 0) : k = (factorTwos k).1 * 2 ^ (factorTwos k).2 ∧ (factorTwos k).1 % 2 = 1 := by
  fun_induction factorTwos k with
  | case1 k h' q s e ih => simp only [e] at ih; simp only [pow_succ, ← mul_assoc]; omega
  | case2 => simp; omega

omit [NeZero p] in
private theorem odd : p % 2 = 1 := hp.prime.eq_two_or_odd.resolve_left hp.two_lt.ne'

private theorem neg_one_ne : (-1 : GF p) ≠ 1 := fun e => GF.two_ne_zero' (p := p) (by linear_combination -e)

private theorem fermat {x : GF p} (h : x ≠ 0) : x ^ (p - 1) = 1 := by
  simpa only [GF.card] using FiniteField.pow_card_sub_one_eq_one x h

theorem legendre_eq (a : GF p) : legendre a = quadraticChar (GF p) a := by
  have := odd (p := p); have := hp.two_lt
  rw [legendre, show (p - 1) / 2 = p / 2 by omega]
  rcases eq_or_ne a 0 with rfl | h
  · simp; omega
  · rcases GF.pow_half a h with ⟨s, e⟩ | ⟨s, e⟩
    · simp [e, (quadraticChar_one_iff_isSquare h).2 s]
    · simp [e, quadraticChar_neg_one_iff_not_isSquare.2 s]

private theorem legendre_neg_one {a : GF p} : legendre a = -1 ↔ ¬IsSquare a := by
  rw [legendre_eq, ← quadraticChar_neg_one_iff_not_isSquare]
  rcases quadraticChar_isQuadratic (GF p) a with e | e | e <;> simp [e, neg_one_ne.symm]

theorem nonResidue_spec : ∃ z, nonResidue p = some z ∧ ¬IsSquare z := by
  obtain ⟨w, hw⟩ := FiniteField.exists_nonsquare (F := GF p) (by rw [ringChar.eq (GF p) p]; exact hp.two_lt.ne')
  have : 2 ≤ w.val := by
    by_contra h
    obtain e | e : w.val = 0 ∨ w.val = 1 := by omega
    all_goals rw [← GF.ofNat_val w, e] at hw
    exacts [hw IsSquare.zero, hw IsSquare.one]
  generalize 2 = z at this
  fun_induction nonResidue p z with
  | case1 z _ h => exact ⟨_, rfl, legendre_neg_one.1 h⟩
  | case2 z _ h ih =>
    exact ih (lt_of_le_of_ne this (by rintro rfl; exact h (by rw [GF.ofNat_val]; exact legendre_neg_one.2 hw)))
  | case3 => have := w.val_lt; omega

private theorem while_sound {n x t c y : GF p} {m : ℕ} (h : x ^ 2 = n * t) (e : sqrt.while x t c m = some y) :
    y ^ 2 = n := by
  fun_induction sqrt.while x t c m with
  | case1 => cases e; simpa using h
  | case2 => cases e
  | case3 x t c m _ i _ _ b ih => exact ih (by linear_combination b ^ 2 * h) e

private theorem while_complete {x t c : GF p} {m : ℕ} (hm : 1 ≤ m) (ht : t ^ 2 ^ (m - 1) = 1) (hc : c ^ 2 ^ (m - 1) = -1) :
    sqrt.while x t c m ≠ none := by
  have mem {b : ℕ} (j) : j ∈ between 1 b := List.mem_map.2 ⟨⟨j - 1, by omega⟩, List.mem_finRange _, Subtype.ext (by simp; omega)⟩
  fun_induction sqrt.while x t c m with
  | case1 => simp
  | case2 x t c m n e =>
    have : m - 1 ≠ 0 := fun z => n (by simpa [z] using ht)
    simpa [ht] using List.find?_eq_none.1 e ⟨m - 1, by omega⟩ (mem _)
  | case3 x t c m n i hi e b ih =>
    have hb : (b ^ 2) ^ 2 ^ (i - 1) = -1 := by
      rw [← hc, ← pow_mul, ← pow_mul, ← pow_succ', ← pow_add]; congr 2; omega
    obtain ⟨e₁, as, bs, e₂, e₃⟩ := List.find?_eq_some_iff_append.1 e
    have least : t ^ 2 ^ (i - 1) ≠ 1 := by
      rcases eq_or_ne i 1 with rfl | h
      · simpa
      have sorted : (between 1 (m - 1)).Pairwise (·.val < ·.val) :=
        List.pairwise_map.2 ((List.pairwise_lt_finRange _).imp fun h => Nat.add_lt_add_left h _)
      have := mem (b := m - 1) ⟨i - 1, by omega⟩
      rw [e₂] at this sorted
      rcases List.mem_append.1 this with h | h
      · simpa using e₃ _ h
      · have := (List.pairwise_cons.1 (List.pairwise_append.1 sorted).2.1).1
        rcases List.mem_cons.1 h with h | h
        · have := congrArg Subtype.val h; simp at this; omega
        · have := this _ h; simp at this; omega
    have : t ^ 2 ^ (i - 1) = -1 := (sq_eq_one_iff.1 (by
      rw [← pow_mul, ← pow_succ, Nat.sub_add_cancel hi.1]; simpa using e₁)).resolve_left least
    exact ih hi.1 (by rw [mul_pow, this, hb]; simp) hb

theorem sqrt_sound {n y : GF p} (e : sqrt n = some y) : y ^ 2 = n := by
  obtain ⟨-, o⟩ := factorTwos_spec (k := p - 1) (by have := hp.two_lt; omega)
  simp only [sqrt] at e
  generalize factorTwos (p - 1) = f at *
  have h : (n ^ ((f.1 + 1) / 2)) ^ 2 = n * n ^ f.1 := by rw [← pow_mul, ← pow_succ']; congr 1; omega
  split_ifs at e with h₀ h₁
  · cases e; simp [h₀]
  · cases e; simpa [h₁] using h
  · obtain ⟨z, -, e⟩ := Option.bind_eq_some_iff.1 e
    exact while_sound h e

theorem sqrt_eq_none_iff {n : GF p} : sqrt n = none ↔ ¬IsSquare n := by
  refine ⟨fun e s => ?_, fun h => Option.eq_none_iff_forall_ne_some.2 fun y e => h ⟨y, by rw [← sqrt_sound e, sq]⟩⟩
  have := hp.two_lt; have := odd (p := p)
  obtain ⟨k, o⟩ := factorTwos_spec (k := p - 1) (by omega)
  obtain ⟨z, hz, nz⟩ := nonResidue_spec (p := p)
  simp only [sqrt, hz] at e
  generalize factorTwos (p - 1) = f at *
  obtain ⟨q, _ | t⟩ := f
  · simp at k o; omega
  have half (a : GF p) : (a ^ q) ^ 2 ^ (t + 1 - 1) = a ^ (p / 2) := by
    rw [← pow_mul]; congr 1; simp [pow_succ, ← mul_assoc] at k ⊢; omega
  split_ifs at e with h₀ h₁
  refine while_complete (by simp) ?_ ?_ e <;> rw [half]
  · exact ((GF.pow_half n h₀).resolve_right fun h => h.1 s).2
  · exact ((GF.pow_half z (by rintro rfl; simp at nz)).resolve_left fun h => nz h.1).2

theorem sqrt_of_three_mod_four (h : p % 4 = 3) {n : GF p} (s : IsSquare n) : sqrt n = some (n ^ ((p + 1) / 4)) := by
  have f : factorTwos (p - 1) = (p / 2, 1) := by
    rw [factorTwos, if_yes (by omega), factorTwos, if_no (by omega)]; simp; omega
  simp only [sqrt, f, show (p / 2 + 1) / 2 = (p + 1) / 4 by omega]
  split_ifs with h₀ h₁
  · simp [h₀, show (p + 1) / 4 ≠ 0 by omega]
  · rfl
  · exact absurd ((GF.pow_half n h₀).resolve_right fun h => h.1 s).2 h₁

/-- E.3: the two forms of each candidate root. -/
theorem candidate3Mod4 (h : p % 4 = 3) (u : GF p) {v : GF p} (hv : v ≠ 0) :
    (u / v) ^ ((p + 1) / 4) = u ^ 3 * v * (u ^ 5 * v ^ 3) ^ ((p - 3) / 4) := by
  obtain ⟨k, rfl⟩ : ∃ k, p = 4 * k + 3 := ⟨p / 4, by omega⟩
  rcases eq_or_ne u 0 with rfl | hu
  · simp
  have fu := fermat hu; have fv := fermat hv
  rw [show (4 * k + 3 + 1) / 4 = k + 1 by omega, show (4 * k + 3 - 3) / 4 = k by omega, div_pow, div_eq_iff (pow_ne_zero _ hv)]
  rw [show 4 * k + 3 - 1 = 4 * k + 2 by omega] at fu fv
  linear_combination -u ^ (k + 1) * fv - u ^ (k + 1) * v ^ (4 * k + 2) * fu

theorem candidate5Mod8 (h : p % 8 = 5) (u : GF p) {v : GF p} (hv : v ≠ 0) :
    (u / v) ^ ((p + 3) / 8) = u * v ^ 3 * (u * v ^ 7) ^ ((p - 5) / 8) := by
  obtain ⟨k, rfl⟩ : ∃ k, p = 8 * k + 5 := ⟨p / 8, by omega⟩
  have fv := fermat hv
  rw [show (8 * k + 5 + 3) / 8 = k + 1 by omega, show (8 * k + 5 - 5) / 8 = k by omega, div_pow, div_eq_iff (pow_ne_zero _ hv)]
  rw [show 8 * k + 5 - 1 = 8 * k + 4 by omega] at fv
  linear_combination -u ^ (k + 1) * fv

private theorem isSquare_div {u v x : GF p} (hv : v ≠ 0) (e : v * x ^ 2 = u) : IsSquare (u / v) :=
  ⟨x, by rw [← e]; field_simp⟩

theorem sqrtRatio3Mod4_sound (h : p % 4 = 3) {u v x : GF p} (e : sqrtRatio3Mod4 u v h = some x) : v * x ^ 2 = u := by
  simp only [sqrtRatio3Mod4] at e; split_ifs at e with c; cases e; exact c

theorem sqrtRatio3Mod4_eq_none_iff (h : p % 4 = 3) (u : GF p) {v : GF p} (hv : v ≠ 0) :
    sqrtRatio3Mod4 u v h = none ↔ ¬IsSquare (u / v) := by
  refine ⟨fun e s => ?_, fun n => Option.eq_none_iff_forall_ne_some.2 fun x e =>
    n (isSquare_div hv (sqrtRatio3Mod4_sound h e))⟩
  simp only [sqrtRatio3Mod4, ← candidate3Mod4 h u hv, sqrt_sound (sqrt_of_three_mod_four h s)] at e
  simp [mul_div_cancel₀ _ hv] at e

theorem sqrtRatio5Mod8_sound (h : p % 8 = 5) {u v x : GF p} (e : sqrtRatio5Mod8 u v h = some x) : v * x ^ 2 = u := by
  have two : ¬IsSquare (2 : GF p) := fun s =>
    have := (FiniteField.isSquare_two_iff.1 s).2; this (by rwa [GF.card])
  have : ((2 : GF p) ^ ((p - 1) / 4)) ^ 2 = -1 := by
    rw [← pow_mul, show (p - 1) / 4 * 2 = p / 2 by omega]
    exact ((GF.pow_half 2 GF.two_ne_zero').resolve_left fun h => two h.1).2
  simp only [sqrtRatio5Mod8] at e
  split_ifs at e with c c' <;> cases e
  exacts [c, by rw [mul_pow, this]; linear_combination -c']

theorem sqrtRatio5Mod8_eq_none_iff (h : p % 8 = 5) (u : GF p) {v : GF p} (hv : v ≠ 0) :
    sqrtRatio5Mod8 u v h = none ↔ ¬IsSquare (u / v) := by
  refine ⟨fun e s => ?_, fun n => Option.eq_none_iff_forall_ne_some.2 fun x e =>
    n (isSquare_div hv (sqrtRatio5Mod8_sound h e))⟩
  simp only [sqrtRatio5Mod8, ← candidate5Mod8 h u hv] at e
  obtain ⟨w, rfl⟩ : ∃ w, u = v * w := ⟨u / v, (mul_div_cancel₀ _ hv).symm⟩
  rw [mul_div_cancel_left₀ _ hv] at s e
  have : ((w ^ ((p + 3) / 8)) ^ 2) ^ 2 = w ^ 2 := by
    rw [← pow_mul, ← pow_mul, show (p + 3) / 8 * (2 * 2) = p / 2 + 2 by omega, pow_add]
    rcases eq_or_ne w 0 with rfl | h₀
    · simp
    · rw [((GF.pow_half w h₀).resolve_right fun h => h.1 s).2, one_mul]
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 this with c | c <;> simp [c] at e
  split_ifs at e

theorem val_neg_mod_two {y : GF p} (h : y ≠ 0) : (-y).val = p - y.val ∧ (-y).val mod 2 ≠ y.val mod 2 := by
  have := y.val_lt; have := odd (p := p)
  have : y.val ≠ 0 := fun e => h (GF.ext (e.trans (Nat.zero_mod p).symm))
  have e : (-y).val = p - y.val := by rw [GF.val_neg, Nat.mod_eq_of_lt (by omega)]
  exact ⟨e, by rw [e, Ne, Fin.ext_iff, val_mod, val_mod]; omega⟩

/-- E.3: the result is the one of `x` and `-x` whose least significant bit is `x₀`. -/
theorem selectRoot_eq_some_iff {x y : GF p} {x₀ : Fin 2} :
    selectRoot x x₀ = some y ↔ (y = x ∨ y = -x) ∧ y.val mod 2 = x₀ := by
  have zero : (0 : GF p).val mod 2 = 0 := by rw [show (0 : GF p).val = 0 from Nat.zero_mod p]; rfl
  rcases eq_or_ne x 0 with rfl | h
  · simp only [selectRoot, zero, neg_zero, or_self]; split_ifs <;> grind
  · have := (val_neg_mod_two h).2
    simp only [selectRoot, h, false_and, ite_false]; split_ifs <;> grind

/-! ## E.4 -/

theorem inverse_prime {x : GF p} (h : x ≠ 0) : x * inverse (K := .prime p) x = 1 := mul_inv_cancel₀ h

theorem inverse_blinded {u l : GF p} (h : l ≠ 0) : l * inverse (K := .prime p) (l * u) = inverse (K := .prime p) u :=
  show l * (l * u)⁻¹ = u⁻¹ by rw [mul_inv, mul_inv_cancel_left₀ h]

/-! ## F -/

variable {K : Fq}

theorem fieldElementToInteger_lt (a : K) : fieldElementToInteger a < K.q := Fq.val_lt a

theorem fieldElementToInteger_integerToFieldElement (x : ℕ) :
    fieldElementToInteger (integerToFieldElement K x) = x % K.q := by
  cases K <;> exact (val_mod ..).trans (by rw [← Int.natCast_mod, Int.toNat_natCast]; rfl)

theorem integerToFieldElement_fieldElementToInteger (a : K) : integerToFieldElement K (fieldElementToInteger a) = a :=
  Fq.val_injective ((fieldElementToInteger_integerToFieldElement _).trans (Nat.mod_eq_of_lt (Fq.val_lt a)))

theorem bitStringToInteger_eq (X : Bits) :
    bitStringToInteger X = ∑ i : Fin X.length, X[i].toNat * 2 ^ (X.length - 1 - i) := natOfBitsMsb_eq X

theorem bitStringToInteger_integerToBitString (l x : ℕ) (h) : bitStringToInteger (integerToBitString l x h) = x :=
  natOfBitsMsb_bitsMsb _

theorem bitStringToInteger_lt {l : ℕ} (X : Vector Bool l) : bitStringToInteger X < 2 ^ l := by
  refine Nat.lt_pow_two_of_testBit _ fun i hi => ?_
  rw [bitStringToInteger, natOfBitsMsb, testBit_natOfBitsLsb, List.getElem?_eq_none (by simpa)]; rfl

theorem integerToBitString_bitStringToInteger {l : ℕ} (X : Vector Bool l) :
    integerToBitString l (bitStringToInteger X) (bitStringToInteger_lt X) = X := by
  rw [integerToBitString, BitVec.ofNatLT_eq_ofNat]; exact bitsMsb_natOfBitsMsb X

/-! ## C.3 -/

/-- The string `h` as a number: the low `w` bits of the first hash, then the other hashes as digits. -/
theorem bitStringToInteger_expandSeed {l : ℕ} (H : HASH l) (s : Vector Bool l) (v w : ℕ) (hw) :
    bitStringToInteger (expandSeed H s v w hw) = (List.range v).foldl (fun c i => c * 2 ^ l + bitStringToInteger
      (H (integerToBitString l ((bitStringToInteger s + (i + 1)) % 2 ^ l) (Nat.mod_lt _ (Nat.two_pow_pos l)))))
      (bitStringToInteger (H s) % 2 ^ w) := by
  have append (X Y : Bits) : natOfBitsMsb (X ++ Y) = natOfBitsMsb X * 2 ^ Y.length + natOfBitsMsb Y := by
    simp [natOfBitsMsb, natOfBitsLsb_append]; ring
  have digits (f : ℕ → Vector Bool l) (X : Bits) : natOfBitsMsb (X ++ (Vector.ofFn fun i : Fin v => f i).flatten.toList) =
      (List.range v).foldl (fun c i => c * 2 ^ l + natOfBitsMsb (f i)) (natOfBitsMsb X) := by
    induction v with
    | zero => rw [List.eq_nil_of_length_eq_zero (l := Vector.toList _) (by simp)]; simp
    | succ v ih =>
      rw [Vector.ofFn_succ, Vector.flatten_push, Vector.toList_cast, Vector.toList_append, ← List.append_assoc, append,
        List.range_succ, List.foldl_append, ← ih]
      simp
  have low : natOfBitsMsb (LSB w (H s)) = natOfBitsMsb (H s) % 2 ^ w := by
    have := bitStringToInteger_lt (LSB w (H s))
    have e : (LSB w (H s)).toList = (H s).toList.drop (l - w) := by simp [LSB, toList_first, List.take_of_length_le, hw]
    conv_rhs => rw [← List.take_append_drop (l - w) (H s).toList, append, ← e]
    simpa [bitStringToInteger] using (Nat.mod_eq_of_lt this).symm
  simp only [expandSeed, bitStringToInteger, Vector.toList_append]
  rw [digits fun i => H (integerToBitString l ((natOfBitsMsb s + (i + 1 : ℕ)) mod 2 ^ l)), low]
  congr

end Standards.Sp800186
