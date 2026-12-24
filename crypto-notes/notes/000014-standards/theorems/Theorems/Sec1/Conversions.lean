import Theorems.Sp800186.Routines
import Theorems.BinaryField.Polynomials
import Theorems.Sp800186.BinaryRoutines
import Standards.Sec1
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-! Section 2: the rules of addition, and the conversions between data types. -/
namespace Standards.Sec1
variable {K : Fq} {n : ℕ}

/-! ## Lengths -/

theorem clog2_eq_clog (x : ℕ) : clog2 x = Nat.clog 2 x := by
  unfold clog2; split
  · rw [Nat.clog_of_right_le_one ‹_›]
  · refine le_antisymm (Nat.succ_le_of_lt ((Nat.log2_lt (by omega)).2 ?_)) ((Nat.clog_le_iff_le_pow one_lt_two).2 ?_)
    · have := Nat.le_pow_clog one_lt_two x; omega
    · have := @Nat.lt_log2_self (x - 1); omega

theorem clog2_eq (x : ℕ) : clog2 x = ⌈Real.logb 2 x⌉₊ := by
  rw [clog2_eq_clog]; exact_mod_cast (Real.natCeil_logb_natCast 2 x).symm

theorem ceilDiv_clog2_eq (x k : ℕ) [NeZero k] : ceilDiv (clog2 x) k = ⌈Real.logb 2 x / k⌉₊ := by
  have : (0 : ℝ) < k := by exact_mod_cast NeZero.pos k
  refine eq_of_forall_ge_iff fun c => ?_
  rw [Nat.ceil_le, div_le_iff₀ this, ← Nat.cast_mul, ← Nat.ceil_le, ← clog2_eq]
  exact ⟨fun h => (le_ceilDiv_mul _ k).trans (Nat.mul_le_mul_right k h), ceilDiv_le⟩

theorem mlen_eq (K : Fq) : mlen K = ⌈Real.logb 2 K.q / 8⌉₊ := ceilDiv_clog2_eq K.q 8

/-! ## 2.3.1, 2.3.2 -/

private theorem getMsbD_octet (f : Fin 8 → Bool) (j : ℕ) (h : j < 8) : (octet f).getMsbD j = f ⟨j, h⟩ := by
  have := congrArg (·[j]) (bitsMsb_natOfBitsMsb (Vector.ofFn f))
  simpa [bitsMsb, bitsLsb, BitVec.getMsbD, octet, h, show 7 - j < 8 by omega] using this

private theorem bit (b : Byte) (j : ℕ) (h : j < 8) : (bitsMsb b)[j] = b.getMsbD j := by
  simp [BitVec.getMsbD, h, BitVec.getLsbD_eq_getElem (show 8 - 1 - j < 8 by omega)]

theorem octetsToBits_eq (M : Vector Byte n) : (octetsToBits M).toList = bitsOfBytesMsb M :=
  List.ext_getElem (by simp) fun i _ _ => by simp [octetsToBits, getElem_bitsOfBytesMsb]

/-- 2.3.1 pads with zeros on the left. -/
theorem octetsToBits_bitsToOctets (B : Vector Bool n) :
    (octetsToBits (bitsToOctets B)).toList = .replicate (8 * ceilDiv n 8 - n) false ++ B := by
  have : n ≤ 8 * ceilDiv n 8 ∧ 8 * ceilDiv n 8 < n + 8 := by unfold ceilDiv; omega
  refine List.ext_getElem (by simp; omega) fun i h _ => ?_
  simp only [Vector.length_toList] at h
  simp only [octetsToBits, bitsToOctets, Vector.getElem_toList, Vector.getElem_ofFn, bit,
    getMsbD_octet _ _ (Nat.mod_lt i (by decide)), List.getElem_append, List.length_replicate, List.getElem_replicate]
  split_ifs <;> first | rfl | omega | (congr 1; omega)

theorem bitsToOctets_eq (B : Vector Bool (8 * n)) : (bitsToOctets B).toList = bytesOfBitsMsb B :=
  bitsOfBytesMsb_inj (by
    rw [← octetsToBits_eq, octetsToBits_bitsToOctets, bitsOfBytesMsb_bytesOfBitsMsb, ceilDiv_octets]; simp)

theorem bitsToOctets_octetsToBits (M : Vector Byte n) : (bitsToOctets (octetsToBits M)).toList = M :=
  bitsOfBytesMsb_inj (by rw [bitsToOctets_eq, bitsOfBytesMsb_bytesOfBitsMsb, octetsToBits_eq])

theorem octetsToInteger_bitsToOctets (B : Vector Bool n) : octetsToInteger (bitsToOctets B) = natOfBitsMsb B := by
  have (k : ℕ) : natOfBitsLsb (.replicate k false) = 0 := by induction k <;> simp_all [natOfBitsLsb, List.replicate_succ]
  rw [octetsToInteger, ← natOfBitsMsb_bitsOfBytesMsb, ← octetsToBits_eq, octetsToBits_bitsToOctets]
  simp [natOfBitsMsb, natOfBitsLsb_append, this]

/-! ## 2.3.5 to 2.3.9 -/

theorem octetsToInteger_eq (M : Bytes) :
    octetsToInteger M = ∑ i : Fin M.length, 2 ^ (8 * (M.length - 1 - i)) * M[i].toNat := by
  simp [octetsToInteger, natOfBytesBE_eq, pow_mul, mul_comm]

theorem octetsToInteger_integerToOctets (x l h) : octetsToInteger (integerToOctets x l h) = x := natOfBytesBE_bytesBE _

private theorem testBit_octetsToInteger (M : Vector Byte n) (i : ℕ) :
    (octetsToInteger M).testBit i = if h : i < 8 * n then M[n - 1 - i / 8].getMsbD (7 - i % 8) else false := by
  rw [octetsToInteger, natOfBytesBE, ← natOfBitsLsb_bitsOfBytesLsb, testBit_natOfBitsLsb, getElem?_bitsOfBytesLsb]
  split_ifs with h
  · simp [show i / 8 < n by omega, BitVec.getMsbD, show 7 - i % 8 < 8 by omega, show 7 - (7 - i % 8) = i % 8 by omega]
  · simp [show n ≤ i / 8 by omega]

theorem octetsToInteger_lt (M : Vector Byte n) : octetsToInteger M < 2 ^ (8 * n) :=
  Nat.lt_pow_two_of_testBit _ fun i h => by rw [testBit_octetsToInteger, dif_no (by omega)]

theorem octetsToInteger_injective {M M' : Vector Byte n} (e : octetsToInteger M = octetsToInteger M') : M = M' := by
  ext i hi j hj
  have := congrArg (·.testBit (8 * (n - 1 - i) + j)) e
  simp only [testBit_octetsToInteger, dif_yes (show 8 * (n - 1 - i) + j < 8 * n by omega),
    show n - 1 - (8 * (n - 1 - i) + j) / 8 = i by omega, show (8 * (n - 1 - i) + j) % 8 = j by omega] at this
  simpa [BitVec.getMsbD, show 7 - j < 8 by omega, show 7 - (7 - j) = j by omega, hj] using this

theorem integerToOctets_octetsToInteger (M : Vector Byte n) :
    integerToOctets (octetsToInteger M) n (octetsToInteger_lt M) = M :=
  octetsToInteger_injective (octetsToInteger_integerToOctets ..)

/-- For both kinds of field, 2.3.5 is 2.3.9 followed by 2.3.7. -/
theorem octetsToInteger_elementToOctets (a : K) : octetsToInteger (elementToOctets a) = elementToInteger a := by
  cases K with
  | prime => exact octetsToInteger_integerToOctets ..
  | binary m r odd =>
    refine Nat.eq_of_testBit_eq fun i => ?_
    rw [testBit_octetsToInteger]
    split_ifs with h
    · simp only [elementToOctets, Vector.getElem_ofFn, getMsbD_octet _ _ (show 7 - i % 8 < 8 by omega)]
      congr 1; omega
    · exact (Nat.testBit_lt_two_pow ((Fq.val_lt a).trans_le ((q_le _).trans (Nat.pow_le_pow_right two_pos (by omega))))).symm

theorem elementToOctets_eq (a : K) :
    elementToOctets a = integerToOctets (elementToInteger a) (mlen K) ((Fq.val_lt a).trans_le (q_le K)) :=
  octetsToInteger_injective ((octetsToInteger_elementToOctets a).trans (octetsToInteger_integerToOctets ..).symm)

private theorem binary_eq {m l : ℕ} (M : Vector Byte l) (pos : 0 < l) (h₁ : m ≤ 8 * l) (h₂ : 8 * l < m + 8) :
    (if ∀ j < 8 * l - m, ¬M[0].getMsbD j then
      some (BitVec.ofNat m (natOfBitsLsb (Vector.ofFn fun i : Fin m => M[l - 1 - i / 8].getMsbD (7 + 8 * (i / 8) - i))))
    else none) = if h : octetsToInteger M < 2 ^ m then some (.ofNatLT _ h) else none := by
  have iff : (∀ j < 8 * l - m, ¬M[0].getMsbD j) ↔ octetsToInteger M < 2 ^ m := by
    refine ⟨fun h => Nat.lt_pow_two_of_testBit _ fun i hi => ?_, fun h j hj => ?_⟩
    · rw [testBit_octetsToInteger]; split_ifs
      · simpa [show l - 1 - i / 8 = 0 by omega] using h (7 - i % 8) (by omega)
      · rfl
    · have := Nat.testBit_lt_two_pow (h.trans_le (Nat.pow_le_pow_right two_pos (show m ≤ 8 * l - 1 - j by omega)))
      rw [testBit_octetsToInteger, dif_yes (by omega)] at this
      simpa [show l - 1 - (8 * l - 1 - j) / 8 = 0 by omega, show 7 - (8 * l - 1 - j) % 8 = j by omega] using this
  simp only [iff]
  split_ifs
  · congr 1; ext i hi
    simp [← BitVec.getLsbD_eq_getElem, BitVec.getLsbD_ofNat, testBit_natOfBitsLsb, testBit_octetsToInteger, hi, show i < 8 * l by omega,
      show 7 + 8 * (i / 8) - i = 7 - i % 8 by omega]
  · rfl

theorem octetsToElement_eq (M : Vector Byte (mlen K)) : octetsToElement K M = K.ofNat? (octetsToInteger M) := by
  cases K with
  | prime => rfl
  | binary m r odd =>
    have : m ≤ 8 * mlen (.binary m r odd) ∧ 8 * mlen (.binary m r odd) < m + 8 := by
      simp only [mlen, Fq.q, clog2_two_pow, ceilDiv]; omega
    refine .trans (if_congr ?_ ?_ rfl) (binary_eq M (by omega) this.1 this.2)
    · simp only [Fin.getElem_fin, bit _ _ (Fin.isLt _), Bool.not_eq_true]
      exact ⟨fun h j hj => h ⟨j, by omega⟩ hj, fun h j hj => h j hj⟩
    · simp only [bit]; rfl

theorem octetsToElement_eq_some_iff {M : Vector Byte (mlen K)} {a : K} :
    octetsToElement K M = some a ↔ elementToOctets a = M := by
  rw [octetsToElement_eq, Fq.ofNat?_eq_some]
  exact ⟨fun e => octetsToInteger_injective ((octetsToInteger_elementToOctets a).trans e.symm),
    fun e => e ▸ octetsToInteger_elementToOctets a⟩

theorem octetsToElement_elementToOctets (a : K) : octetsToElement K (elementToOctets a) = some a :=
  octetsToElement_eq_some_iff.2 rfl

theorem elementToOctets_injective : Function.Injective (elementToOctets (K := K)) := fun a b e =>
  Option.some.inj (by rw [← octetsToElement_elementToOctets, e, octetsToElement_elementToOctets])

theorem elementToInteger_eq {m r odd} (a : GF2 m r) :
    elementToInteger (K := .binary m r odd) a = ∑ i : Fin m, 2 ^ i.val * (BitVec.getLsbD a i).toNat :=
  ((natOfBitsLsb_bitsLsb (n := m) a).symm.trans (natOfBitsLsb_eq _)).trans
    (Fintype.sum_equiv (finCongr (by simp)) _ _ fun ⟨i, h⟩ => by simp [bitsLsb]; exact mul_comm ..)

/-! ## 2.3.3, 2.3.4 -/

theorem length_pointToOctets (c : Bool) (P : Point K) : (pointToOctets c P).length =
    if P = none then 1 else if c then mlen K + 1 else 2 * mlen K + 1 := by
  rcases P with _ | P <;> cases c <;> simp [pointToOctets]; omega

variable [K.Valid] (E : Curve K)

theorem mlen_pos : 0 < mlen K := by
  have : 1 < K.q := Fq.card (K := K) ▸ Fintype.one_lt_card
  have := le_ceilDiv_mul (clog2 K.q) 8
  unfold mlen clog2 at *; grind

/-- The bit `ỹ` is ignored for a point that is its own negative. -/
theorem recoverY_eq_some_iff {x y : K} {t : Fin 2} : recoverY E x t = some y ↔
    E.OnCurve (some (x, y)) ∧ (compressedY (x, y) = t ∨ Curve.neg (some (x, y)) = some (x, y)) := by
  cases K with
  | prime p =>
    have := Fq.Valid.oddPrime ‹_›
    have neg : -y = y ↔ y = 0 := by rw [neg_eq_iff_add_eq_zero, ← two_mul, mul_eq_zero_iff_left GF.two_ne_zero']
    have pick (β : GF p) : (if β.val mod 2 = t then β else -β) = y ↔ (y = β ∨ y = -β) ∧ (y.val mod 2 = t ∨ y = 0) := by
      rcases eq_or_ne β 0 with rfl | h
      · simp; grind
      · have := (Sp800186.val_neg_mod_two h).2; have := neg_ne_zero.2 h
        split_ifs <;> grind
    simp only [recoverY, Curve.OnCurve, Weierstrass.OnCurve, compressedY, Curve.neg, Weierstrass.neg, Option.bind_eq_bind,
      Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.mk.injEq, true_and, neg, pick]
    constructor
    · rintro ⟨β, e, h, h'⟩
      exact ⟨by rw [← Sp800186.sqrt_sound e]; rcases h with rfl | rfl <;> ring, h'⟩
    · rintro ⟨h, h'⟩
      obtain ⟨β, e⟩ := Option.ne_none_iff_exists'.1 (mt Sp800186.sqrt_eq_none_iff.1 (not_not.2 ⟨y, h.symm.trans (sq y)⟩))
      exact ⟨β, e, sq_eq_sq_iff_eq_or_eq_neg.1 (h.trans (Sp800186.sqrt_sound e).symm), h'⟩
  | binary m r odd =>
    have := Fq.Valid.irreducible ‹_›
    simp only [recoverY, Curve.OnCurve, BinaryWeierstrass.OnCurve, compressedY, Curve.neg, BinaryWeierstrass.neg,
      Option.some.injEq, Prod.mk.injEq, true_and, add_eq_right]
    split_ifs with hx
    · subst hx
      have := GF2.sq_pow E.b
      simp only [Option.pure_def, Option.some.injEq]; grind
    obtain ⟨z', rfl⟩ : ∃ z', y = x * z' := ⟨y / x, by field_simp⟩
    have eqn : (x * z') ^ 2 + x * (x * z') = x ^ 3 + E.a * x ^ 2 + E.b ↔ z' ^ 2 + z' = x + E.a + E.b * x⁻¹ ^ 2 := by
      rw [← mul_right_inj' (pow_ne_zero 2 hx) (b := _ + z')]; congr! 1 <;> field_simp
    have parity (z : GF2 m r) : (z + 1).val mod 2 ≠ z.val mod 2 := by
      have := GF2.val_add_one z; rw [Ne, Fin.ext_iff, val_mod, val_mod]; omega
    have pick (z : GF2 m r) : (if z.val mod 2 = t then x * z else x * (z + 1)) = x * z' ↔
        (z' = z ∨ z' = z + 1) ∧ z'.val mod 2 = t := by
      have := parity z; split_ifs <;> rw [mul_right_inj' hx] <;> grind
    simp only [eqn, hx, or_false, mul_right_comm x z', mul_inv_cancel₀ hx, one_mul, Option.bind_eq_bind,
      Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, pick]
    constructor
    · rintro ⟨z, e, h, h'⟩
      exact ⟨by rw [← Sp800186.solveQuadratic_sound e]; rcases h with rfl | rfl <;> grind, h'⟩
    · rintro ⟨h, h'⟩
      obtain ⟨z, e⟩ := Option.ne_none_iff_exists'.1 (mt (Sp800186.solveQuadratic_eq_none_iff ..).1 (not_not.2 ⟨_, h⟩))
      have := Sp800186.solveQuadratic_sound e
      exact ⟨z, e, by grind, h'⟩

/-- The strings that convert to `P` are its two encodings, and for a point that is its own negative also the
compressed form with the other first octet. -/
theorem octetsToPoint_eq_some_iff {M : Bytes} {P : Point K} : octetsToPoint E M = some P ↔ E.OnCurve P ∧
    (M = pointToOctets true P ∨ M = pointToOctets false P ∨ ∃ x y, P = some (x, y) ∧ Curve.neg P = P ∧
      (M = 0x02 :: elementToOctets x ∨ M = 0x03 :: elementToOctets x)) := by
  have pos := mlen_pos (K := K)
  have none : E.OnCurve none := by cases K <;> trivial
  have vec {α l} (X : Vector α l) (Y : List α) (h) : X = rightmost l Y h ↔ X.toList = Y.drop (Y.length - l) := by
    rw [← Vector.toList_inj, rightmost, toList_first, List.take_of_length_le (by simp; omega)]
  unfold octetsToPoint
  split_ifs with h₁ h₂ h₃
  · subst h₁
    rcases P with _ | ⟨x, y⟩ <;> simp [pointToOctets, none]
    grind
  · obtain _ | ⟨Y, X⟩ := M; · simp at h₂
    have hX : X.length = mlen K := by simpa using h₂
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, octetsToElement_eq_some_iff, vec,
      List.getElem_cons_zero, Option.pure_def, h₂, Nat.add_sub_cancel_left, List.drop_succ_cons,
      List.drop_zero]
    constructor
    · rintro ⟨x, rfl, e⟩
      split_ifs at e <;> simp [Option.bind_eq_some_iff, recoverY_eq_some_iff] at e <;>
        obtain ⟨y, ⟨h, h'⟩, rfl⟩ := e <;> rcases h' with h' | h' <;> simp_all [pointToOctets]
    · rcases P with _ | ⟨x, y⟩
      · simp_all [pointToOctets]
      rintro ⟨h, e | e | ⟨_, _, ⟨⟩, n, e | e⟩⟩ <;> cases e
      · refine ⟨x, rfl, ?_⟩
        obtain e | e : compressedY (x, y) = 0 ∨ compressedY (x, y) = 1 := by omega
        all_goals simp [e, Option.bind_eq_some_iff, recoverY_eq_some_iff, h]
      · simp at hX; omega
      all_goals exact ⟨x, rfl, by simp [Option.bind_eq_some_iff, recoverY_eq_some_iff, h, n]⟩
  · obtain _ | ⟨W, X⟩ := M; · simp at h₃
    have hX : X.length = 2 * mlen K := by simpa using h₃
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, octetsToElement_eq_some_iff, vec, ← Vector.toList_inj,
      toList_first, List.getElem_cons_zero, Option.pure_def, Option.some.injEq, h₃, List.tail_cons,
      show 2 * mlen K + 1 - mlen K = mlen K + 1 by omega, List.drop_succ_cons]
    constructor
    · rintro ⟨_, hW, x, hx, y, hy, _, h, rfl⟩
      simp_all [pointToOctets, guard]
    · rcases P with _ | ⟨x, y⟩
      · simp_all [pointToOctets]
      rintro ⟨h, e | e | ⟨_, _, ⟨⟩, n, e | e⟩⟩ <;> cases e <;> first | (simp at hX; omega) | skip
      exact ⟨(), rfl, x, by simp, y, by simp, (), by simp [guard, h], rfl⟩
  · simp only [false_iff, not_and]
    rintro - (rfl | rfl | ⟨_, _, -, -, rfl | rfl⟩) <;> rcases P with _ | P <;> simp_all [pointToOctets]
    omega

theorem octetsToPoint_pointToOctets (c : Bool) {P : Point K} (h : E.OnCurve P) :
    octetsToPoint E (pointToOctets c P) = some P :=
  (octetsToPoint_eq_some_iff E).2 ⟨h, by cases c <;> simp⟩

theorem octetsToPoint_onCurve {M P} (h : octetsToPoint E M = some P) : E.OnCurve P :=
  ((octetsToPoint_eq_some_iff E).1 h).1

/-! ## SP 800-186, D.2 -/

/-- The two documents compress alike. They decompress alike, except that SP 800-186 refuses the bit 1 for a point that is
its own negative. -/
theorem compress_eq_prime {p} [NeZero p] (P : GF p × GF p) :
    Sp800186.compressPrime (some P) = some (P.1, compressedY (K := .prime p) P) := rfl

theorem compress_eq_binary {m r odd} (P : GF2 m r × GF2 m r) :
    Sp800186.compressBinary (some P) = some (P.1, compressedY (K := .binary m r odd) P) := by
  simp only [Sp800186.compressBinary, compressedY]; split <;> rfl

theorem decompress_eq_prime {p} [NeZero p] [GF.OddPrime p] (E : Curve (.prime p)) (x : GF p) (t : Fin 2) :
    Sp800186.decompressPrime E.weierstrass (some (x, t)) =
      (recoverY E x t).bind fun y => if y = 0 ∧ t = 1 then none else some (some (x, y)) := by
  simp only [Sp800186.decompressPrime, recoverY]
  cases Sp800186.sqrt (p := p) _ <;> simp [eq_comm (a := t)]
  split_ifs <;> simp_all

theorem decompress_eq_binary {m r odd} [Fact (Irreducible (modulus r))] (E : Curve (.binary m r odd)) (x : GF2 m r)
    (t : Fin 2) : Sp800186.decompressBinary E.binaryWeierstrass (some (x, t)) odd =
      (recoverY E x t).bind fun y => if x = 0 ∧ t = 1 then none else some (some (x, y)) := by
  simp only [Sp800186.decompressBinary, recoverY, Sp800186.binarySqrt, div_eq_mul_inv, ← inv_pow]
  by_cases h : x = 0
  · simp [h]
  · cases Sp800186.solveQuadratic .. <;> simp [h, eq_comm (a := t)]
    split_ifs <;> simp [mul_comm]

/-! ## The rules of addition -/

/-- 2.2.1, rules 1 to 5. -/
theorem rules_prime {p} [NeZero p] [GF.OddPrime p] (E : Curve (.prime p)) (x₁ y₁ x₂ y₂ : GF p) :
    E.add none none = none ∧
    (E.add (some (x₁, y₁)) none = some (x₁, y₁) ∧ E.add none (some (x₁, y₁)) = some (x₁, y₁)) ∧
    E.add (some (x₁, y₁)) (some (x₁, -y₁)) = none ∧
    (x₁ ≠ x₂ → E.add (some (x₁, y₁)) (some (x₂, y₂)) =
      let l := (y₂ - y₁) / (x₂ - x₁); let x₃ := l ^ 2 - x₁ - x₂; some (x₃, l * (x₁ - x₃) - y₁)) ∧
    (y₁ ≠ 0 → E.add (some (x₁, y₁)) (some (x₁, y₁)) =
      let l := (3 * x₁ ^ 2 + E.a) / (2 * y₁); let x₃ := l ^ 2 - 2 * x₁; some (x₃, l * (x₁ - x₃) - y₁)) := by
  refine ⟨rfl, ⟨rfl, rfl⟩, by simp [Curve.add, Weierstrass.add], fun h => by simp [Curve.add, Weierstrass.add, h], fun h => ?_⟩
  have : y₁ ≠ -y₁ := by rwa [Ne, eq_neg_iff_add_eq_zero, ← two_mul, mul_eq_zero_iff_left GF.two_ne_zero']
  simp [Curve.add, Weierstrass.add, this, sub_sub, two_mul x₁]

/-- 2.2.2, rules 1 to 5. -/
theorem rules_binary {m r odd} [Fact (Irreducible (modulus r))] (E : Curve (.binary m r odd)) (x₁ y₁ x₂ y₂ : GF2 m r) :
    E.add none none = none ∧
    (E.add (some (x₁, y₁)) none = some (x₁, y₁) ∧ E.add none (some (x₁, y₁)) = some (x₁, y₁)) ∧
    E.add (some (x₁, y₁)) (some (x₁, x₁ + y₁)) = none ∧
    (x₁ ≠ x₂ → E.add (some (x₁, y₁)) (some (x₂, y₂)) =
      let l := (y₁ + y₂) / (x₁ + x₂); let x₃ := l ^ 2 + l + x₁ + x₂ + E.a; some (x₃, l * (x₁ + x₃) + x₃ + y₁)) ∧
    (x₁ ≠ 0 → E.add (some (x₁, y₁)) (some (x₁, y₁)) =
      let l := x₁ + y₁ / x₁; let x₃ := l ^ 2 + l + E.a; some (x₃, x₁ ^ 2 + (l + 1) * x₃)) :=
  ⟨rfl, ⟨rfl, rfl⟩, by simp [Curve.add, BinaryWeierstrass.add], E.binaryWeierstrass.add_of_ne, E.binaryWeierstrass.add_self⟩

/-- 2.2.1, 2.2.2: `k P` is `P` added to itself `k` times. -/
theorem mul_succ [E.Smooth] {P} (h : E.OnCurve P) (k : ℕ) : E.mul 0 P = none ∧ E.mul (k + 1) P = E.add (E.mul k P) P := by
  simp only [← Curve.Point.val_nsmul _ ⟨P, h⟩, zero_nsmul, succ_nsmul, Curve.Point.val_add, Curve.Point.val_zero, and_self]

/-- 2.1.2: the polynomials of Table 1 are irreducible and of degree `m`. -/
theorem table1_irreducible : ∀ e ∈ table1, e.2 = 2 ^ e.1 + (BitVec.ofNat e.1 e.2).toNat ∧
    Irreducible (modulus (.ofNat e.1 e.2)) := by
  have of {m f} (r : BitVec m) [h : Fact (Irreducible (modulus r))] (e : f = 2 ^ m + (BitVec.ofNat m f).toNat ∧ .ofNat m f = r) :
      f = 2 ^ m + (BitVec.ofNat m f).toNat ∧ Irreducible (modulus (.ofNat m f)) := ⟨e.1, e.2 ▸ h.out⟩
  simp only [table1, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  exact ⟨@of _ _ _ irreducible163 (by decide +kernel), @of _ _ _ irreducible233 (by decide +kernel),
    @of _ _ _ irreducible239 (by decide +kernel), @of _ _ _ irreducible239' (by decide +kernel),
    @of _ _ _ irreducible283 (by decide +kernel), @of _ _ _ irreducible409 (by decide +kernel),
    @of _ _ _ irreducible571 (by decide +kernel)⟩

end Standards.Sec1
