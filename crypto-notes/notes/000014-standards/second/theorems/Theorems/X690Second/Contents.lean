import Theorems.X690Second.Octets
import Mathlib.Tactic.LinearCombination

/-! X.690: the contents octets under the distinguished rules. -/
namespace Standards.X690Second.Mathematics

theorem boolean_iff {b c} : BooleanContents .distinguished b c ↔ c = [if b then 0xff else 0] := by
  cases b <;> simp [BooleanContents]

/-- 8.3.3: the two's complement number is the unsigned number, less `256^n` if bit 8 of the first octet is one. -/
theorem signed_cons (o : Byte) (s : Bytes) :
    signed (o :: s) = number 8 (o :: s) - bits 8 8 o * 256 ^ (s.length + 1) := by
  have : (o.toNat : ℤ) = (o.toNat % 128 : ℕ) + 128 * (o.toNat / 128 : ℕ) := by omega
  simp only [signed, number_cons, bits_71, bits_88, bits_81]; push_cast at *; rw [pow_succ]
  linear_combination (-(256 : ℤ) ^ s.length) * this

theorem signed_range (o : Byte) (s : Bytes) :
    -256 ^ (s.length + 1) ≤ 2 * signed (o :: s) ∧ 2 * signed (o :: s) < 256 ^ (s.length + 1) := by
  have h : (number 8 s : ℤ) < 256 ^ s.length := by exact_mod_cast number_lt 8 s
  have := o.isLt
  have : -128 ≤ (bits 7 1 o - 128 * bits 8 8 o : ℤ) ∧ (bits 7 1 o - 128 * bits 8 8 o : ℤ) ≤ 127 := by
    simp only [bits_71, bits_88]; omega
  have : (0 : ℤ) < 256 ^ s.length := by positivity
  simp only [signed, pow_succ]; constructor <;> nlinarith [Int.natCast_nonneg (number 8 s)]

/-- 8.3.2: the first nine bits differ if and only if one octet less does not hold the number. -/
theorem nine_bits (a b : Byte) (s : Bytes) : (¬(a = 0xff ∧ bits 8 8 b = 1) ∧ ¬(a = 0 ∧ bits 8 8 b = 0)) ↔
    ¬(-256 ^ (s.length + 1) ≤ 2 * signed (a :: b :: s) ∧ 2 * signed (a :: b :: s) < 256 ^ (s.length + 1)) := by
  have h : (number 8 s : ℤ) < 256 ^ s.length := by exact_mod_cast number_lt 8 s
  have pos : (0 : ℤ) < 256 ^ s.length := by positivity
  have e : signed (a :: b :: s) =
      ((bits 7 1 a - 128 * bits 8 8 a : ℤ) * 256 + b.toNat) * 256 ^ s.length + number 8 s := by
    simp only [signed, number_cons, bits_81, List.length_cons]; push_cast; ring
  have key (m : ℤ) : (-256 ^ (s.length + 1) ≤ 2 * (m * 256 ^ s.length + number 8 s) ∧
      2 * (m * 256 ^ s.length + number 8 s) < 256 ^ (s.length + 1)) ↔ -128 ≤ m ∧ m ≤ 127 := by
    have := Int.natCast_nonneg (number 8 s)
    rw [pow_succ]
    exact ⟨fun ⟨h₁, h₂⟩ => ⟨by nlinarith, by nlinarith⟩, fun ⟨h₁, h₂⟩ => ⟨by nlinarith, by nlinarith⟩⟩
  have := a.isLt
  have := b.isLt
  rw [e, key]; simp [bits_71, bits_88, ← BitVec.toNat_inj]; omega

theorem places_integer {z : ℤ} {k : ℕ} (hk : 0 < k) :
    places 8 (2 * (max z (-z - 1)).toNat) ≤ k ↔ -256 ^ k ≤ 2 * z ∧ 2 * z < 256 ^ k := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  rw [places_le_iff (by decide) hk]; zify; norm_num only; rw [pow_succ]; omega

theorem signed_integerContents (z : ℤ) : signed (integerContents z) = z := by
  have ⟨h₁, h₂⟩ := (places_integer (places_pos ..)).1 (le_refl (places 8 (2 * (max z (-z - 1)).toNat)))
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (places_pos 8 (2 * (max z (-z - 1)).toNat)).ne'
  have pos : (0 : ℤ) < 256 ^ (k + 1) := by positivity
  have n := number_base256 (k + 1) (z % 256 ^ (k + 1)).toNat
  rw [hk] at h₁ h₂; rw [integerContents, hk, base256_succ]; rw [base256_succ] at n
  have ⟨r₁, r₂⟩ := signed_range (.ofNat 8 ((z % 256 ^ (k + 1)).toNat / 256 ^ k)) (base256 k (z % 256 ^ (k + 1)).toNat)
  have e := signed_cons (.ofNat 8 ((z % 256 ^ (k + 1)).toNat / 256 ^ k)) (base256 k (z % 256 ^ (k + 1)).toNat)
  rw [length_base256] at *; rw [n] at e; push_cast at e
  rw [Int.toNat_of_nonneg (Int.emod_nonneg _ pos.ne'), Int.emod_emod] at e
  generalize signed _ = y at *
  have d : (256 : ℤ) ^ (k + 1) ∣ y - z := by
    rw [e, sub_right_comm]; exact dvd_sub (Int.dvd_sub_self_of_emod_eq rfl) (Dvd.intro_left _ rfl)
  exact sub_eq_zero.1 (Int.eq_zero_of_abs_lt_dvd d (abs_lt.2 ⟨by omega, by omega⟩))

theorem eq_of_signed {x y : Bytes} (l : x.length = y.length) (h : signed x = signed y) : x = y := by
  match x, y, l with
  | [], [], _ => rfl
  | a :: x, b :: y, l =>
    have hx : (number 8 (a :: x) : ℤ) < 256 ^ (a :: x).length := by exact_mod_cast number_lt 8 (a :: x)
    have hy : (number 8 (b :: y) : ℤ) < 256 ^ (b :: y).length := by exact_mod_cast number_lt 8 (b :: y)
    have bit (o : Byte) : bits 8 8 o = 0 ∨ bits 8 8 o = 1 := by have := o.isLt; rw [bits_88]; omega
    refine eq_of_number l ?_
    simp only [signed_cons, List.length_cons] at h l hx hy; rw [l] at h hx
    rcases bit a with e | e <;> rcases bit b with e' | e' <;> rw [e, e'] at h <;> omega

/-- 8.3: the sender has no option. -/
theorem integer_iff {z c} : IntegerContents z c ↔ c = integerContents z := by
  have length (z) : (integerContents z).length = places 8 (2 * (max z (-z - 1)).toNat) := length_base256 ..
  constructor
  · rintro ⟨h, rfl, nine⟩
    refine eq_of_signed ?_ (signed_integerContents _).symm
    match c, h with
    | [a], _ => have := (places_integer (k := 1) one_pos).2 (signed_range a []); have := places_pos 8; grind
    | a :: b :: s, _ =>
      have := (places_integer (by simp)).2 (signed_range a (b :: s))
      have := (places_integer (by simp)).not.2 ((nine_bits a b s).1 (nine _ _ _ rfl))
      simp [length] at *; omega
  · rintro rfl
    refine ⟨fun h => ?_, signed_integerContents z, fun a b s e => ?_⟩
    · have := places_pos 8; have := length z; grind
    · have := length z
      rw [nine_bits a b s, ← e, signed_integerContents, ← places_integer (by simp), ← this, e]; simp

/-- The note to 8.3.2. -/
theorem integer_shortest {c : Bytes} (h : c ≠ []) : (integerContents (signed c)).length ≤ c.length := by
  obtain ⟨o, s, rfl⟩ := List.exists_cons_of_ne_nil h
  exact (length_base256 ..).trans_le ((places_integer (by simp)).2 (signed_range o s))

theorem usedBits_eq {r v c} (h : BitContents r v c) : usedBits c = v := by
  obtain ⟨i, s, u, rfl, e, hi, -⟩ := h
  have := congrArg List.length e
  simp at this; simp [usedBits, e, hi, this]

theorem bit_iff {v c} : BitContents .distinguished v c ↔ c = bitContents v := by
  have spec : BitContents .distinguished v (bitContents v) := by
    have := le_ceilDiv_mul v.length 8
    have : 8 * ceilDiv v.length 8 - v.length ≤ 7 := by simp [ceilDiv]; omega
    refine ⟨_, _, List.replicate (8 * ceilDiv v.length 8 - v.length) 0, rfl, ?_, by simp; omega, by simpa, by simp⟩
    rw [bitsOfBytesMsb_bytesOfBitsMsb, toList_first, List.take_append, List.take_of_length_le (by omega)]
    rw [Vector.toList_replicate, List.take_replicate, min_eq_left this]
  refine ⟨?_, fun h => h ▸ spec⟩
  obtain ⟨j, t, w, e', ht, hj, hw, zw⟩ := spec
  rintro ⟨i, s, u, rfl, hs, hi, hu, zu⟩
  have l₁ := congrArg List.length hs
  have l₂ := congrArg List.length ht
  have l : u.length = w.length := by simp at l₁ l₂; omega
  obtain rfl : u = w := by
    rw [List.eq_replicate_iff.2 ⟨rfl, zu rfl⟩, List.eq_replicate_iff.2 ⟨rfl, zw rfl⟩, l]
  rw [e', bitsOfBytesMsb_inj (hs.trans ht.symm), BitVec.eq_of_toNat_eq (hi.trans hj.symm)]

/-- 8.6.2.3 follows from the clauses before it. -/
theorem bit_nil {r c} (h : BitContents r [] c) : c = [0] := by
  obtain ⟨i, s, u, rfl, e, hi, hu, -⟩ := h
  have := congrArg List.length e
  simp at this
  rw [List.length_eq_zero_iff.1 (show s.length = 0 by omega), show i = 0 from BitVec.eq_of_toNat_eq (by simp; omega)]

/-- 10.2. -/
theorem segmented_iff {γ : Type} {n k} {C : List γ → Bytes → Prop} {v e} :
    Segmented .distinguished n k C v e ↔ ∃ c, e = ⟨universal n, .primitive, c⟩ ∧ C v c :=
  ⟨by rintro (h | ⟨_, ⟨⟩⟩); exact ⟨_, rfl, h⟩, by rintro ⟨c, rfl, h⟩; exact .primitive h⟩

theorem natOfBitsLsb_trimmed (v : ℕ) : natOfBitsLsb (trimmed v) = v :=
  Nat.eq_of_testBit_eq fun i => by
    rw [testBit_natOfBitsLsb, trimmed]
    split
    · simp [*]
    · by_cases h : i < v.log2 + 1
      · simp [h]
      · rw [Nat.testBit_lt_two_pow (Nat.lt_log2_self.trans_le (Nat.pow_le_pow_right two_pos (not_lt.1 h)))]; simp [h]

/-- 11.2.2. -/
theorem trimmed_iff {v : ℕ} {b : Bits} :
    (∀ i, v.testBit i ↔ b[i]? = some 1) ∧ b.getLast? ≠ some 0 ↔ b = trimmed v := by
  have read {b : Bits} {v : ℕ} : (∀ i, v.testBit i ↔ b[i]? = some 1) ↔ natOfBitsLsb b = v := by
    rw [eq_comm, ← (show _ ↔ _ from ⟨Nat.eq_of_testBit_eq, fun h _ => h ▸ rfl⟩)]
    refine forall_congr' fun i => ?_
    rw [testBit_natOfBitsLsb]; rcases b[i]? with _ | _ | _ <;> simp
  have last : (trimmed v).getLast? ≠ some 0 := by
    unfold trimmed; split
    · simp
    · simp [List.range_succ, Nat.testBit_log2, *]
  have le {a b : Bits} (h : natOfBitsLsb a = natOfBitsLsb b) (ha : a.getLast? ≠ some 0) : a.length ≤ b.length := by
    by_contra lt
    have := congrArg (·.testBit (a.length - 1)) h
    simp only [testBit_natOfBitsLsb, ← List.getLast?_eq_getElem?] at this
    rw [List.getElem?_eq_none (by omega)] at this
    cases a using List.reverseRecOn <;> simp_all
  rw [read]
  refine ⟨fun ⟨h, hb⟩ => ?_, fun h => h ▸ ⟨natOfBitsLsb_trimmed v, last⟩⟩
  have h' := h.trans (natOfBitsLsb_trimmed v).symm
  refine List.ext_getElem ((le h' hb).antisymm (le h'.symm last)) fun i h₁ h₂ => ?_
  simpa [testBit_natOfBitsLsb, h₁, h₂] using congrArg (·.testBit i) h'

theorem oid_iff {o c} : OidContents o c ↔ c = o.subidentifiers.flatMap base128 := by
  have (l : List ℕ) (xs) : Pairs Subidentifier l xs ↔ xs = l.map base128 := by
    induction l generalizing xs <;> cases xs <;> simp_all [Pairs, subidentifier_iff]
  simp [OidContents, this, List.flatMap_def]

theorem subidentifiers_chained {s : Bytes} (c : Chained s) (n : ℕ) (x : Bytes) :
    subidentifiers n (s ++ x) = (n * 128 ^ s.length + number 7 s) :: subidentifiers 0 x := by
  induction s generalizing n with
  | nil => exact (not_chained_nil c).elim
  | cons o s ih =>
    rw [chained_cons] at c
    split at c
    · subst s; simp [subidentifiers, c, number, mul_comm]
    · simp [subidentifiers, c.1, ih c.2, number_cons]; ring

theorem subidentifiers_flatMap (l : List ℕ) : subidentifiers 0 (l.flatMap base128) = l := by
  induction l with
  | nil => rfl
  | cons n l ih =>
    have := subidentifier_iff.2 (rfl : base128 n = _)
    simp [subidentifiers_chained this.1, this.2.1, ih]

/-- 8.19.4: every number is the first subidentifier of exactly one pair. -/
theorem subidentifiers_bijective :
    Function.Injective Oid.subidentifiers ∧ ∀ s rest, ∃ o : Oid, o.subidentifiers = s :: rest :=
  ⟨fun ⟨_, _, _, _⟩ ⟨_, _, _, _⟩ h => by simp [Oid.subidentifiers] at h ⊢; exact ⟨by omega, by omega, h.2⟩,
    fun s rest => ⟨⟨min (s / 40) 2, s - min (s / 40) 2 * 40, rest, by omega⟩, by simp [Oid.subidentifiers]; omega⟩⟩

theorem typed_iff {e : Encoding} : Typed .distinguished e ↔ typed e := by
  obtain ⟨⟨c, n⟩, f, x⟩ := e
  have oid : (∃ o, OidContents o x) ↔ x ≠ [] ∧ (subidentifiers 0 x).flatMap base128 = x := by
    simp only [oid_iff]
    constructor
    · rintro ⟨o, rfl⟩; exact ⟨by simp [Oid.subidentifiers, base128, places], by rw [subidentifiers_flatMap]⟩
    · rintro ⟨h, e⟩
      match s : subidentifiers 0 x with
      | [] => simp [s] at e; contradiction
      | a :: l => obtain ⟨o, ho⟩ := subidentifiers_bijective.2 a l; exact ⟨o, by rw [ho, ← s, e]⟩
  have int : (∃ z, IntegerContents z x) ↔ integerContents (signed x) = x :=
    ⟨fun ⟨z, h⟩ => h.2.1 ▸ (integer_iff.1 h).symm, fun h => ⟨_, integer_iff.2 h.symm⟩⟩
  have bit : (∃ v, BitContents .distinguished v x) ↔ bitContents (usedBits x) = x :=
    ⟨fun ⟨z, h⟩ => usedBits_eq h ▸ (bit_iff.1 h).symm, fun h => ⟨_, bit_iff.2 h.symm⟩⟩
  simp only [Typed, typed, oid, int, ← bit, segmented_iff, boolean_iff]
  cases c <;> simp; grind

theorem nested_inv {r e} : Nested r e ↔ Typed r e ∧
    (e.form = .primitive ∨ ∃ es, Series r es e.contents ∧ ∀ e ∈ es, Nested r e) := by
  constructor
  · rintro (h | ⟨es, h, s, n⟩)
    · exact ⟨h, .inl rfl⟩
    · exact ⟨h, .inr ⟨es, s, n⟩⟩
  · obtain ⟨t, _ | _, c⟩ := e
    · exact fun h => .primitive h.1
    · rintro ⟨h, ⟨⟨⟩⟩ | ⟨es, s, n⟩⟩; exact .constructed es h s n

theorem nested_series {x} : nested x ↔ ∃ es, Series .distinguished es x ∧ ∀ e ∈ es, Nested .distinguished e := by
  fun_induction nested x with
  | case1 x h =>
    simp only [decide_eq_true_eq, series_iff]
    constructor
    · rintro rfl; exact ⟨[], rfl, by simp⟩
    · rintro ⟨_ | ⟨e, es⟩, s, -⟩
      · simpa [series, eq_comm] using s
      · obtain ⟨y, z, hy, -, rfl⟩ := series_cons.1 s; rw [next_iff.2 ⟨y, hy, rfl⟩] at h; cases h
  | case2 x e rest h ih₁ ih₂ =>
    obtain ⟨y, hy, rfl⟩ := next_iff.1 h
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, ih₁, ih₂, ← typed_iff]
    rw [← nested_inv]; simp only [series_iff]
    constructor
    · rintro ⟨n, es, s, ns⟩; exact ⟨e :: es, series_cons.2 ⟨_, _, hy, s, rfl⟩, by simpa [n] using ns⟩
    · rintro ⟨_ | ⟨e', es⟩, s, ns⟩
      · have := next_lt h; simp [series] at s; simp [s] at this
      · obtain ⟨y', z, hy', hz, p⟩ := series_cons.1 s
        obtain ⟨rfl, rfl⟩ := octets_prefix hy hy' p
        exact ⟨ns _ (by simp), es, List.append_cancel_left p ▸ hz, fun e he => ns _ (by simp [he])⟩

/-- 8.15. -/
theorem nested_iff {e : Encoding} :
    Nested .distinguished e ↔ typed e ∧ (e.form = .primitive ∨ nested e.contents) := by
  rw [nested_inv, nested_series, typed_iff]

end Standards.X690Second.Mathematics
