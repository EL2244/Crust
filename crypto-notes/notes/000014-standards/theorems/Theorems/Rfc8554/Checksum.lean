import Standards.Rfc8554.Lemmas

/-! Digits, the checksum and its property (9.3). -/
namespace Standards.Rfc8554

theorem example_byte : byte [0x02, 0x04, 0x06, 0x08] 0 = 0x02 ∧ bytes [0x02, 0x04, 0x06, 0x08] 1 2 = #v[0x04, 0x06] := by
  decide

theorem example_coef : coef [0x12, 0x34] 7 1 = 0 ∧ coef [0x12, 0x34] 0 4 = 1 := by decide

/-- `coef(S, i, w)` is made of the bits `w * i` to `w * i + w - 1` of `S`. -/
theorem testBit_coef (S : Bytes) (i w h) (k : Nat) (hk : k < w) :
    (coef S i w h).val.testBit (w - 1 - k) = (bitsOfBytesMsb S)[i * w + k]'(by simp; grind) := by
  have hw := h.1
  rw [getElem_bitsOfBytesMsb, ← BitVec.getLsbD_eq_getElem]
  simp only [coef, byte, Nat.testBit_and, Nat.testBit_two_pow_sub_one, BitVec.testBit_toNat, BitVec.getLsbD_ushiftRight,
    show w - 1 - k < w by omega, decide_true, Bool.true_and]
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  congr 1
  · congr 1; rcases hw with rfl | rfl | rfl | rfl <;> omega
  · rcases hw with rfl | rfl | rfl | rfl <;> omega

private theorem coef_ext {S S' : Bytes} {i i' w h h'} (e : ∀ k (_ : k < w), (bitsOfBytesMsb S)[i * w + k]? =
    (bitsOfBytesMsb S')[i' * w + k]?) : coef S i w h = coef S' i' w h' := by
  refine Fin.ext (Nat.eq_of_testBit_eq fun j => ?_)
  by_cases hj : j < w
  · have := e (w - 1 - j) (by omega)
    rw [List.getElem?_eq_getElem (by simp; grind), ← testBit_coef S i w h _ (by omega),
      List.getElem?_eq_getElem (by simp; grind),
      ← testBit_coef S' i' w h' _ (by omega), show w - 1 - (w - 1 - j) = j by omega] at this
    exact Option.some.inj this
  · have lt (x : Fin (2 ^ w)) : x.val.testBit j = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le x.isLt (Nat.pow_le_pow_right (by omega) (by omega)))
    rw [lt, lt]

/-- The number whose digits in base `b` are `f 0, …, f (k - 1)`, the most significant first. -/
private def value (b : Nat) (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => value b f k * b + f k

private theorem exists_lt_of_value {b f g k} (h : value b f k < value b g k) : ∃ i < k, f i < g i := by
  induction k with
  | zero => simp [value] at h
  | succ k ih =>
    by_cases e : f k < g k
    · exact ⟨k, by omega, e⟩
    · have ⟨i, _, _⟩ := ih (Nat.lt_of_mul_lt_mul_right (a := b) (by simp only [value] at h; omega))
      exact ⟨i, by omega, by omega⟩

private def total (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => total f k + f k

private theorem total_le {f g k} (h : ∀ i < k, f i ≤ g i) :
    total f k ≤ total g k ∧ (total f k = total g k → ∀ i < k, f i = g i) := by
  induction k with
  | zero => simp [total]
  | succ k ih => have := h k (by omega); simp only [total]; grind

namespace LMOTS
variable [P : ParameterSet]

/-- Digit `i` of a string, and zero where there is none. -/
private def digitOf (S : Bytes) (i : Nat) : Nat := if h : _ then coef S i w h else 0

private theorem shape : n * 8 / w * w = 8 * n ∧ n * 8 / w ≤ p ∧ (p - n * 8 / w) * w + ls = 16 ∧
    (2 ^ w - 1) * (n * 8 / w) < 2 ^ ((p - n * 8 / w) * w) := by
  have ⟨_, _, hw, hp, hl, _⟩ := P.valid
  let _ := P.positive
  have hu : B.u n w = n * 8 / w := by simp only [B.u, ceilDiv]; grind
  have hv : B.v n w = p - n * 8 / w := by simp only [B.p] at hp; omega
  have := le_ceilDiv_mul (((2 ^ w - 1) * B.u n w).log2 + 1) w
  refine ⟨by grind, by simp only [B.p] at hp; omega, by simp only [B.ls, hv] at hl; omega, ?_⟩
  rw [← hv, ← hu]
  exact Nat.lt_of_lt_of_le Nat.lt_log2_self (Nat.pow_le_pow_right (by omega) this)

/-- The sum in Algorithm 2. -/
def sum (S : Vector Byte n) : Nat :=
  ((List.finRange (n * 8 / w)).map fun i : Fin _ => 2 ^ w - 1 - (coef S i w digit_defined).val).sum

private theorem sum_eq (S : Vector Byte n) : sum S = total (2 ^ w - 1 - digitOf S ·) (n * 8 / w) := by
  have (k : Nat) (f : Nat → Nat) : ((List.finRange k).map fun i : Fin k => f i).sum = total f k := by
    induction k with
    | zero => rfl
    | succ k ih => simp [List.finRange_succ_last, total, ← ih, Function.comp_def]
  rw [← this, sum]
  congr 2; funext i; rw [digitOf, dif_yes]

/-- 7, B: neither the sum nor the shift loses a bit. -/
theorem toNat_Cksm (S : Vector Byte n) : (Cksm S).toNat = sum S * 2 ^ ls ∧ sum S < 2 ^ (16 - ls) := by
  have ⟨_, _, hl, hs⟩ := shape
  have h₁ : sum S < 2 ^ (16 - ls) := by
    have : total (fun _ => 2 ^ w - 1) (n * 8 / w) = (2 ^ w - 1) * (n * 8 / w) := by
      induction n * 8 / w <;> simp_all [total, Nat.mul_succ]
    have := (total_le (f := (2 ^ w - 1 - digitOf S ·)) (g := fun _ => 2 ^ w - 1) (k := n * 8 / w) (by omega)).1
    rw [sum_eq, show 16 - ls = (p - n * 8 / w) * w by omega]; omega
  have h₂ (l : List (Fin (n * 8 / w))) (s : BitVec 16) :
      l.foldl (fun s (i : Fin _) => s + (2 ^ w - 1) - ((coef S i w digit_defined).val : BitVec 16)) s =
        s + .ofNat 16 (l.map fun i : Fin _ => 2 ^ w - 1 - (coef S i w digit_defined).val).sum := by
    induction l generalizing s with
    | nil => simp
    | cons i l ih =>
      have := (coef S i w digit_defined).isLt
      have e : (2 ^ w : BitVec 16) = .ofNat 16 (2 ^ w - 1 - coef S i w digit_defined + coef S i w digit_defined + 1) := by
        rw [show _ + 1 = 2 ^ w by omega]; induction w <;> simp_all [BitVec.pow_succ, Nat.pow_succ, BitVec.ofNat_mul]
      rw [List.foldl_cons, ih, e, List.map_cons, List.sum_cons]
      simp only [BitVec.ofNat_add, BitVec.natCast_eq_ofNat]; grind
  have h₃ : sum S * 2 ^ ls < 2 ^ 16 := by
    rw [show 16 = 16 - ls + ls by omega, Nat.pow_add]; exact Nat.mul_lt_mul_of_pos_right h₁ (Nat.two_pow_pos _)
  have := Nat.le_mul_of_pos_right (sum S) (Nat.two_pow_pos ls)
  refine ⟨?_, h₁⟩
  simp only [Cksm, List.forIn_pure_yield_eq_foldl, bind_pure_comp, map_pure, Id.run_pure, h₂]
  simp only [BitVec.toNat_shiftLeft, BitVec.ofNat_eq_ofNat, BitVec.zero_add, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  rw [← sum, Nat.mod_eq_of_lt (a := sum S) (by omega), Nat.mod_eq_of_lt h₃]

/-- The first digits of `Q ‖ Cksm(Q)` are those of `Q`. -/
theorem digit_left (Q : Vector Byte n) (i : Fin p) (h : i < n * 8 / w) :
    digit Q i = coef Q i w (digit_defined (by simpa)) := by
  have := shape
  have := Nat.mul_le_mul_right w (show i + 1 ≤ n * 8 / w from h)
  refine congrArg Fin.val (coef_ext fun k hk => ?_)
  rw [bitsOfBytesMsb_append, List.getElem?_append_left (by simp; grind)]

/-- 4.4, B: the other digits are those of the sum, so that they use no bit that the shift has set to zero. -/
theorem digit_right (Q : Vector Byte n) (i : Fin p) (h : n * 8 / w ≤ i) :
    digit Q i = sum Q / 2 ^ ((p - 1 - i) * w) % 2 ^ w := by
  have ⟨_, _, hl, _⟩ := shape
  obtain ⟨a, ha⟩ : ∃ a, i = n * 8 / w + a := ⟨i - n * 8 / w, by omega⟩
  obtain ⟨b, hb⟩ : ∃ b, p - n * 8 / w = a + 1 + b := ⟨p - 1 - i, by omega⟩
  refine Nat.eq_of_testBit_eq fun j => ?_
  rw [Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow, show p - 1 - i = b by omega]
  by_cases hj : j < w
  · have := testBit_coef (Q ++ u16str (Cksm Q).toFin) i w digit_defined (w - 1 - j) (by omega)
    rw [show w - 1 - (w - 1 - j) = j by omega] at this
    rw [digit, this]
    simp only [bitsOfBytesMsb_append, u16str, bitsOfBytesMsb_bytesBE]
    rw [List.getElem_append_right (by simp; grind)]
    simp only [Vector.getElem_toList, getElem_bitsMsb, ← BitVec.getLsbD_eq_getElem, ← BitVec.testBit_toNat,
      BitVec.toNat_ofNatLT, BitVec.val_toFin, (toNat_Cksm Q).1, Nat.testBit_mul_two_pow, length_bitsOfBytesMsb,
      Vector.length_toList, hj, decide_true, Bool.true_and]
    rw [decide_eq_true (by grind), Bool.true_and]; congr 1; grind
  · simpa [hj, digit] using Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (Fin.isLt _)
      (Nat.pow_le_pow_right (by omega) (show w ≤ j by omega)))

/-- 9.3: the digits for another digest are not all at least those for `Q`, so that advancing along the chains of a
signature does not give another. -/
theorem exists_digit_lt {Q Q' : Vector Byte n} (h : Q ≠ Q') : ∃ i, digit Q' i < digit Q i := by
  have ⟨hu, _, hl, _⟩ := shape
  have := bounds
  have left (Q : Vector Byte n) (i) (hi : i < n * 8 / w) : digitOf Q i = digit Q ⟨i, by omega⟩ := by
    rw [digit_left _ _ hi, digitOf, dif_yes]
  refine Classical.byContradiction fun all => h ?_
  have all (i) : digit Q i ≤ digit Q' i := Nat.le_of_not_lt fun hi => all ⟨i, hi⟩
  have ⟨le, eq⟩ := total_le (f := (2 ^ w - 1 - digitOf Q' ·)) (g := (2 ^ w - 1 - digitOf Q ·)) (k := n * 8 / w)
    fun i hi => by have := all ⟨i, by omega⟩; simp only [left _ i hi]; omega
  rw [← sum_eq, ← sum_eq] at le eq
  -- The sum is the number with the digits of the checksum.
  have val (Q : Vector Byte n) (k) (hk : k ≤ p - n * 8 / w) :
      value (2 ^ w) (fun a => sum Q / 2 ^ ((p - n * 8 / w - 1 - a) * w) % 2 ^ w) k =
        sum Q / 2 ^ ((p - n * 8 / w - k) * w) := by
    induction k with
    | zero => exact (Nat.div_eq_of_lt (by have := (toNat_Cksm Q).2; rwa [show 16 - ls = (p - n * 8 / w - 0) * w by simp; omega] at this)).symm
    | succ k ih =>
      rw [value, ih (by omega), show p - n * 8 / w - k = p - n * 8 / w - (k + 1) + 1 by omega, Nat.succ_mul,
        Nat.pow_add, ← Nat.div_div_eq_div_mul, show p - n * 8 / w - 1 - k = p - n * 8 / w - (k + 1) by omega]
      exact Nat.div_add_mod' ..
  have : ¬sum Q' < sum Q := fun lt => by
    have ⟨a, ha, lt⟩ := exists_lt_of_value (Nat.lt_of_le_of_lt (Nat.le_of_eq (val Q' _ (Nat.le_refl _)))
      (Nat.lt_of_lt_of_le (by simpa using lt) (Nat.le_of_eq (val Q _ (Nat.le_refl _)).symm)))
    have := all ⟨n * 8 / w + a, by omega⟩
    rw [digit_right _ _ (by simp), digit_right _ _ (by simp)] at this
    simp only [show p - 1 - (n * 8 / w + a) = p - n * 8 / w - 1 - a by omega] at this
    omega
  refine Vector.toList_inj.1 (bitsOfBytesMsb_inj (List.ext_getElem (by simp) fun k hk _ => ?_))
  have hw : 0 < w := Nat.pos_of_ne_zero P.positive.out
  have hi : k / w < n * 8 / w := Nat.div_lt_of_lt_mul (by simp at hk; grind)
  have ok (Q : Vector Byte n) := digit_defined (S := Q) (i := k / w) (by simpa)
  have e : coef Q (k / w) w (ok Q) = coef Q' (k / w) w (ok Q') := by
    have := eq (by omega) _ hi
    simp only [digitOf, dif_yes (ok _)] at this
    omega
  have bit (Q : Vector Byte n) := testBit_coef Q (k / w) w (ok Q) (k % w) (Nat.mod_lt _ hw)
  simp only [Nat.div_add_mod'] at bit
  rw [← bit, ← bit, e]

/-- 9.3 as the text puts it: if some digit of the digest rises and none falls, a digit of the checksum falls. -/
theorem exists_checksum_digit_lt {Q Q' : Vector Byte n} (le : ∀ j : Fin p, j < n * 8 / w → digit Q j ≤ digit Q' j)
    (lt : ∃ j, digit Q j < digit Q' j) : ∃ k : Fin p, n * 8 / w ≤ k ∧ digit Q' k < digit Q k := by
  have ⟨k, hk⟩ := exists_digit_lt (Q := Q) (Q' := Q') (by rintro rfl; simp at lt)
  exact ⟨k, Nat.le_of_not_lt fun h => by have := le k h; omega, hk⟩

omit P in
/-- 9.3: a digit can rise and leave the checksum as it is, if another digit falls. -/
theorem example_checksum : let _ := LMOTS_SHA256_N32_W8
    let (Q, Q') := ((0 : Vector Byte 32).set 0 1, (0 : Vector Byte 32).set 1 1)
    digit Q ⟨1, by decide⟩ < digit Q' ⟨1, by decide⟩ ∧ Cksm Q = Cksm Q' := by
  decide +kernel

/-- 7: the sum for a string of zeros. -/
theorem sum_zero : sum 0 = (2 ^ w - 1) * (8 * n / w) := by
  have (i : Fin (n * 8 / w)) : (coef (0 : Vector Byte n) i w digit_defined).val = 0 := by simp [coef, byte]
  simp [sum, this, Nat.mul_comm, List.map_const']

end LMOTS
end Standards.Rfc8554
