import Standards.Sp80090a.Lemmas
import Theorems.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Int.CardIntervalMod
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.Linarith

/-! The examples of section 5, and Appendix A: the sums that the text prints, and the distribution of the random numbers. -/
namespace Standards.Sp80090a
open Finset

theorem symbols : ceilDiv 5 1 = 5 ∧ ceilDiv 53 10 = 6 ∧ (23 mod 7).val = 2 ∧
    (byte 0xc6).toList = [1, 1, 0, 0, 0, 1, 1, 0] := by decide +kernel

/-! ## A.1 to A.4. The element `i` of the text has the index `i - 1`. -/

theorem Bitstring_to_integer_eq (b : Bits) :
    Bitstring_to_integer b = ∑ i : Fin len(b), 2 ^ (len(b) - (i + 1)) * b[i].toNat := by
  simp only [int, natOfBitsMsb_eq, mul_comm, Nat.sub_sub, add_comm]

theorem binary_length_isLeast (x : ℕ) : IsLeast {n | x < 2 ^ n} (binary_length x) := by
  unfold binary_length
  split
  · simp [*, IsLeast]
  · exact ⟨Nat.lt_log2_self, fun n hn => (Nat.log2_lt ‹_›).2 hn⟩

theorem Integer_to_bitstring_iff (n x : ℕ) (h : x < 2 ^ n) (b : Vector Bool n) :
    Integer_to_bitstring n x h = b ↔ x = Bitstring_to_integer b := by
  refine ⟨fun e => by rw [← e]; exact (int_binary ..).symm, fun e => ?_⟩
  rw [← bitsMod_int b, ← show x = int b from e]
  simp only [bitsMod, val_mod]; congr; norm_cast; exact (Nat.mod_eq_of_lt h).symm

theorem Byte_string_to_integer_eq (B : Bytes) :
    Byte_string_to_integer B = ∑ i : Fin B.length, 2 ^ (8 * (B.length - (i + 1))) * B[i].toNat := by
  simp only [Byte_string_to_integer, natOfBytesBE_eq, mul_comm _ (_ ^ _), Nat.sub_sub, add_comm, pow_mul]
  rfl

theorem Integer_to_byte_string_iff (n x : ℕ) (h : x < 2 ^ (8 * n)) (B : Vector Byte n) :
    Integer_to_byte_string n x h = B ↔ x = Byte_string_to_integer B := by
  refine ⟨fun e => by rw [← e]; exact (natOfBytesBE_bytesBE (BitVec.ofNatLT x h)).symm, fun e => ?_⟩
  apply Vector.toList_inj.1 (bitsOfBytesMsb_inj _)
  have := (Integer_to_bitstring_iff _ x h (first _ (bitsOfBytesMsb B))).2
    (by simp [e, List.take_of_length_le, int, natOfBitsMsb_bitsOfBytesMsb, Byte_string_to_integer])
  rw [Integer_to_byte_string, bitsOfBytesMsb_bytesBE]
  exact (congrArg Vector.toList this).trans (by simp [List.take_of_length_le])

/-! ## A.5 -/

theorem shifted_bijective (a b : ℤ) : Set.BijOn (shifted a b) Set.univ (Set.Icc a b) :=
  ⟨fun x _ => by simp [shifted]; omega, fun x _ y _ e => by simp [shifted] at e; omega,
    fun y hy => ⟨⟨(y - a).toNat, by simp at hy; omega⟩, trivial, by have := hy.1; simp only [shifted]; omega⟩⟩

/-- Draw `i` is the first from draw `j` on that fails or gives a number below `r`. -/
def First {m : ℕ} (b : ℕ → Option (Vector Bool m)) (r j i : ℕ) : Prop :=
  j ≤ i ∧ (∀ l, j ≤ l → l < i → ∃ x, b l = some x ∧ r ≤ natOfBitsLsb x) ∧ ∀ x, b i = some x → natOfBitsLsb x < r

private theorem First.step {m r j i : ℕ} {b : ℕ → Option (Vector Bool m)} {x} (e : b j = some x)
    (h : ¬natOfBitsLsb x < r) (f : First b r (j + 1) i) : First b r j i :=
  ⟨by have := f.1; omega, fun l hl hi => if hj : l = j then ⟨x, hj ▸ e, by omega⟩ else f.2.1 l (by omega) hi, f.2.2⟩

private theorem First.skip {α : Type} {m r j i : ℕ} {b : ℕ → Option (Vector Bool m)} {F : ℕ → α}
    (step : ∀ j x, b j = some x → r ≤ natOfBitsLsb x → F j = F (j + 1)) (f : First b r j i) : F j = F i := by
  obtain ⟨hi, h, -⟩ := f
  induction hi using Nat.decreasingInduction with
  | self => rfl
  | of_succ j hj ih => obtain ⟨x, e, hx⟩ := h j le_rfl hj; rw [step j x e hx, ih fun l hl => h l (by omega)]

theorem simple_discard_eq_some (r : ℕ) (b j) (h : 0 < r) (a : Option (Fin r)) : simple_discard r b j h = some a ↔
    ∃ i, First b r j i ∧ (b i).map (natOfBitsLsb ·.toList) = a.map (·.val) := by
  constructor
  · refine simple_discard.partial_correctness r b h
      (fun j a => ∃ i, First b r j i ∧ (b i).map (natOfBitsLsb ·.toList) = a.map (·.val)) ?_ j a
    intro F ih j a e
    dsimp only at e
    split at e <;> rename_i e'
    · exact ⟨j, ⟨le_rfl, by omega, by simp [e']⟩, by simp [e', ← Option.some.inj e]⟩
    split at e
    · exact ⟨j, ⟨le_rfl, by omega, by simpa [e']⟩, by simp [e', ← Option.some.inj e]⟩
    · exact (ih _ _ e).imp fun i h => ⟨h.1.step e' ‹_›, h.2⟩
  · rintro ⟨i, f, e⟩
    rw [f.skip (F := (simple_discard r b · h)) fun j x e hx => by
      rw [simple_discard]; simp only [e, dif_no (Nat.not_lt.2 hx)], simple_discard]
    have := f.2.2
    rcases hb : b i with _ | x <;> rcases a with _ | a <;> simp_all

theorem complex_discard_eq_some (r t : ℕ) (b j) (h : 0 < r ∧ 0 < t) (a : Option (Vector (Fin r) t)) :
    complex_discard r t b j h = some a ↔
      ∃ i, First b (r ^ t) j i ∧
        (b i).map (natOfBitsLsb ·.toList) = a.map fun a => ∑ l : Fin t, r ^ l.val * a[l].val := by
  have digits (c : ℕ) (hc : c < r ^ t) (a : Vector (Fin r) t) :
      (Vector.ofFn fun i => ⟨c / r ^ i.val % r, Nat.mod_lt _ h.1⟩) = a ↔ c = ∑ l : Fin t, r ^ l.val * a[l] := by
    have e : finFunctionFinEquiv.symm ⟨c, hc⟩ = (fun l => a[l]) ↔ _ := Equiv.symm_apply_eq _
    simp only [Fin.ext_iff, finFunctionFinEquiv_apply, funext_iff, finFunctionFinEquiv_symm_apply_val] at e
    simp only [mul_comm (r ^ _), ← e, Vector.ext_iff, Vector.getElem_ofFn, Fin.ext_iff]
    exact ⟨fun h x => h x x.2, fun h i hi => h ⟨i, hi⟩⟩
  constructor
  · refine complex_discard.partial_correctness r t b h (fun j a => ∃ i, First b (r ^ t) j i ∧
      (b i).map (natOfBitsLsb ·.toList) = a.map fun a => ∑ l : Fin t, r ^ l.val * a[l].val) ?_ j a
    intro F ih j a e
    dsimp only at e
    split at e <;> rename_i e'
    · exact ⟨j, ⟨le_rfl, by omega, by simp [e']⟩, by simp [e', ← Option.some.inj e]⟩
    split at e
    · exact ⟨j, ⟨le_rfl, by omega, by simpa [e']⟩,
        by rw [e', ← Option.some.inj e]; exact congrArg some ((digits _ ‹_› _).1 rfl)⟩
    · exact (ih _ _ e).imp fun i h => ⟨h.1.step e' ‹_›, h.2⟩
  · rintro ⟨i, f, e⟩
    rw [f.skip (F := (complex_discard r t b · h)) fun j x e hx => by
      rw [complex_discard]; simp only [e, if_no (Nat.not_lt.2 hx)], complex_discard]
    rcases hb : b i with _ | x <;> rcases a with _ | a <;> rw [hb] at e
    · simp at e
    · simp at e
    · simp only [if_yes (f.2.2 _ hb), (digits _ (f.2.2 _ hb) _).2 (Option.some.inj e)]

/-- The two discard methods coincide for `t = 1`. -/
theorem complex_discard_one (r : ℕ) (h : 0 < r) (b) (a : Option (Fin r)) :
    complex_discard r 1 (fun j => (b j).map (·.cast (by simp))) = some (a.map (#v[·])) ↔
      simple_discard r b = some a := by
  simp [complex_discard_eq_some, simple_discard_eq_some, Vector.toList_cast, First, Function.comp_def]

/-- Strings of `m` bits and numbers below `2^m` correspond. -/
def numbered (m : ℕ) : Vector Bool m ≃ Fin (2 ^ m) where
  toFun b := ⟨natOfBitsLsb b, by simpa using natOfBitsLsb_lt b⟩
  invFun c := bitsLsb (.ofFin c)
  left_inv b := (congrArg bitsLsb (BitVec.eq_of_toNat_eq
    (Nat.mod_eq_of_lt (by simpa using natOfBitsLsb_lt b)).symm)).trans (bitsLsb_natOfBitsLsb b)
  right_inv c := Fin.ext (natOfBitsLsb_bitsLsb _)

theorem ratio (r : ℕ) (h : 0 < r) :
    (0.5 : ℚ) < r / 2 ^ binary_length (r - 1) ∧ (r / 2 ^ binary_length (r - 1) : ℚ) ≤ 1 := by
  obtain ⟨h1, h2⟩ := binary_length_isLeast (r - 1)
  generalize binary_length (r - 1) = m at *
  have h3 : 2 ^ m < 2 * r := by
    rcases m with _ | m
    · omega
    · have : ¬r - 1 < 2 ^ m := fun e => by simpa using h2 e
      omega
  have h4 : r ≤ 2 ^ m := by simp at h1; omega
  constructor
  · rw [lt_div_iff₀ (by positivity)]
    have : (2 : ℚ) ^ m < 2 * r := by exact_mod_cast h3
    linarith
  · rw [div_le_one (by positivity)]; exact_mod_cast h4

private theorem no_skew {α : Type} {r : ℕ} (value : α ≃ Fin r)
    {F : (ℕ → Option (Vector Bool (binary_length (r - 1)))) → IfEnds (Option α)}
    (hF : ∀ b a, F b = some a ↔ ∃ i, First b r 0 i ∧ (b i).map (natOfBitsLsb ·.toList) = a.map (value · |>.val))
    (π : Equiv.Perm α) : ∃ φ : Equiv.Perm (Vector Bool (binary_length (r - 1))),
      ∀ b, F (fun j => (b j).map φ) = (F b).map (·.map π) := by
  have lt (a : Fin r) : a.val < 2 ^ binary_length (r - 1) :=
    lt_of_le_of_lt (by omega) (binary_length_isLeast (r - 1)).1
  let f : α ≃ {x : Vector Bool (binary_length (r - 1)) // natOfBitsLsb x < r} := value.trans
    ⟨fun a => ⟨(numbered _).symm ⟨a, lt a⟩, by simp [numbered, natOfBitsLsb_bitsLsb]⟩, fun x => ⟨_, x.2⟩,
      fun a => by simp [numbered, natOfBitsLsb_bitsLsb], fun x => Subtype.ext ((numbered _).symm_apply_apply x.val)⟩
  have val (a) : natOfBitsLsb (f a).val = value a := by simp [f, numbered, natOfBitsLsb_bitsLsb]
  have inj {x y : Vector Bool (binary_length (r - 1))} (e : natOfBitsLsb x = natOfBitsLsb y) : x = y :=
    (numbered _).injective (Fin.ext e)
  have below (x) : natOfBitsLsb (π.extendDomain f x) < r ↔ natOfBitsLsb x < r := by
    by_cases h : natOfBitsLsb x < r
    · simpa [π.extendDomain_apply_subtype f h, h] using (f _).2
    · rw [π.extendDomain_apply_not_subtype f h]
  have same (x a) : natOfBitsLsb (π.extendDomain f x) = value (π a) ↔ natOfBitsLsb x = value a := by
    rw [← val, ← val, ← π.extendDomain_apply_image f]
    exact ⟨fun e => congrArg _ (congrArg _ ((π.extendDomain f).injective (inj e))), fun e => by rw [inj e]⟩
  refine ⟨π.extendDomain f, fun b => Option.ext fun a => ?_⟩
  obtain ⟨a, rfl⟩ : ∃ a', a = a'.map π := ⟨a.map π.symm, by simp⟩
  rw [Option.map_eq_some_iff, exists_congr fun _ => and_congr_right' (Option.map_injective π.injective).eq_iff,
    exists_eq_right, hF, hF]
  refine exists_congr fun i => and_congr ?_ ?_
  · simp only [First, Option.map_eq_some_iff, ← Nat.not_lt]
    grind
  · rcases b i with _ | x <;> rcases a with _ | a <;> simp [same]

/-- Any exchange of the results comes from an exchange of the strings, which leaves independent and uniform draws
as they are. So all results are equally likely. -/
theorem simple_discard_no_skew (r : ℕ) (h : 0 < r) (π : Equiv.Perm (Fin r)) :
    ∃ φ : Equiv.Perm (Vector Bool (binary_length (r - 1))),
      ∀ b, simple_discard r (fun j => (b j).map φ) = (simple_discard r b).map (·.map π) :=
  no_skew (.refl _) (fun b a => simple_discard_eq_some r b 0 h a) π

theorem complex_discard_no_skew (r t : ℕ) (h : 0 < r ∧ 0 < t) (π : Equiv.Perm (Vector (Fin r) t)) :
    ∃ φ : Equiv.Perm (Vector Bool (binary_length (r ^ t - 1))),
      ∀ b, complex_discard r t (fun j => (b j).map φ) = (complex_discard r t b).map (·.map π) :=
  no_skew (Equiv.trans ⟨fun a l => a[l], .ofFn, fun _ => by simp, fun _ => by simp⟩ finFunctionFinEquiv)
    (F := (complex_discard r t · 0 h)) (fun b a => by simp [complex_discard_eq_some, mul_comm]) π

theorem ratio_examples : binary_length (3 ^ 3 - 1) = 5 ∧ binary_length (3 ^ 5 - 1) = 8 ∧
    |(27 / 32 : ℚ) - 0.84| < 0.005 ∧ |(243 / 256 : ℚ) - 0.95| < 0.005 := by
  refine ⟨by decide, by decide, by norm_num [abs_lt], by norm_num [abs_lt]⟩

/-- The probability of each value differs from `1/r` by less than `2^-(m + s)`. -/
theorem skew_le (r s : ℕ) (h : 0 < r ∧ 64 ≤ s) (w : Fin r) :
    let n := binary_length (r - 1) + s
    |(Nat.card {b // simple_modular r s (some b) h = some w} / 2 ^ n : ℚ) - 1 / r| < 1 / 2 ^ n := by
  intro n
  have count : Nat.card {b // simple_modular r s (some b) h = some w} = (2 ^ n).count (· ≡ w [MOD r]) := by
    rw [Nat.count_eq_card_fintype, ← @Nat.card_eq_fintype_card _ (_)]
    refine Nat.card_congr (((numbered n).subtypeEquiv (q := fun c => c.val ≡ w [MOD r]) fun b => ?_).trans
      ⟨fun c => ⟨c.1, c.1.2, c.2⟩, fun c => ⟨⟨c.1, c.2.1⟩, c.2.2⟩, fun _ => rfl, fun _ => rfl⟩)
    simp only [simple_modular, Option.bind_eq_bind, Option.bind_some, Option.some.injEq, Fin.ext_iff, val_mod,
      numbered, Nat.ModEq, Nat.mod_eq_of_lt w.2]
    norm_cast
  rw [count, Nat.count_modEq_card _ h.1]
  have hr : (0 : ℚ) < r := by exact_mod_cast h.1
  have h1 : (r * (2 ^ n / r : ℕ) + (2 ^ n % r : ℕ) : ℚ) = 2 ^ n := by exact_mod_cast Nat.div_add_mod (2 ^ n) r
  have h2 : ((2 ^ n % r : ℕ) : ℚ) < r := by exact_mod_cast Nat.mod_lt _ h.1
  have h3 : (0 : ℚ) < 2 ^ n := by positivity
  generalize (2 : ℚ) ^ n = N at *
  rw [div_sub_div _ _ h3.ne' hr.ne', abs_div, abs_of_pos (mul_pos h3 hr), div_lt_div_iff₀ (mul_pos h3 hr) h3, one_mul,
    mul_comm N r, mul_lt_mul_iff_left₀ h3, abs_lt]
  split
  · have : (0 : ℚ) < (2 ^ n % r : ℕ) := by exact_mod_cast (by omega : 0 < 2 ^ n % r)
    push_cast at *; constructor <;> nlinarith
  · have : (0 : ℚ) ≤ (2 ^ n % r : ℕ) := by positivity
    push_cast at *; constructor <;> nlinarith

end Standards.Sp80090a
