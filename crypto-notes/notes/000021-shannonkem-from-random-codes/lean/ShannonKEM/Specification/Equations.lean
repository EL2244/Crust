import ShannonKEM.Definitions.MessageCode
/-!
# The definitions of the scheme, step by step

Equations by which proofs and circuits follow the definitions: numbers are read bit by bit, products in
the fields are computed by shifting and adding, and polynomials are evaluated by Horner's rule.
-/
noncomputable section
namespace ShannonKEM
open Finset

theorem toNumber_zero (x : ℕ → Bit) : toNumber x 0 = 0 := rfl

/-- The lowest bit, plus twice the number that the others write. -/
theorem toNumber_succ (x : ℕ → Bit) (n : ℕ) :
    toNumber x (n + 1) = (x 0).val + 2 * toNumber (fun i => x (i + 1)) n := by
  simp only [toNumber, sum_range_succ', mul_sum, pow_zero, mul_one, pow_succ']
  rw [add_comm]
  exact congrArg _ (sum_congr rfl fun i _ => mul_left_comm ..)

/-- The binary digits of `toNumber x n` are the bits of `x`. -/
theorem testBit_toNumber (x : ℕ → Bit) {n i : ℕ} (inside : i < n) :
    (toNumber x n).testBit i ↔ x i = 1 := by
  induction n generalizing x i with
  | zero => omega
  | succ n ih =>
    rw [toNumber_succ]
    cases i with
    | zero =>
      rw [Nat.testBit_zero, Nat.add_mul_mod_self_left]
      exact (by decide : ∀ b : Bit, decide (b.val % 2 = 1) ↔ b = 1) (x 0)
    | succ i =>
      rw [Nat.testBit_succ, Nat.add_mul_div_left _ _ two_pos, Nat.div_eq_of_lt (x 0).val_lt, zero_add]
      exact ih _ (by omega)

theorem card_filter_eq_card_subtype {α : Type} [Fintype α] (p : α → Prop) [DecidablePred p] :
    #{a | p a} = Nat.card {a // p a} := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]

theorem hammingNorm_eq_card_ones {ι : Type} [Fintype ι] (e : Bits ι) :
    hammingNorm e = #{i | e i = 1} :=
  congrArg card (filter_congr fun i _ => (by decide : ∀ b : Bit, b ≠ 0 ↔ b = 1) (e i))

theorem Scheme.onesAt_eq {l : ℕ} {X : Type} (e : Table (Fin l) X) (x : X) :
    onesAt e x = Nat.card {i // e i x = 1} := card_filter_eq_card_subtype _

namespace ReedSolomon
open Polynomial
variable {h n k : ℕ} (p x : ℕ)

/-! ## The fields -/

/-- The product by the variable of the polynomials. -/
def timesX (a : Symbol h) : Symbol h :=
  fun i => (if i.1 = 0 then 0 else bitAt a (i - 1)) + if p.testBit i then bitAt a (h - 1) else 0

/-- The product by the polynomial whose coefficients are the `k` lowest bits of `x`. -/
def shiftAndAdd : ℕ → ℕ → Symbol h → Symbol h
  | 0, _, _ => 0
  | k + 1, x, a => (if x % 2 = 1 then a else 0) + shiftAndAdd k (x / 2) (timesX p a)

theorem modulus_monic : (modulus h p).Monic := monic_X_pow_add (ofFn_degree_lt _)

theorem degree_modulus : (modulus h p).degree = h := by
  rw [modulus, degree_add_eq_left_of_degree_lt (by simpa using ofFn_degree_lt _), degree_X_pow]

theorem coeff_ofFn (a : Symbol h) (i : ℕ) : (ofFn h a).coeff i = bitAt a i := by
  unfold bitAt
  split_ifs with inside
  · exact ofFn_coeff_eq_val_of_lt a inside
  · exact ofFn_coeff_eq_zero_of_ge a (not_lt.1 inside)

/-- The element of the quotient ring that a symbol writes. -/
def element : Symbol h →+ AdjoinRoot (modulus h p) :=
  (AdjoinRoot.mk _).toAddMonoidHom.comp (ofFn h).toAddMonoidHom

theorem element_apply (a : Symbol h) : element p a = AdjoinRoot.mk _ (ofFn h a) := rfl

/-- Reducing a polynomial gives the symbol that writes its class. -/
theorem toFn_modByMonic_eq {f : Bit[X]} {a : Symbol h} (same : AdjoinRoot.mk _ f = element p a) :
    toFn h (f %ₘ modulus h p) = a := by
  rw [modByMonic_eq_of_dvd_sub (modulus_monic p) (AdjoinRoot.mk_eq_mk.1 same),
    (modByMonic_eq_self_iff (modulus_monic p)).2 (by rw [degree_modulus]; exact ofFn_degree_lt a)]
  exact toFn_comp_ofFn_eq_id h a

theorem element_timesX (a : Symbol h) : element p (timesX p a) = AdjoinRoot.root _ * element p a := by
  have shift : ofFn h (timesX p a) = X * ofFn h a + C (bitAt a (h - 1)) * modulus h p := by
    ext i
    have low : (X * ofFn h a).coeff i = if i = 0 then 0 else bitAt a (i - 1) := by
      cases i <;> simp [coeff_ofFn]
    rw [coeff_add, low, coeff_C_mul, modulus, coeff_add, coeff_X_pow]
    rcases lt_trichotomy i h with inside | rfl | outside
    · simp [inside, inside.ne, timesX, symbolOf]
    · cases i <;> simp [bitAt, CharTwo.add_self_eq_zero]
    · simp [outside.le, outside.ne', bitAt, show ¬ i - 1 < h by omega]
  simp [element_apply, shift]

theorem element_shiftAndAdd (a : Symbol h) : element p (shiftAndAdd p k x a) =
    (∑ i ∈ range k, if x.testBit i then AdjoinRoot.root _ ^ i else 0) * element p a := by
  induction k generalizing x a with
  | zero => simp [shiftAndAdd]
  | succ k ih =>
    rw [shiftAndAdd, map_add, ih, element_timesX, sum_range_succ', add_mul, add_comm, ← mul_assoc,
      sum_mul _ _ (AdjoinRoot.root _)]
    simp [Nat.testBit_succ, pow_succ, apply_ite (element p)]

theorem element_symbolOf : element p (symbolOf x : Symbol h) =
    ∑ i ∈ range h, if x.testBit i then AdjoinRoot.root _ ^ i else 0 := by
  rw [element_apply, ofFn_eq_sum_monomial, map_sum, sum_range]
  refine sum_congr rfl fun i _ => ?_
  by_cases one : x.testBit i <;> simp [symbolOf, one, monomial_one_right_eq_X_pow]

/-- Shifting and adding computes the product of the definition. -/
theorem mul_eq_shiftAndAdd (a : Symbol h) : mul p x a = shiftAndAdd p h x a :=
  toFn_modByMonic_eq p (by rw [element_shiftAndAdd, ← element_symbolOf, map_mul]; rfl)

theorem mk_modByMonic (f : Bit[X]) : element p (toFn h (f %ₘ modulus h p)) = AdjoinRoot.mk _ f := by
  have whole : ofFn h (toFn h (f %ₘ modulus h p)) = f %ₘ modulus h p := by
    ext i
    rcases lt_or_ge i h with inside | outside
    · rw [ofFn_coeff_eq_val_of_lt _ inside]; rfl
    · rw [ofFn_coeff_eq_zero_of_ge _ outside, coeff_eq_zero_of_degree_lt]
      exact (degree_modByMonic_lt f (modulus_monic p)).trans_le (by simpa [degree_modulus])
  rw [element_apply, whole, modByMonic_eq_sub_mul_div]
  simp

/-- The product of symbols is the product in the quotient ring. -/
theorem element_mul (a : Symbol h) : element p (mul p x a) = element p (symbolOf x) * element p a := by
  rw [mul, mk_modByMonic, map_mul]; rfl

/-- Likewise for the value of a polynomial. -/
theorem element_evalAt (c : Fin k → Symbol h) :
    element p (evalAt p x c) = ∑ j, element p (c j) * element p (symbolOf x) ^ j.1 := by
  rw [evalAt, mk_modByMonic]; simp [element_apply]

/-- Different symbols write different elements. -/
theorem element_injective : Function.Injective (element (h := h) p) := fun a _ same =>
  (toFn_modByMonic_eq p (element_apply p a).symm).symm.trans (toFn_modByMonic_eq p same)

theorem evalAt_zero (c : Fin 0 → Symbol h) : evalAt p x c = 0 :=
  element_injective p (by simp [element_evalAt])

/-- Horner's rule. -/
theorem evalAt_succ (c : Fin (k + 1) → Symbol h) :
    evalAt p x c = c 0 + shiftAndAdd p h x (evalAt p x fun j => c j.succ) := by
  refine element_injective p ?_
  rw [← mul_eq_shiftAndAdd, map_add, element_mul, element_evalAt, element_evalAt, Fin.sum_univ_succ]
  simp [mul_sum, pow_succ', mul_left_comm]

/-! ## The decoder -/

theorem symbolRank_eq (s : Symbol h → ℕ) (pad a : Symbol h) : symbolRank s pad a =
    Nat.card {b // s b < s a ∨ s b = s a ∧ val (b + pad) < val (a + pad)} :=
  card_filter_eq_card_subtype _

theorem kthMetric_eq (s : Symbol h → ℕ) (k : ℕ) :
    kthMetric s k = sInf {y | k ≤ Nat.card {a // s a ≤ y}} := by
  simp only [kthMetric, card_filter_eq_card_subtype]

open Classical in
/-- A test pattern, described by the blocks `E` that it erases. -/
theorem Level.covered_iff (L : Level) (I S : Fin n → ℕ) : L.Covered I S ↔
    ∃ E : Fin n → Prop, Nat.card {i // ¬ E i} = L.k ∧
      ((∀ i, ¬ E i → I i = 0) ∨ ∃ l, l ≤ L.most ∧ (∀ i, ¬ E i → (I i).size ≤ l) ∧
        ∀ a b x, a ≠ b → (E a ∨ I a ≠ 0) → (E b ∨ I b ≠ 0) →
          x ≤ Nat.card {i // (¬ E i ∧ I i = 0) ∧ S i ≤ S a} +
            Nat.card {i // (¬ E i ∧ I i = 0) ∧ S i ≤ S b} →
          (∑ i, if E i then 0 else (I i).size) + L.eta * l ≤
            L.budget (Nat.card {i // ¬ E i ∧ I i ≠ 0}) x) := by
  have onto : Function.Surjective fun E : Fin n → Prop => univ.filter fun i => ¬ E i :=
    fun kept => ⟨(· ∉ kept), by ext; simp⟩
  rw [Covered, onto.exists]
  refine exists_congr fun E => ?_
  simp only [filter_eq_self]
  simp only [filter_filter, card_filter_eq_card_subtype, sum_filter, mem_filter, mem_univ, true_and,
    ite_not, not_and_or, Classical.not_not, ne_eq]

end ReedSolomon

theorem Slots.MessageCode.distance_eq (C : MessageCode) (W T : ℕ → ℕ → Bit) (y : ℕ → Bit) (i : ℕ) (a e) :
    C.distance W T y i a e = ∑ c : Fin C.G, Nat.card {x : Fin C.l //
      T (C.slotNumber W i a e c) x + W (C.slotNumber W i a e c) x ≠ y ((i * C.G + c) * C.l + x)} :=
  sum_congr rfl fun _ _ => card_filter_eq_card_subtype _

end ShannonKEM
