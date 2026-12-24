import Foundations.Bits.Binary
import Foundations.Circuit.Boolean

/-! A binary counter and the majority function. The counter yields quasi-linear size, whereas
`hasCirc_threshold` gives cubic size. -/

noncomputable section

namespace Pke

open Finset

section Counter
variable {α : Type} [Bits α] {s : ℕ}

/-- Addition of one bit to a number in binary: the carry arrives at position `i` when every lower digit is 1. -/
theorem bin_add_val (b n : ℕ) (c : F2) (i : Fin b) :
    bin b (n + c.val) i = bin b n i + c * ∏ j ∈ Iio i, bin b n j := by
  have key (i n : ℕ) (c : F2) : binDigit (n + c.val) i = binDigit n i + c * ∏ j ∈ range i, binDigit n j := by
    induction i generalizing n c with
    | zero =>
      rcases F2.eq_zero_or_one c with rfl | rfl <;> rcases Nat.mod_two_eq_zero_or_one n with h | h <;>
        simp [binDigit, h, ZMod.val_one, Nat.add_mod, CharTwo.add_self_eq_zero]
    | succ i ih =>
      have carry : (n + c.val) / 2 = n / 2 + (c * binDigit n 0).val := by
        rcases F2.eq_zero_or_one c with rfl | rfl <;> rcases Nat.mod_two_eq_zero_or_one n with h | h <;>
          simp [binDigit, h, ZMod.val_one] <;> omega
      have shift (m j : ℕ) : binDigit m (j + 1) = binDigit (m / 2) j := by
        simp only [binDigit, Nat.testBit_add_one]
      simp only [prod_range_succ', shift, carry, ih]
      ring
  refine (key i n c).trans ?_
  rw [← Nat.Iio_eq_range, ← Fin.map_valEmbedding_Iio, prod_map]
  rfl

/-- The binary representation of the number of ones among computed bits. Its size is nearly linear, which
amplification requires; general thresholds come from the unary counter `HasCirc.le_count`. -/
theorem hasCirc_bin_card {ι : Type} (T : Finset ι) {f : ι → α → F2} (h : ∀ i ∈ T, HasCirc (f i) s) (b : ℕ) :
    HasCirc (fun x => bin b #{i ∈ T | f i x = 1}) (#T * (s + b * (b + 2))) := by
  have increment : HasCirc (fun (p : F2 × (Fin b → F2)) i => p.2 i + p.1 * ∏ j ∈ Iio i, p.2 j) (b * (b + 2)) := by
    have digit (j : Fin b) : HasCirc (fun p : F2 × (Fin b → F2) => p.2 j) 0 := IsProj.hasCirc (by fun_prop)
    have := HasCirc.pi_const (s := b + 2) fun i : Fin b => ((digit i).op (· + ·)
      ((IsProj.id.fst.hasCirc (s := 0)).mul (HasCirc.prod (Iio i) fun j _ => digit j))).mono (by simp)
    simpa using this
  induction T using cons_induction with
  | empty => exact (IsProj.const (bin b 0)).hasCirc
  | cons a T ha ih =>
    have := increment.comp ((h a (by simp)).prodMk (ih fun i hi => h i (by simp [hi])))
    refine (this.congr fun x => funext fun i => ?_).mono (by rw [card_cons, Nat.succ_mul]; omega)
    rw [← bin_add_val, filter_cons]
    rcases F2.eq_zero_or_one (f a x) with e | e <;> simp [e, ZMod.val_one, -cons_eq_insert]

end Counter

/-- The majority value of the bits, with a tie giving 0. -/
def majority {ι : Type} [Fintype ι] (x : ι → F2) : F2 := if Fintype.card ι < 2 * #{i | x i = 1} then 1 else 0

/-- At most half of the bits take a value that differs from the majority. -/
theorem card_le_of_majority_ne {ι : Type} [Fintype ι] {x : ι → F2} {c : F2} (h : majority x ≠ c) :
    #{i | x i = c} ≤ #{i | ¬x i = c} := by
  have total := card_filter_add_card_filter_not (s := univ) fun i => x i = 1
  rw [card_univ] at total
  rcases F2.eq_zero_or_one c with rfl | rfl
  · have : Fintype.card ι < 2 * #{i | x i = 1} := by simpa [majority] using h
    simp only [← F2.ne_one_iff, ne_eq, not_not]
    omega
  · have : ¬Fintype.card ι < 2 * #{i | x i = 1} := by simpa [majority] using h
    omega

/-- For `2 ^ b - 1` bits, the top binary digit of the number of ones is the majority. -/
theorem hasCirc_majority (b : ℕ) : HasCirc (majority (ι := Fin (2 ^ b - 1))) (2 ^ b * (b + 2) ^ 2) := by
  cases b with
  | zero => exact (IsProj.const 0).hasCirc.congr fun x => by simp [majority]
  | succ b =>
    have count := hasCirc_bin_card (s := 0) univ
      (fun (i : Fin (2 ^ (b + 1) - 1)) _ => (IsProj.apply (δ := fun _ => F2) i).hasCirc) (b + 1)
    refine (((IsProj.apply (Fin.last b)).comp_circ count).congr fun x => ?_).mono ?_
    · have le := card_filter_le univ fun i => x i = 1
      have pos := Nat.two_pow_pos b
      simp only [majority, bin, binDigit, card_univ, Fintype.card_fin, Fin.val_last, pow_succ] at le ⊢
      refine if_congr ⟨fun h => ?_, fun h => ?_⟩ rfl rfl
      · exact Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt (by omega) (by omega)
      · have := Nat.ge_two_pow_of_testBit h
        omega
    · rw [card_univ, Fintype.card_fin]
      exact Nat.mul_le_mul (Nat.sub_le _ _) (by nlinarith)

end Pke
