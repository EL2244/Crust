import ConcreteGap.Extraction.Code.Degree

/-!
# Erasures in a Reed–Muller code

Suppose that the differences of some words have degree at most `r - e`. If `k` positions are erased, then at least
`recovered e k` of the `k` missing bits follow from the others. This is half of Wei's formula for the generalized Hamming
weights. The proof splits the erased positions by one coordinate.
-/

namespace ConcreteGap.Code
open Complexity Finset

/-- The number of ones in the binary expansion. -/
def ones (n : ℕ) : ℕ := (Nat.digits 2 n).sum

/-- The number of integers below `k` with fewer than `e` ones. For `e = 3` this is the paper's `R(k)`. -/
def recovered (e k : ℕ) : ℕ := Nat.count (ones · < e) k

theorem recovered_succ (e k : ℕ) : recovered e (k + 1) = recovered e k + if ones k < e then 1 else 0 := Nat.count_succ _ k

theorem ones_eq (n : ℕ) : ones n = n % 2 + ones (n / 2) := by
  by_cases zero : n = 0
  · simp [zero]
  · rw [ones, Nat.digits_def' one_lt_two (Nat.pos_of_ne_zero zero), List.sum_cons, ones]

theorem ones_succ_le (n : ℕ) : ones (n + 1) ≤ ones n + 1 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rw [ones_eq (n + 1), ones_eq n]
    rcases Nat.mod_two_eq_zero_or_one n with even | odd
    · rw [show (n + 1) / 2 = n / 2 by omega]
      omega
    · have := ih (n / 2) (by omega)
      rw [show (n + 1) / 2 = n / 2 + 1 by omega]
      omega

/-- This clears the lowest one. -/
theorem ones_and_pred {n : ℕ} (pos : n ≠ 0) : ones (n &&& (n - 1)) + 1 = ones n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    have last := Nat.and_mod_two_eq_one (a := n) (b := n - 1)
    rw [ones_eq, Nat.and_div_two, ones_eq n]
    rcases Nat.mod_two_eq_zero_or_one n with even | odd
    · have := ih (n / 2) (by omega) (by omega)
      rw [show (n - 1) / 2 = n / 2 - 1 by omega]
      omega
    · rw [show (n - 1) / 2 = n / 2 by omega, Nat.and_self]
      omega

/-- The test `ones n < e`, in a form that is quick for the kernel. -/
def fewOnes : (e n : ℕ) → Bool
  | 0, _ => false
  | e + 1, n => n.beq 0 || fewOnes e (n.land (n.sub 1))

theorem fewOnes_iff {e n : ℕ} : fewOnes e n = true ↔ ones n < e := by
  induction e generalizing n with
  | zero => simp [fewOnes]
  | succ e ih =>
    rw [fewOnes, Bool.or_eq_true, Nat.beq_eq, ih, Nat.sub_eq, Nat.land_eq]
    by_cases zero : n = 0
    · simp [zero, ones]
    · have := ones_and_pred zero
      omega

theorem recovered_le (e k : ℕ) : recovered e k ≤ k := Nat.count_le _

/-- Sort the integers by their last digit. -/
theorem recovered_halves (e k : ℕ) : recovered e k = recovered e ((k + 1) / 2) + recovered (e - 1) (k / 2) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [recovered_succ, ih, ones_eq k]
    rcases Nat.mod_two_eq_zero_or_one k with even | odd
    · rw [show (k + 1 + 1) / 2 = k / 2 + 1 by omega, show (k + 1) / 2 = k / 2 by omega, recovered_succ]
      split_ifs <;> omega
    · rw [show (k + 1 + 1) / 2 = k / 2 + 1 by omega, show (k + 1) / 2 = k / 2 + 1 by omega, recovered_succ, recovered_succ]
      split_ifs <;> omega

/-- An even split is the worst. -/
theorem recovered_add_le (e : ℕ) {a b : ℕ} (le : b ≤ a) : recovered e (a + b) ≤ recovered e a + recovered (e - 1) b := by
  induction a using Nat.strong_induction_on generalizing e b with
  | _ a ih =>
    rcases Nat.eq_zero_or_pos b with rfl | pos
    · exact le_rfl
    rw [recovered_halves e (a + b)]
    rcases le.eq_or_lt with rfl | lt
    · rw [show (b + b + 1) / 2 = b by omega, show (b + b) / 2 = b by omega]
    have upper := ih ((a + 1) / 2) (by omega) e (b := (b + 1) / 2) (by omega)
    have lower := ih (a / 2) (by omega) (e - 1) (b := b / 2) (by omega)
    rw [recovered_halves e a, recovered_halves (e - 1) b]
    by_cases odd : a % 2 = 1 ∧ b % 2 = 1
    · have := ones_succ_le (a / 2 + b / 2)
      rw [show (a + 1) / 2 + (b + 1) / 2 = a / 2 + b / 2 + 1 + 1 by omega, recovered_succ] at upper
      rw [show (a + b) / 2 = a / 2 + b / 2 + 1 by omega, recovered_succ, show (a + b + 1) / 2 = a / 2 + b / 2 + 1 by omega]
      split_ifs at upper ⊢ <;> omega
    · rw [show (a + b + 1) / 2 = (a + 1) / 2 + (b + 1) / 2 by omega, show (a + b) / 2 = a / 2 + b / 2 by omega]
      omega

variable {r : ℕ}

/-- Two positions differ in some coordinate, and one of its values is in the minority. -/
theorem exists_split {Z : Finset (Fin r → F2)} (two : 1 < #Z) :
    ∃ i c, 0 < #{z ∈ Z | z i = c} ∧ #{z ∈ Z | z i = c} ≤ #{z ∈ Z | ¬z i = c} := by
  obtain ⟨z, hz, z', hz', ne⟩ := one_lt_card.1 two
  obtain ⟨i, differ⟩ := Function.ne_iff.1 ne
  have other : ∀ {c c' : F2}, c ≠ c' → ∀ b, ¬b = c ↔ b = c' := by decide
  rcases le_total #{y ∈ Z | y i = z i} #{y ∈ Z | y i = z' i} with le | le
  · exact ⟨i, z i, card_pos.2 ⟨z, by simp [hz]⟩, by simpa only [other differ] using le⟩
  · exact ⟨i, z' i, card_pos.2 ⟨z', by simp [hz']⟩, by simpa only [other differ.symm] using le⟩

/-- **Few words of low degree agree outside `Z`.** -/
theorem card_mul_two_pow_recovered_le (Z : Finset (Fin r → F2)) {e : ℕ} {C : Finset (Word r)}
    (agree : ∀ f ∈ C, ∀ g ∈ C, ∀ z ∉ Z, f z = g z) (low : 0 < e → ∀ f ∈ C, ∀ g ∈ C, f - g ∈ below r (r + 1 - e)) :
    #C * 2 ^ recovered e #Z ≤ 2 ^ #Z := by
  induction size : #Z using Nat.strong_induction_on generalizing Z e C with
  | _ k ih =>
  obtain rfl | rfl | two : k = 0 ∨ k = 1 ∨ 1 < k := by omega
  · obtain rfl := card_eq_zero.1 size
    simpa [recovered] using card_le_one.2 fun f hf g hg => funext fun z => agree f hf g hg z (by simp)
  · -- One missing bit follows from the parity.
    obtain ⟨z, rfl⟩ := card_eq_one.1 size
    have determined (f) (hf : f ∈ C) (g) (hg : g ∈ C) (same : f z = g z) : f = g := funext fun y => by
      by_cases h : y = z
      exacts [h ▸ same, agree f hf g hg y (by simpa)]
    rcases Nat.eq_zero_or_pos e with rfl | pos
    · simpa [recovered] using card_le_card_of_injOn (t := univ) (fun f : Word r => f z) (fun _ _ => mem_univ _) determined
    · have : #C ≤ 1 := card_le_one.2 fun f hf g hg => determined f hf g hg <| sub_eq_zero.1 <| by
        rw [← sum_eq_zero_of_mem_below (below_mono (by omega) (low pos f hf g hg))]
        exact (Fintype.sum_eq_single (f := f - g) z fun y ne => sub_eq_zero.2 (agree f hf g hg y (by simpa))).symm
      rw [recovered, Nat.count_one, ite_eq_left (by simpa [ones] using pos)]
      omega
  · -- First choose the values on the smaller side, at the price of one degree, and then those on the larger side.
    obtain ⟨i, c, pos, smaller⟩ := exists_split (size ▸ two)
    have total := card_filter_add_card_filter_not (s := Z) (· i = c)
    let side : Word r := fun z => if z i = c then 1 else 0
    have linear : side ∈ below r 2 := by
      convert add_mem (monomial_mem (S := {i}) (d := 2) (by simp)) (const_mem_below (c + 1) Nat.two_pos) using 1
      funext z
      have : ∀ b c : F2, (if b = c then 1 else 0) = b + (c + 1) := by decide
      simp [side, monomial, this]
    have first := ih _ (by omega) {z ∈ Z | z i = c} (e := e - 1) (C := C.image (side * ·))
      (by
        simp only [forall_mem_image]
        intro f hf g hg z outside
        by_cases h : z i = c
        · simpa [side, h] using agree f hf g hg z fun mem => outside (mem_filter.2 ⟨mem, h⟩)
        · simp [side, h])
      (by
        simp only [forall_mem_image, ← mul_sub]
        exact fun pos f hf g hg => mul_mem_below linear (low (by omega) f hf g hg) (by omega)) rfl
    have second (h : Word r) := ih _ (by omega) {z ∈ Z | ¬z i = c} (e := e) (C := {f ∈ C | side * f = h})
      (fun f hf g hg z outside => by
        rw [mem_filter] at hf hg
        by_cases h : z i = c
        · simpa [side, h] using congrFun (hf.2.trans hg.2.symm) z
        · exact agree f hf.1 g hg.1 z fun mem => outside (mem_filter.2 ⟨mem, h⟩))
      (fun pos f hf g hg => low pos f (mem_filter.1 hf).1 g (mem_filter.1 hg).1) rfl
    have fibers := sum_le_sum (s := C.image (side * ·)) fun h _ => second h
    rw [← sum_mul, ← card_eq_sum_card_image, sum_const, smul_eq_mul] at fibers
    rw [← size, ← total, add_comm]
    refine (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right Nat.two_pos (recovered_add_le e smaller))).trans ?_
    rw [pow_add, pow_add, ← mul_assoc]
    exact (Nat.mul_le_mul_right _ fibers).trans (le_of_eq_of_le (by ring) (Nat.mul_le_mul_left _ first))

end ConcreteGap.Code
