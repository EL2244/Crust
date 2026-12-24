import MatchingSDP.Definitions
import Shared.Probability.Fourier.Degree

/-!
# Squares of low degree cannot see parity

Grigoriev's lemma. Suppose that a sum of moderately many equations of a system of parity equations always involves many
variables. Then there is a pseudo-expectation that believes every equation, whether or not the system has a solution. It
gives a character the value that a sum of a few equations prescribes for it, and the value 0 if there is no such sum.

The paper proves this for the Tseitin contradiction (Lemma 5.6) and cites it for random 3XOR. The proof here is the
paper's, written for any system so that it serves for both.
-/

noncomputable section

namespace MatchingSDP

open Finset Cube

private theorem card_symmDiff {α : Type} [DecidableEq α] (A B : Finset α) :
    #(symmDiff A B) + 2 * #(A ∩ B) = #A + #B := by
  have := card_sdiff_add_card_inter A B
  have := inter_comm A B ▸ card_sdiff_add_card_inter B A
  have : #(symmDiff A B) = #(A \ B) + #(B \ A) := card_union_of_disjoint disjoint_sdiff_sdiff
  omega

/-- Suppose that `M i j ≠ 0` is an equivalence relation, and that `M` is multiplicative within each class. Then the
quadratic form of `M` is a sum of squares, one for each class. -/
theorem quadraticForm_nonneg_of_classes {κ : Type} (s : Finset κ) {M : κ → κ → ℝ} (refl : ∀ i, M i i ≠ 0)
    (symm : ∀ i j, M i j = M j i)
    (trans : ∀ i ∈ s, ∀ j ∈ s, ∀ l ∈ s, M i j ≠ 0 → M j l ≠ 0 → M i l = M i j * M j l) (a : κ → ℝ) :
    0 ≤ ∑ i ∈ s, ∑ j ∈ s, a i * a j * M i j := by
  induction s using Finset.strongInduction with | H s ih => ?_
  obtain rfl | ⟨o, ho⟩ := s.eq_empty_or_nonempty
  · simp
  -- The class of `o` contributes one square, and does not interact with the other classes.
  let others := {i ∈ s | M i o = 0}
  have split : ∑ i ∈ s, ∑ j ∈ s, a i * a j * M i j =
      (∑ i ∈ s, a i * M i o) ^ 2 + ∑ i ∈ others, ∑ j ∈ others, a i * a j * M i j := by
    simp only [others, sum_filter, ite_sum_zero, sq, sum_mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun i hi => sum_congr rfl fun j hj => ?_
    have := trans i hi o ho j hj
    have := trans i hi j hj o ho
    have := trans j hj i hi o ho
    rw [symm o j, symm j i] at *
    clear ih trans symm
    grind
  rw [split]
  refine add_nonneg (sq_nonneg _) (ih others (filter_ssubset.2 ⟨o, ho, refl o⟩) fun i hi j hj l hl => ?_)
  exact trans i (mem_filter.1 hi).1 j (mem_filter.1 hj).1 l (mem_filter.1 hl).1

/-- Parity equations, indexed by `C`, in Boolean variables indexed by `ι`. -/
structure ParitySystem (C ι : Type) where
  /-- The variables of an equation. -/
  vars : C → Finset ι
  /-- The parity that it prescribes for their sum. -/
  parity : C → ZMod 2

namespace ParitySystem

variable {C ι : Type} (Φ : ParitySystem C ι)

/-- The assignment `z` satisfies the equation `c`. -/
abbrev Holds (c : C) (z : ι → Bool) : Prop := (#{i ∈ Φ.vars c | z i} : ZMod 2) = Φ.parity c

/-- The value that the sum of the equations in `T` prescribes for the character of its variables. -/
def sign (T : Finset C) : ℝ := ∏ c ∈ T, bitSign (Φ.parity c)

/-- The indicator function of an equation, in terms of characters. -/
theorem indicator_holds (c : C) :
    (fun z => if Φ.Holds c z then 1 else 0) = (1 / 2 : ℝ) • (1 + Φ.sign {c} • chi (Φ.vars c)) := by
  funext z
  have : chi (Φ.vars c) z = bitSign (#{i ∈ Φ.vars c | z i} : ZMod 2) := by
    rw [← sum_boole, bitSign_sum]
    exact prod_congr rfl fun i _ => by cases z i <;> simp
  simp only [Pi.smul_apply, Pi.add_apply, Pi.one_apply, smul_eq_mul, this, sign, prod_singleton,
    mul_comm (bitSign (Φ.parity c)), bitSign_mul_bitSign]
  split_ifs <;> norm_num

variable [Fintype ι] [DecidableEq ι]

/-- The variables that remain in the sum of the equations in `T`. -/
def boundary (T : Finset C) : Finset ι := {i | Odd #{c ∈ T | i ∈ Φ.vars c}}

@[simp] theorem mem_boundary {T : Finset C} {i : ι} : i ∈ Φ.boundary T ↔ Odd #{c ∈ T | i ∈ Φ.vars c} := by
  simp [boundary]

@[simp] theorem boundary_empty : Φ.boundary ∅ = ∅ := by
  simp [boundary]

@[simp] theorem boundary_singleton (c : C) : Φ.boundary {c} = Φ.vars c := by
  ext i
  by_cases h : i ∈ Φ.vars c <;> simp [filter_singleton, h]

theorem boundary_symmDiff [DecidableEq C] (T T' : Finset C) :
    Φ.boundary (symmDiff T T') = symmDiff (Φ.boundary T) (Φ.boundary T') := by
  ext i
  have restrict : {c ∈ symmDiff T T' | i ∈ Φ.vars c} = symmDiff {c ∈ T | i ∈ Φ.vars c} {c ∈ T' | i ∈ Φ.vars c} := by
    ext c
    simp only [mem_filter, mem_symmDiff]
    tauto
  have := card_symmDiff {c ∈ T | i ∈ Φ.vars c} {c ∈ T' | i ∈ Φ.vars c}
  simp only [mem_boundary, mem_symmDiff (s := Φ.boundary T), restrict, Nat.odd_iff]
  omega

/-- The expansion that the lemma needs. Any `2t` equations are linearly independent, and a sum of between `t/2` and `t`
of them has more than `2k` variables. -/
structure Expands (t k : ℕ) : Prop where
  independent : ∀ T, #T ≤ 2 * t → Φ.boundary T = ∅ → T = ∅
  short_of_narrow : ∀ T, #T ≤ t → #(Φ.boundary T) ≤ 2 * k → 2 * #T ≤ t

variable [Fintype C]

/-- Grigoriev's functional, which knows the sums of at most `t` equations and nothing else. -/
def functional (t : ℕ) : ((ι → Bool) → ℝ) →ₗ[ℝ] ℝ where
  toFun f := ∑ T with #T ≤ t, Φ.sign T * coeff f (Φ.boundary T)
  map_add' f g := by simp only [Pi.add_def, coeff_add, mul_add, sum_add_distrib]
  map_smul' a f := by simp only [Pi.smul_def, smul_eq_mul, coeff_const_mul, RingHom.id_apply, mul_sum, mul_left_comm]

variable {Φ} {t k : ℕ}

/-- The functional vanishes on every character that is not that of a short sum of equations. -/
theorem exists_sum_of_functional_ne_zero {S : Finset ι} (h : Φ.functional t (chi S) ≠ 0) :
    ∃ T, #T ≤ t ∧ S = Φ.boundary T := by
  obtain ⟨T, hT, ne⟩ := exists_ne_zero_of_sum_ne_zero h
  refine ⟨T, (mem_filter.1 hT).2, by_contra fun other => ne ?_⟩
  rw [coeff_chi, ite_eq_right other, mul_zero]

namespace Expands

variable (h : Φ.Expands t k)
include h

theorem boundary_injective {T T' : Finset C} (hT : #T ≤ t) (hT' : #T' ≤ t) (eq : Φ.boundary T = Φ.boundary T') :
    T = T' := by
  classical
  have := card_symmDiff T T'
  exact symmDiff_eq_bot.1 (h.independent _ (by omega) (by simp [boundary_symmDiff, eq]))

/-- On the character of a short sum of equations, the functional has the prescribed value. -/
theorem functional_chi {T : Finset C} (hT : #T ≤ t) : Φ.functional t (chi (Φ.boundary T)) = Φ.sign T := by
  refine (sum_eq_single_of_mem T (by simpa) fun T' hT' ne => ?_).trans (by rw [coeff_chi, ite_eq_left rfl, mul_one])
  rw [coeff_chi, ite_eq_right fun eq => ne (h.boundary_injective (mem_filter.1 hT').2 hT eq.symm), mul_zero]

theorem functional_one : Φ.functional t 1 = 1 := by
  have empty : chi (∅ : Finset ι) = (1 : (ι → Bool) → ℝ) := rfl
  simpa [sign, empty] using h.functional_chi (T := ∅) (Nat.zero_le t)

/-- The functional believes every equation. -/
theorem functional_holds (ht : 1 ≤ t) (c : C) : Φ.functional t (fun z => if Φ.Holds c z then 1 else 0) = 1 := by
  rw [indicator_holds, map_smul, map_add, map_smul, h.functional_one, ← boundary_singleton,
    h.functional_chi (T := {c}) ht]
  norm_num [sign]

/-- The heart of the lemma. Two short sums with few variables are so short that their sum is again short. -/
theorem functional_chi_symmDiff {S S' : Finset ι} (hS : #S ≤ 2 * k) (hS' : #S' ≤ 2 * k)
    (ne : Φ.functional t (chi S) ≠ 0) (ne' : Φ.functional t (chi S') ≠ 0) :
    Φ.functional t (chi (symmDiff S S')) = Φ.functional t (chi S) * Φ.functional t (chi S') := by
  classical
  obtain ⟨T, hT, rfl⟩ := exists_sum_of_functional_ne_zero ne
  obtain ⟨T', hT', rfl⟩ := exists_sum_of_functional_ne_zero ne'
  have short : #(symmDiff T T') ≤ t := by
    have := h.short_of_narrow T hT hS
    have := h.short_of_narrow T' hT' hS'
    have := card_symmDiff T T'
    omega
  rw [← boundary_symmDiff, h.functional_chi short, h.functional_chi hT, h.functional_chi hT']
  exact (chi_mul_chi T T' Φ.parity).symm

/-- **Grigoriev's lemma.** -/
theorem isPseudoExpectation : IsPseudoExpectation (Φ.functional t) k := by
  refine ⟨h.functional_one, fun g hg => ?_⟩
  obtain ⟨a, expand⟩ := degreeLE_iff_exists_sum.1 hg
  have square : g ^ 2 = ∑ S with #S ≤ k, ∑ S' with #S' ≤ k, (a S * a S') • chi (symmDiff S S') := by
    funext z
    simp only [sq, Pi.mul_apply, expand, sum_mul_sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ← chi_mul_chi]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  simp only [square, map_sum, map_smul, smul_eq_mul]
  refine quadraticForm_nonneg_of_classes _ (fun S => ?_) (fun S S' => by rw [symmDiff_comm])
    (fun S hS S' hS' S'' hS'' ne ne' => ?_) a
  · rw [symmDiff_self]
    exact h.functional_one.trans_ne one_ne_zero
  · simp only [mem_filter, mem_univ, true_and] at hS hS' hS''
    have := card_symmDiff S S'
    have := card_symmDiff S' S''
    rw [← h.functional_chi_symmDiff (by omega) (by omega) ne ne', symmDiff_assoc, symmDiff_symmDiff_cancel_left]

theorem abs_functional_chi_le (S : Finset ι) : |Φ.functional t (chi S)| ≤ 1 := by
  by_cases zero : Φ.functional t (chi S) = 0
  · simp [zero]
  obtain ⟨T, hT, rfl⟩ := exists_sum_of_functional_ne_zero zero
  rw [h.functional_chi hT]
  exact (abs_chi T Φ.parity).le

/-- The estimate of Remark 5.12, by the Cauchy–Schwarz inequality and Parseval's identity. -/
theorem abs_functional_le {f : (ι → Bool) → ℝ} {b : ℝ} (hf : ∀ z, |f z| ≤ b) :
    |Φ.functional t f| ≤ 2 ^ (Fintype.card C / 2 : ℝ) * b := by
  have hb : 0 ≤ b := (abs_nonneg _).trans (hf default)
  have few : (#{T : Finset C | #T ≤ t} : ℝ) ≤ 2 ^ Fintype.card C := by
    exact_mod_cast (card_le_univ _).trans_eq Fintype.card_finset
  have parseval : ∑ T with #T ≤ t, (Φ.sign T * coeff f (Φ.boundary T)) ^ 2 ≤ b ^ 2 := by
    simp only [mul_pow, show ∀ T, Φ.sign T ^ 2 = 1 from fun T => chi_sq T Φ.parity, one_mul]
    rw [← sum_image (f := fun S => coeff f S ^ 2) fun T hT T' hT' =>
      h.boundary_injective (mem_filter.1 hT).2 (mem_filter.1 hT').2]
    exact (sum_coeff_sq_le f _).trans (Law.ex_le_const _ fun z => sq_le_sq' (abs_le.1 (hf z)).1 (abs_le.1 (hf z)).2)
  refine abs_le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, ← Real.rpow_mul_natCast zero_le_two, Nat.cast_ofNat, div_mul_cancel₀ _ two_ne_zero, Real.rpow_natCast]
  exact sq_sum_le_card_mul_sum_sq.trans (mul_le_mul few parseval (sum_nonneg fun _ _ => sq_nonneg _) (by positivity))

end Expands

end ParitySystem

end MatchingSDP
