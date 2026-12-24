import CipherToDecoding.Cipher.Circuits
import Shared.Algebra.MvPolynomial.Cube
import Shared.Complexity.Bits.DegreeSmul
import Shared.Complexity.Math.Counting

/-!
# Polynomials of low degree

The textbook facts on polynomials over `F₂` that Sections 8, 16 and 17 use, and the list `mon` of the monomials of a
block.
-/

noncomputable section
namespace CipherToDecoding
open Complexity Finset Matrix

namespace LowDegree
variable {ι : Type} [Fintype ι] [DecidableEq ι] {f : (ι → F2) → F2} {d : ℕ}

theorem mul_const (h : DegLE f d) (c : F2) : DegLE (fun x => f x * c) d := h.smul_const c

theorem const_mul (c : F2) (h : DegLE f d) : DegLE (fun x => c * f x) d := h.const_smul c

/-- The degree in the bits of the input is the degree as a polynomial function. -/
theorem degLE_iff_hasDegreeLE : DegLE f d ↔ HasDegreeLE f d := by
  rw [hasDegreeLE_zmod_two_iff]
  refine ⟨fun h => ?_, fun ⟨c, hc⟩ =>
    (DegLE.sum _ fun S hS => const_mul (c S) (degLE_monom (mem_filter.1 hS).2)).congr hc⟩
  obtain ⟨c, high, hc⟩ := h.exists_coeff
  exact ⟨c, fun x => (hc x).trans
    (sum_filter_of_ne fun S _ ne => not_lt.1 fun lt => ne (by rw [high S lt, zero_mul])).symm⟩

/-- A polynomial of degree zero is constant. -/
theorem eq_of_zero (h : DegLE f 0) (x y : ι → F2) : f x = f y := by
  obtain ⟨c, hc⟩ := h.exists_tuple
  simp [hc, monVal]

/-- Adding constants to the factors of a product changes it only in lower degree. -/
theorem prod_add_const {a : Fin (d + 1) → (ι → F2) → F2} (h : ∀ q, DegLE (a q) 1) (b : Fin (d + 1) → F2) :
    DegLE (fun x => ∏ q, (a q x + b q) + ∏ q, a q x) d := by
  induction d with
  | zero => exact (DegLE.const (b 0)).congr fun x => by simp [LinearBits.add_add_cancel_middle]
  | succ d ih =>
    have rest : DegLE (fun x => ∏ q : Fin (d + 1), (a q.succ x + b q.succ)) (d + 1) :=
      (DegLE.prod univ fun q _ => (h (Fin.succ q)).add (.const (b q.succ))).mono (by simp)
    refine (((ih (fun q => h q.succ) fun q => b q.succ).mul (h 0)).add (mul_const rest (b 0))).congr fun x => ?_
    rw [Fin.prod_univ_succ, Fin.prod_univ_succ fun q => a q x]
    ring

/-- A derivative has lower degree. -/
theorem derivative (h : DegLE f (d + 1)) (Δ : ι → F2) : DegLE (fun x => f (x + Δ) + f x) d := by
  rw [degLE_iff_hasDegreeLE] at h ⊢
  simpa only [CharTwo.sub_eq_add, Nat.add_sub_cancel] using h.difference Δ

/-- A non-zero polynomial of degree `d` is non-zero on a fraction at least `2 ^ (-d)` of the points. -/
theorem le_pr_one (h : DegLE f d) {x : ι → F2} (hx : f x = 1) : 1 / 2 ^ d ≤ (unif (ι → F2)).pr (f · = 1) := by
  have many := (degLE_iff_hasDegreeLE.1 h).two_pow_le_card fun zero => by simp [zero] at hx
  rw [Law.pr_congr _ (F := (f · ≠ 0)) fun _ => ⟨ne_zero_of_eq_one, F2.eq_one_of_ne_zero⟩, pr_unif,
    div_le_div_iff₀ (by positivity) (Nat.cast_pos.2 Fintype.card_pos), one_mul, Fintype.card_fun, ZMod.card]
  exact_mod_cast (Nat.pow_le_pow_right two_pos le_tsub_add).trans
    ((pow_add _ _ _).trans_le (Nat.mul_le_mul_right (2 ^ d) many))

/-- If 1 and the variables are combinations of some *letters*, then a polynomial of degree `d` is a combination of the
products of `d` letters. -/
theorem exists_eq_sum_words {A : Type} [Fintype A] (h : DegLE f d) (letter : A → (ι → F2) → F2)
    (good : (ι → F2) → Prop)
    (spans : ∀ o : Option ι, ∃ a : A → F2, ∀ x, good x → o.elim 1 x = ∑ t, letter t x * a t) :
    ∃ c : (Fin d → A) → F2, ∀ x, good x → f x = ∑ t, (∏ q, letter (t q) x) * c t := by
  classical
  obtain ⟨c, hc⟩ := h.exists_tuple
  choose a ha using spans
  refine ⟨fun t => ∑ T, c T * ∏ q, a (T q) (t q), fun x hx => ?_⟩
  simp only [hc, monVal, ha _ x hx, prod_univ_sum, Fintype.piFinset_univ, mul_sum, prod_mul_distrib]
  rw [sum_comm]
  exact sum_congr rfl fun t _ => sum_congr rfl fun T _ => mul_left_comm _ _ _

end LowDegree

/-! ## The monomials of a block -/

variable {n d : ℕ} [NeZero n]

theorem mon_zero : mon d (0 : Block n) = 0 := funext fun S =>
  let ⟨_, hi⟩ := card_pos.1 S.2.1
  prod_eq_zero hi rfl

theorem degLE_mon_dotProduct (ψ : Monomial n d → F2) : DegLE (fun P => mon d P ⬝ᵥ ψ) d := by
  have each (S : Monomial n d) : DegLE (fun P : Block n => mon d P S) d := degLE_monom S.2.2
  have sum := DegLE.sum univ fun S _ => LowDegree.mul_const (each S) (ψ S)
  exact sum

/-- Apart from its constant term, a polynomial of degree `d` is a linear function of `mon d`. -/
theorem exists_eq_mon_dotProduct {f : Block n → F2} (h : DegLE f d) : ∃ ψ, ∀ P, mon d P ⬝ᵥ ψ = f P + f 0 := by
  obtain ⟨c, high, hc⟩ := h.exists_coeff
  refine ⟨fun S => c S, fun P => ?_⟩
  rw [← add_zero (mon d P), ← mon_zero, hc, hc, ← sum_add_distrib]
  refine (sum_subtype {S | 1 ≤ #S ∧ #S ≤ d} (by simp) fun S => (monom S P + monom S 0) * c S).symm.trans ?_
  rw [sum_filter]
  refine sum_congr rfl fun S _ => ?_
  split_ifs with hS
  · ring
  · rcases (by omega : #S = 0 ∨ d < #S) with hS | hS
    · simp [card_eq_zero.1 hS, monom, CharTwo.add_self_eq_zero]
    · simp [high S hS]

/-- An injective map of degree `d` has an output bit in which the monomial `P₀` has the coefficient 1: take one on
which the inputs `0` and `e₀` differ. -/
theorem exists_bit_eq_mon {f : Block n → Block n} (injective : Function.Injective f) (h : ∀ i, DegLE (f · i) d) :
    ∃ i ψ, mon d (Pi.single 0 1) ⬝ᵥ ψ = 1 ∧ ∀ P, mon d P ⬝ᵥ ψ = f P i + f 0 i := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1
    (injective.ne (a₁ := Pi.single 0 1) (a₂ := 0) fun zero => by simpa using congrFun zero 0)
  obtain ⟨ψ, hψ⟩ := exists_eq_mon_dotProduct (h i)
  exact ⟨i, ψ, (hψ _).trans (F2.add_eq_one_iff.2 hi), hψ⟩

/-- A non-zero combination of the monomials takes neither value too often. -/
theorem pr_mon_dotProduct_le {ψ : Monomial n d → F2} (h : ψ ≠ 0) (b : F2) :
    ((unif (Block n)).pr fun P => mon d P ⬝ᵥ ψ = b) ≤ 1 - 1 / 2 ^ d := by
  obtain ⟨P, hP⟩ : ∃ P, mon d P ⬝ᵥ ψ + b = 1 := by
    rcases F2.eq_zero_or_one b with rfl | rfl
    swap
    · exact ⟨0, by simp [mon_zero]⟩
    -- evaluate at the indicator of a monomial of least degree
    obtain ⟨S₀, h₀⟩ := Function.ne_iff.1 h
    obtain ⟨S, hS, least⟩ := exists_min_image {S | ψ S ≠ 0} (fun S => #S.val) ⟨S₀, mem_filter.2 ⟨mem_univ _, h₀⟩⟩
    refine ⟨fun i => if i ∈ S.val then 1 else 0, ?_⟩
    rw [add_zero, dotProduct, Fintype.sum_eq_single S, mon, prod_eq_one fun i hi => ite_eq_left hi, one_mul]
    · exact F2.eq_one_of_ne_zero (mem_filter.1 hS).2
    · intro T ne
      by_cases hT : ψ T = 0
      · rw [hT, mul_zero]
      obtain ⟨i, inT, notS⟩ := not_subset.1 fun sub : T.val ⊆ S.val =>
        ne (Subtype.ext (eq_of_subset_of_card_le sub (least T (mem_filter.2 ⟨mem_univ _, hT⟩))))
      rw [mon, prod_eq_zero inT (ite_eq_right notS), zero_mul]
  have := LowDegree.le_pr_one ((degLE_mon_dotProduct ψ).add (.const b)) hP
  simp only [F2.add_eq_one_iff] at this
  rw [Law.pr_not] at this
  linarith

theorem card_monomial_le : Fintype.card (Monomial n d) ≤ (n + 1) ^ d := by
  have few := card_filter_powerset_card_le (univ : Finset (ZMod n)) d
  rw [powerset_univ, card_univ, ZMod.card] at few
  rw [Fintype.card_subtype]
  exact (card_le_card fun S hS => mem_filter.2 ⟨mem_univ _, (mem_filter.1 hS).2.2⟩).trans few

theorem hasCirc_mon (S : Monomial n d) : HasCirc (fun P : Block n => mon d P S) n := hasCirc_monom S.val fun _ b => b

end CipherToDecoding
