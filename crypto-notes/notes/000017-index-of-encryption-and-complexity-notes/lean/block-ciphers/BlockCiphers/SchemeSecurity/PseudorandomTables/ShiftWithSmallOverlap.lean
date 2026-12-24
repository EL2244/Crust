import Mathlib
import Foundations.Bits.Degree
import Foundations.Bits.Renaming
import Foundations.Bits.Strings
import Foundations.Bridge.Circuit
import Foundations.Prob.Plant
import Foundations.Extra

/-! The characters of strings over F₂ are orthogonal and satisfy Parseval's identity. Hence, if every nontrivial
character averages at most one half over a family of shifts, then every set of density α meets one of its shifts in
density at most (α² + α)/2 (`exists_shift`). -/

noncomputable section
namespace Pke.Natural
open Finset Classical

def sgn (a : F2) : ℝ := if a = 0 then 1 else -1
theorem sgn_add (a b : F2) : sgn (a + b) = sgn a * sgn b := by
  rcases F2.eq_zero_or_one a with rfl | rfl <;> rcases F2.eq_zero_or_one b with rfl | rfl
  · simp [sgn]
  · simp [sgn]
  · simp [sgn]
  · rw [show (1 : F2) + 1 = 0 by decide]; simp [sgn]
theorem sgn_zero : sgn 0 = 1 := by simp [sgn]
theorem sgn_one : sgn 1 = -1 := by simp [sgn]
variable {Y : Type} [Fintype Y]

def chi (W T : Y → F2) : ℝ := sgn (∑ y, W y * T y)
theorem chi_comm (W T : Y → F2) : chi W T = chi T W := by simp only [chi, mul_comm]
theorem chi_add (W T S : Y → F2) : chi W (T + S) = chi W T * chi W S := by
  simp only [chi, Pi.add_apply, mul_add, sum_add_distrib, sgn_add]
theorem chi_zero (T : Y → F2) : chi 0 T = 1 := by simp [chi, sgn_zero]

theorem sum_shift {M : Type} [AddCommMonoid M] (f : (Y → F2) → M) (s : Y → F2) : ∑ T, f (T + s) = ∑ T, f T :=
  Equiv.sum_comp (Equiv.addRight s) f

theorem orth (T : Y → F2) : ∑ W, chi T W = if T = 0 then (Fintype.card (Y → F2) : ℝ) else 0 := by
  split_ifs with h
  · subst h; simp [chi_zero]
  · obtain ⟨y, hy⟩ : ∃ y, T y ≠ 0 := by
      by_contra! all
      exact h (funext all)
    have one : T y = 1 := (F2.eq_zero_or_one _).resolve_left hy
    have e : chi T (Pi.single y 1) = -1 := by
      unfold chi
      rw [Finset.sum_eq_single y (fun z _ hz => by rw [Pi.single_eq_of_ne hz, mul_zero]) (by simp)]
      rw [Pi.single_eq_same, one, mul_one, sgn_one]
    have := sum_shift (fun W => chi T W) (Pi.single y 1)
    simp only [chi_add, e, mul_neg, mul_one, sum_neg_distrib] at this
    linarith

theorem add_add_eq_zero (T T' s : Y → F2) : T + T' + s = 0 ↔ T' = T + s := by
  constructor
  · intro h
    funext y
    have := congrFun h y
    simp only [Pi.add_apply, Pi.zero_apply] at this ⊢
    revert this
    generalize T y = a; generalize T' y = b; generalize s y = c
    revert a b c; decide
  · rintro rfl
    funext y
    simp only [Pi.add_apply, Pi.zero_apply]
    generalize T y = a; generalize s y = c
    revert a c; decide

def hat (f : (Y → F2) → ℝ) (W : Y → F2) : ℝ := ∑ T, f T * chi W T

theorem parseval (f : (Y → F2) → ℝ) (s : Y → F2) :
    ∑ W, hat f W ^ 2 * chi W s = Fintype.card (Y → F2) * ∑ T, f T * f (T + s) := by
  have (W : Y → F2) : hat f W ^ 2 * chi W s = ∑ T, ∑ T', f T * f T' * chi (T + T' + s) W := by
    rw [sq, hat, sum_mul, sum_mul]
    refine sum_congr rfl fun T _ => ?_
    rw [mul_sum, sum_mul]
    refine sum_congr rfl fun T' _ => ?_
    rw [chi_comm (T + T' + s), chi_add, chi_add]; ring
  simp only [this]
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun T _ => ?_
  rw [sum_comm]
  simp only [← mul_sum, orth, add_add_eq_zero, mul_ite, mul_zero]
  rw [sum_ite_eq']
  simp only [mem_univ, ite_true]; ring

/-- If each nontrivial character averages to at most one half over the shifts,
then some shift has small overlap. -/
theorem exists_shift {Ω : Type} [Fintype Ω] [Nonempty Ω] (s : Ω → Y → F2)
    (bias : ∀ W ≠ 0, 2 * ∑ ω, chi W (s ω) ≤ Fintype.card Ω) (f : (Y → F2) → ℝ) (idem : ∀ T, f T * f T = f T) :
    ∃ ω, 2 * (Fintype.card (Y → F2) * ∑ T, f T * f (T + s ω)) ≤
      (∑ T, f T) ^ 2 + Fintype.card (Y → F2) * ∑ T, f T := by
  by_contra! big
  have lt := Finset.sum_lt_sum_of_nonempty (s := (univ : Finset Ω)) univ_nonempty fun ω _ => big ω
  simp only [← parseval] at lt
  rw [← mul_sum, sum_comm] at lt
  have total := parseval f 0
  simp only [chi_comm _ (0 : Y → F2), chi_zero, mul_one, add_zero, idem] at total
  have zero : hat f 0 = ∑ T, f T := by simp only [hat, chi_zero, mul_one]
  have each (W : Y → F2) : 2 * ∑ ω, hat f W ^ 2 * chi W (s ω) ≤
      Fintype.card Ω * (hat f W ^ 2 + if W = 0 then hat f W ^ 2 else 0) := by
    rw [← mul_sum]
    split_ifs with h
    · subst h
      simp only [chi_zero, sum_const, card_univ, nsmul_eq_mul, mul_one]
      exact le_of_eq (by ring)
    · have := mul_le_mul_of_nonneg_left (bias W h) (sq_nonneg (hat f W))
      linarith
  have all := Finset.sum_le_sum (s := univ) fun W _ => each W
  rw [← mul_sum, ← mul_sum, sum_add_distrib, sum_ite_eq', total] at all
  simp only [mem_univ, ite_true, zero, sum_const, card_univ, nsmul_eq_mul] at all lt
  linarith

end Pke.Natural
