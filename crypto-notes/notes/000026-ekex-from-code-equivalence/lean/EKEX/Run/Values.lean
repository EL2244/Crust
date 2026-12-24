import EKEX.Definitions.Run
import Shared.Probability.Basic

/-! # The two stories tell the same numbers

Suppose that the two coins agree. Then the values of Alice's commitments are uniform and independent, and each change that
Bob makes is one fixed function of them. Neither fact depends on the coin. This is the paper's recurrence lemma. -/

noncomputable section
namespace EKEX.Run
open Finset hiding mk
open PowerSeries

theorem coefficient_even (i : ℕ) (even : i % 2 = 0) : coefficient i = 0 := by
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    match i with
    | 0 => rw [coefficient]
    | 1 => omega
    | i + 2 =>
      rw [coefficient, sum_eq_zero, neg_zero, zero_div]
      intro j _
      have := j.2
      by_cases h : j.1 % 2 = 0
      · rw [ih (i - j) (by omega) (by omega), mul_zero]
      · rw [ih (j + 1) (by omega) (by omega), zero_mul]

/-- The product of Λ with the sequence `f`. -/
def convolve (f : ℕ → F) (k : ℕ) : F := ∑ j ∈ range (k + 1), coefficient j * f (k - j)

theorem coeff_convolve (f : ℕ → F) (k : ℕ) : coeff k (mk coefficient * mk f) = convolve f k := by
  rw [coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk]; simp only [coeff_mk, convolve]

theorem series_equation : mk coefficient + mk coefficient = X * (1 - mk coefficient * mk coefficient : F⟦X⟧) := by
  have half (x : F) : x / 2 + x / 2 = x := by
    have : (2 : F) ≠ 0 := by decide
    field_simp; ring
  ext k
  rw [map_add, coeff_mk]
  match k with
  | 0 => simp [coefficient]
  | 1 => rw [coeff_succ_X_mul, map_sub, coeff_convolve, coefficient, half]; simp [convolve, coefficient]
  | k + 2 =>
    rw [coeff_succ_X_mul, map_sub, coeff_convolve, coefficient, half, convolve, sum_range_succ, sum_range_succ', sum_range]
    simp [coefficient_even 0, coeff_one]

/-- The heart of the matter, for one entry of the values. Alice supplies `f k` at the places of one parity, and Bob
supplies `g (k + 1)` at the others. -/
theorem stories_agree (a : ℕ) (f g x : ℕ → F) (start : g 0 = 0)
    (told : ∀ k, x k = if (k + a) % 2 = 1 then f k else g (k + 1) - convolve f k) (k : ℕ) :
    x k + convolve x k = if (k + a) % 2 = 0 then g (k + 1) else convolve g (k + 1) + 2 * convolve f (k + 1) := by
  let part (f : ℕ → F) : F⟦X⟧ := mk fun k => if (k + a) % 2 = 1 then f k else 0
  have own (f k) : coeff k (part f) = if (k + a) % 2 = 1 then f k else 0 := coeff_mk ..
  have other (f k) : coeff k (mk coefficient * part f) = if (k + a) % 2 = 1 then 0 else convolve f k := by
    have term : ∀ j ∈ range (k + 1), coefficient j * (if (k - j + a) % 2 = 1 then f (k - j) else 0) =
        if (k + a) % 2 = 1 then 0 else coefficient j * f (k - j) := fun j hj => by
      have := mem_range.1 hj
      by_cases even : j % 2 = 0
      · simp [coefficient_even j even]
      · split_ifs <;> first | omega | simp
    rw [coeff_convolve, convolve, sum_congr rfl term]
    split_ifs <;> simp [convolve]
  have series : X * mk x = X * (part f - mk coefficient * part f) + part g := by
    ext k
    rcases k with _ | k
    · rw [map_add, coeff_zero_X_mul, coeff_zero_X_mul, own, start]; simp
    · rw [map_add, coeff_succ_X_mul, coeff_succ_X_mul, map_sub, own, own, other, coeff_mk, told]
      split_ifs <;> first | omega | ring
  have changes : X * (mk x + mk coefficient * mk x) =
      part g + mk coefficient * part g + mk coefficient * part f + mk coefficient * part f := by
    linear_combination (1 + mk coefficient) * series - part f * series_equation
  have := congrArg (coeff (k + 1)) changes
  rw [coeff_succ_X_mul, map_add, coeff_convolve, coeff_mk] at this
  simp only [this, map_add, own, other]
  split_ifs <;> first | omega | ring

variable {last : ℕ}

/-- Λ at `t = k - 1`, which also makes sense for `t = -1`. -/
def Λbefore (ξ : ℤ → Value) (k : ℕ) : Value := fun i => convolve (fun k => ξ (k - 1) i) k

theorem Λ_eq (ξ : ℤ → Value) (t : ℕ) : Λ ξ t = Λbefore ξ (t + 1) := by
  ext i
  rw [Λ, Finset.sum_apply]
  refine sum_congr rfl fun j hj => ?_
  have := mem_range.1 hj
  rw [show (t : ℤ) - j = (t + 1 - j : ℕ) - 1 by omega]; rfl

/-- The values of Alice's commitments when both coins are `a` and the parties have drawn `A` and `B`. Entry `k` belongs to
`t = k - 1`. -/
def numbers (a : Bool) (A B : Fin (last + 3) → Value) (k : Fin (last + 3)) : Value :=
  if (k + a.toNat) % 2 = 1 then A k else B (k + 1) - Λbefore (Secrets.ξ (a, A)) k

/-- The paper's `x t`. -/
def told (N : Fin (last + 3) → Value) : ℤ → Value := Secrets.ξ (false, N)

/-- **The numbers are uniform,** in either story. -/
theorem numbers_uniform (a : Bool) : ((unif _).bind fun A => law (numbers (last := last) a A)) = unif _ := by
  have shift (A : Fin (last + 3) → Value) :
      law (numbers a A) = law fun (B : Fin (last + 3) → Value) k => if ¬(k.1 + a.toNat) % 2 = 1 then B k else A k := by
    have : Function.Bijective fun (B : Fin (last + 3) → Value) (k : Fin (last + 3)) =>
        B (k + 1) - Λbefore (Secrets.ξ (a, A)) k :=
      Finite.injective_iff_bijective.1 fun B B' h => funext fun k => by simpa using congrFun h (k - 1)
    refine Eq.trans ?_ (law_comp (law_bijective this) _)
    simp only [ite_not]; rfl
  simp only [shift]
  simp only [law, unif_fun (Fin (last + 3)) Value]
  exact Law.pi_resample _ _

theorem drawn_eq (s : Secrets last) {k : ℕ} (h : k < last + 3) : s.drawn (k - 1) = s.2 ⟨k, h⟩ := by
  rw [Secrets.drawn, dite_eq_left (by omega)]; simp

variable (a : Bool) (A B : Fin (last + 3) → Value)

theorem told_numbers {k : ℕ} (h : k ≤ last + 1) : told (numbers a A B) (k - 1) =
    if (k + a.toNat) % 2 = 1 then Secrets.ξ (a, A) (k - 1) else Secrets.η (a, B) k - Λbefore (Secrets.ξ (a, A)) k := by
  have next : Secrets.drawn (a, B) k = B (⟨k, by omega⟩ + 1) := by
    rw [show (k : ℤ) = (k + 1 : ℕ) - 1 by omega, drawn_eq _ (by omega)]
    exact congrArg B (Fin.ext (by simp [Fin.val_add, Nat.mod_eq_of_lt (show k + 1 < last + 3 by omega)]))
  ext i
  split_ifs with own
  · simp only [told, Secrets.ξ, drawn_eq _ (show k < last + 3 by omega), numbers, own, ite_true]
  · rw [told, Secrets.ξ, drawn_eq _ (show k < last + 3 by omega)]
    simp only [numbers, own, ite_false, Pi.sub_apply, Secrets.η, next]
    split_ifs with h₁ h₂ h₂
    · obtain rfl : k = 0 := by omega
      simp [Λbefore, convolve, coefficient]
    · exact absurd (.inr ⟨by omega, h₁.2⟩) h₂
    · obtain ⟨_, low⟩ := h₂.resolve_left (by simp)
      exact absurd ⟨by omega, low⟩ h₁
    · rfl

/-- **Bob's change is a function of the numbers,** the same in either story. -/
theorem change_numbers {t : ℕ} (h : t ≤ last) :
    told (numbers a A B) (t - 1) + Λbefore (told (numbers a A B)) t =
      if (t + a.toNat) % 2 = 0 then Secrets.η (a, B) t else Λ (Secrets.η (a, B)) t + 2 • Λ (Secrets.ξ (a, A)) t := by
  ext i
  let x (k : ℕ) : F := (if (k + a.toNat) % 2 = 1 then Secrets.ξ (a, A) (k - 1)
    else Secrets.η (a, B) k - Λbefore (Secrets.ξ (a, A)) k) i
  have same {k : ℕ} (h : k ≤ last + 1) : told (numbers a A B) (k - 1) i = x k := congrFun (told_numbers a A B h) i
  have sum : Λbefore (told (numbers a A B)) t i = convolve x t := by
    unfold Λbefore convolve
    exact sum_congr rfl fun j _ => congrArg (coefficient j * ·) (same (k := t - j) (by omega))
  rw [Pi.add_apply, sum, same (by omega), stories_agree a.toNat (fun k => Secrets.ξ (a, A) (k - 1) i)
    (fun k => Secrets.η (a, B) (k - 1) i) x (by simp [Secrets.η]) fun k => by simp only [x]; split_ifs <;> simp [Λbefore]]
  split_ifs <;> simp [Λ_eq, Λbefore]

end EKEX.Run
