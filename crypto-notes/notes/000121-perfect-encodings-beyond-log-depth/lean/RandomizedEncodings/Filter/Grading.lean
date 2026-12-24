import RandomizedEncodings.Filter.Digits
import RandomizedEncodings.Filter.Coefficients
import Shared.Algebra.MvPolynomial.Functions

/-!
# Grading monomials by their digit sums

The field has `q ^ j` elements. We write an exponent by its `j` digits in base `q`, so that a monomial in the variables
`β v` is a monomial in their conjugates `β v ^ q ^ d`, and its digit sum is its degree in them. A carry lowers the digit
sum by `q - 1`. So within a range of `q - 1` digit sums, products with a carry cannot be seen (`digitCoeff_monomial`).
Neither can products whose degree is too low (`digitCoeff_eq_zero`).
-/

noncomputable section

namespace RandomizedEncodings.PowerFilter

open Finset

variable {F V : Type} [Field F] [Fintype V] {q j : ℕ}

/-- The conjugate `β v ^ q ^ d`, for `s = (v, d)`. -/
def conjugate (q j : ℕ) (β : V → F) (s : V × Fin j) : F := β s.1 ^ q ^ (s.2 : ℕ)

/-- The monomial whose exponents have the digits `e`. A digit may be `q` or more. -/
def digitMonomial (q : ℕ) (e : V × Fin j → ℕ) (β : V → F) : F := ∏ s, conjugate q j β s ^ e s

theorem digitMonomial_add (e e' : V × Fin j → ℕ) (β : V → F) :
    digitMonomial q (e + e') β = digitMonomial q e β * digitMonomial q e' β := by
  simp only [digitMonomial, Pi.add_apply, pow_add, prod_mul_distrib]

theorem digitMonomial_eq (e : V × Fin j → ℕ) (β : V → F) :
    digitMonomial q e β = ∏ v, β v ^ ofDigits q fun d => e (v, d) := by
  simp only [digitMonomial, conjugate, Fintype.prod_prod_type, pow_ofDigits]

/-- A power of a linear form has the digit sum of the exponent as its degree in the conjugates. -/
theorem hasDegreeLEIn_pow [CharP F 2] {k : ℕ} (hq : q = 2 ^ k) (ξ : V → F) (D : Fin j → ℕ) :
    HasDegreeLEIn (conjugate q j) (fun β : V → F => (∑ v, ξ v * β v) ^ ofDigits q D) (∑ d, D d) := by
  have linear (d : Fin j) : HasDegreeLEIn (conjugate q j) (fun β : V → F => (∑ v, ξ v * β v) ^ q ^ (d : ℕ)) 1 := by
    refine (HasDegreeLEIn.sum (I := univ) fun v _ =>
      (HasDegreeLEIn.coord (v := conjugate (F := F) q j) (v, d)).const_mul (ξ v ^ q ^ (d : ℕ))).congr fun β => ?_
    simp only [conjugate, ← mul_pow]
    rw [hq, ← pow_mul, sum_pow_char_pow]
  simpa only [pow_ofDigits, mul_one] using HasDegreeLEIn.prod (I := univ) fun d _ => (linear d).pow (D d)

variable [DecidableEq V]

theorem digitMonomial_single (s : V × Fin j) (n : ℕ) (β : V → F) :
    digitMonomial q (Pi.single s n) β = conjugate q j β s ^ n := by
  rw [digitMonomial, prod_eq_single s (fun s' _ h => by simp [h]) (by simp), Pi.single_eq_same]

theorem sum_add_single (e : V × Fin j → ℕ) (s : V × Fin j) (n : ℕ) :
    ∑ s', (e + Pi.single s n : V × Fin j → ℕ) s' = ∑ s', e s' + n := by
  simp [sum_add_distrib, Pi.single_apply]

variable [Fintype F]

/-- The weight of the value at `β` in the coefficient of the monomial with the digits `e`. -/
def digitWeight (q : ℕ) (e : V × Fin j → ℕ) (β : V → F) : F := ∏ v, coeffWeight (ofDigits q fun d => e (v, d)) (β v)

/-- The coefficient in `f` of the monomial with the digits `e`. -/
def digitCoeff (q : ℕ) (e : V × Fin j → ℕ) (f : (V → F) → F) : F := ∑ β, digitWeight q e β * f β

/-- A carry moves to the next digit, or from the last digit to the first. -/
theorem exists_carry (hF : Fintype.card F = q ^ j) {e : V × Fin j → ℕ} {s : V × Fin j} (hs : q ≤ e s) :
    ∃ e' : V × Fin j → ℕ, ∑ s, e' s + q = ∑ s, e s + 1 ∧ digitMonomial (F := F) q e = digitMonomial q e' := by
  obtain ⟨e, rfl⟩ : ∃ e₀, e = e₀ + Pi.single s q :=
    ⟨e - Pi.single s q, funext fun s' => by by_cases h : s' = s <;> simp [h, hs]⟩
  obtain ⟨s', hs'⟩ : ∃ s', ∀ β : V → F, conjugate q j β s ^ q = conjugate q j β s' := by
    simp only [conjugate, ← pow_mul, ← pow_succ]
    by_cases h : (s.2 : ℕ) + 1 < j
    · exact ⟨(s.1, ⟨_, h⟩), fun _ => rfl⟩
    · refine ⟨(s.1, ⟨0, s.2.pos⟩), fun β => ?_⟩
      rw [show (s.2 : ℕ) + 1 = j by have := s.2.2; omega, ← hF, FiniteField.pow_card]
      simp
  refine ⟨e + Pi.single s' 1, by rw [sum_add_single, sum_add_single]; omega, funext fun β => ?_⟩
  rw [digitMonomial_add, digitMonomial_add, digitMonomial_single, digitMonomial_single, hs', pow_one]

theorem digitCoeff_monomial (hF : Fintype.card F = q ^ j) (hq : 2 ≤ q) {t : V × Fin j → ℕ} (ht : ∀ s, t s < q)
    {e : V × Fin j → ℕ} (he : ∑ s, e s < ∑ s, t s + (q - 1)) :
    digitCoeff q t (digitMonomial (F := F) q e) = if e = t then 1 else 0 := by
  induction hn : ∑ s, e s using Nat.strong_induction_on generalizing e with
  | _ n ih =>
    by_cases reduced : ∀ s, e s < q
    · simp only [digitCoeff, digitWeight, digitMonomial_eq]
      rw [sum_prod_coeffWeight (fun v => hF ▸ ofDigits_lt fun d => ht (v, d))
        fun v => hF ▸ ofDigits_lt fun d => reduced (v, d)]
      refine if_congr ⟨fun h => funext fun s => ?_, fun h => by rw [h]⟩ rfl rfl
      exact congrFun (ofDigits_injective (fun d => reduced (s.1, d)) (fun d => ht (s.1, d)) (congrFun h s.1)) s.2
    · obtain ⟨s, hs⟩ := not_forall.1 reduced
      obtain ⟨e', lower, same⟩ := exists_carry (F := F) hF (not_lt.1 hs)
      rw [same, ih (∑ s, e' s) (by omega) (by omega) rfl, ite_eq_right, ite_eq_right]
      · rintro rfl; exact reduced ht
      · rintro rfl; omega

theorem digitCoeff_eq_zero (hF : Fintype.card F = q ^ j) (hq : 2 ≤ q) {t : V × Fin j → ℕ} (ht : ∀ s, t s < q)
    {f : (V → F) → F} {n : ℕ} (hf : HasDegreeLEIn (conjugate q j) f n) :
    ∀ e : V × Fin j → ℕ, ∑ s, e s + n < ∑ s, t s → digitCoeff q t (fun β => digitMonomial q e β * f β) = 0 := by
  induction hf using HasDegreeLEIn.induction with
  | const a n =>
    intro e he
    have := digitCoeff_monomial (F := F) hF hq ht (e := e) (by omega)
    rw [ite_eq_right (by rintro rfl; omega), digitCoeff] at this
    simp only [digitCoeff, ← mul_assoc, ← sum_mul, this, zero_mul]
  | add f g n _ _ ihf ihg =>
    intro e he
    simp only [digitCoeff] at ihf ihg
    simp only [digitCoeff, mul_add, sum_add_distrib, ihf e he, ihg e he, add_zero]
  | mul_coord f n s _ ih =>
    intro e he
    rw [← ih (e + Pi.single s 1) (by rw [sum_add_single]; omega)]
    congr 1
    funext β
    rw [digitMonomial_add, digitMonomial_single]
    ring

end RandomizedEncodings.PowerFilter
