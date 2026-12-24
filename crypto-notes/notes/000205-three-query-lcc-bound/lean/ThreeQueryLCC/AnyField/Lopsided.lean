import Shared.Algebra.MvPolynomial.Homogeneous
import Shared.Algebra.MvPolynomial.Multiplicity

/-!
# The most lopsided monomial (the claim in Lemma 11.2)

Let `Q` be a homogeneous polynomial, and let `α` be its monomial whose exponents have the largest sum of squares.
Suppose that `α` has the same exponent `d > 0` throughout a set `T`. Then shifting the variables of `T` changes `Q` in a
way that no shift of fewer variables can imitate: to do so it would need a monomial in which the same total degree is
piled up less evenly.

The shifted polynomial `Q (y + β)` is `taylor β Q`. Since `Q` is homogeneous, we can do without the paper's extra
variable `t`.
-/

noncomputable section

namespace ThreeQueryLCC.AnyField

open Finset MvPolynomial

variable {F ι : Type} [Field F] [Fintype ι]

/-- The coefficient of `y ^ s` in `(y + β) ^ a`. -/
def shiftCoeff (β : ι → F) (a s : ι → ℕ) : F := ∏ j, β j ^ (a j - s j) * (a j).choose (s j)

/-- The binomial theorem in every variable. -/
theorem coeff_taylor_eq (β : ι → F) (Q : MvPolynomial ι F) (s : ι →₀ ℕ) :
    (taylor β Q).coeff s = ∑ a ∈ Q.support, Q.coeff a * shiftCoeff β a s := by
  simp only [coeff_taylor, Polynomial.coeff_X_add_C_pow, shiftCoeff]

/-- A shift only lowers exponents, and only those of the variables that it moves. -/
theorem exists_eq_add_of_shiftCoeff_ne_zero {β : ι → F} {a s : ι → ℕ} (h : shiftCoeff β a s ≠ 0) :
    ∃ η : ι → ℕ, (∀ j, a j = s j + η j) ∧ ∀ j, β j = 0 → η j = 0 := by
  have factor (j) := prod_ne_zero_iff.1 h j (mem_univ j)
  refine ⟨fun j => a j - s j, fun j => (Nat.add_sub_cancel' (not_lt.1 fun lt => factor j ?_)).symm, fun j zero => ?_⟩
  · simp [Nat.choose_eq_zero_of_lt lt]
  · by_contra ne
    exact factor j (by rw [zero, zero_pow ne, zero_mul])

/-- The only way to spread the degree `d |T|` over at most `|T|` variables, with a sum of squares of at most `d² |T|`,
is to give `d` to each of `|T|` variables. -/
theorem even_of_sum_sq_le {η : ι → ℕ} {S : Finset ι} {d t : ℕ} (hd : 0 < d) (few : #S ≤ t) (out : ∀ j ∉ S, η j = 0)
    (sum : ∑ j, η j = t * d) (squares : ∑ j, η j ^ 2 ≤ t * d ^ 2) : #S = t ∧ ∀ j ∈ S, η j = d := by
  rw [← sum_subset (subset_univ S) fun j _ h => by simp [out j h]] at sum squares
  have expand : ∑ j ∈ S, ((η j : ℤ) - d) ^ 2 = ∑ j ∈ S, (η j : ℤ) ^ 2 - 2 * (∑ j ∈ S, (η j : ℤ)) * d + #S * d ^ 2 := by
    simp [sub_sq, sum_add_distrib, sum_mul, mul_sum]
  have sum : ∑ j ∈ S, (η j : ℤ) = t * d := mod_cast sum
  have squares : ∑ j ∈ S, (η j : ℤ) ^ 2 ≤ t * d ^ 2 := mod_cast squares
  have nonneg : 0 ≤ ∑ j ∈ S, ((η j : ℤ) - d) ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  rw [sum] at expand
  obtain rfl : #S = t := few.antisymm <| Int.ofNat_le.1 <|
    le_of_mul_le_mul_right (a := (d : ℤ) ^ 2) (by linarith) (by positivity)
  refine ⟨rfl, fun j hj => ?_⟩
  have := (sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).1 (nonneg.antisymm' (by linarith)) j hj
  exact_mod_cast sub_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 this)

/-- `α` is a monomial of `Q` whose exponents have the largest sum of squares. -/
def MostLopsided (Q : MvPolynomial ι F) (α : ι →₀ ℕ) : Prop :=
  α ∈ Q.support ∧ ∀ a ∈ Q.support, ∑ j, a j ^ 2 ≤ ∑ j, α j ^ 2

/-- Where the most lopsided monomial has equal exponents, a shift cannot be replaced by one of fewer variables. -/
theorem MostLopsided.taylor_ne {Q : MvPolynomial ι F} {α : ι →₀ ℕ} {D d : ℕ} {T T' : Finset ι} {β γ : ι → F}
    (h : MostLopsided Q α) (hQ : Q.IsHomogeneous D) (hd : 0 < d) (level : ∀ j ∈ T, α j = d)
    (hβ : ∀ j, β j = 0 ↔ j ∉ T) (hγ : ∀ j ∉ T', γ j = 0) (fewer : #T' < #T) : taylor β Q ≠ taylor γ Q := by
  classical
  -- We compare the coefficients of `α'`, which is `α` without the variables of `T`.
  obtain ⟨α', hα'⟩ : ∃ α' : ι →₀ ℕ, ∀ j, α' j = if j ∈ T then 0 else α j :=
    ⟨Finsupp.equivFunOnFinite.symm _, fun _ => rfl⟩
  have split (f : ℕ → ℕ) (zero : f 0 = 0) : ∑ j, f (α j) = ∑ j, f (α' j) + #T * f d := by
    rw [show #T * f d = ∑ j, if j ∈ T then f d else 0 by simp, ← sum_add_distrib]
    exact sum_congr rfl fun j _ => by by_cases hj : j ∈ T <;> simp [hα', hj, zero, level]
  have degree (a) (ha : a ∈ Q.support) : ∑ j, a j = D := a.sum_id_eq_sum ▸ isHomogeneous_iff.1 hQ a ha
  have even {b : ι → F} {S : Finset ι} (few : #S ≤ #T) (hb : ∀ j ∉ S, b j = 0) {a} (ha : a ∈ Q.support)
      (ne : shiftCoeff b a α' ≠ 0) : #S = #T ∧ ∀ j, a j = α' j + if j ∈ S then d else 0 := by
    obtain ⟨η, add, out⟩ := exists_eq_add_of_shiftCoeff_ne_zero ne
    have sum := (degree a ha).trans ((degree α h.1).symm.trans (split id rfl))
    have squares := (h.2 a ha).trans_eq (split (· ^ 2) rfl)
    simp only [add, add_sq, sum_add_distrib, id] at sum squares
    obtain ⟨card, even⟩ := even_of_sum_sq_le hd few (fun j hj => out j (hb j hj)) (by omega) (by omega)
    exact ⟨card, fun j => by split_ifs with hj <;> simp [add, even, out, hb, hj]⟩
  have right : (taylor γ Q).coeff α' = 0 := by
    rw [coeff_taylor_eq]
    exact sum_eq_zero fun a ha => mul_eq_zero_of_right _ (of_not_not fun ne => fewer.ne (even fewer.le hγ ha ne).1)
  have left : (taylor β Q).coeff α' = Q.coeff α * shiftCoeff β α α' := by
    rw [coeff_taylor_eq]
    refine sum_eq_single_of_mem α h.1 fun a ha other => mul_eq_zero_of_right _ (of_not_not fun ne => other ?_)
    ext j
    rw [(even le_rfl (fun j => (hβ j).2) ha ne).2]
    by_cases hj : j ∈ T <;> simp [hα', hj, level]
  refine fun eq => mul_ne_zero (mem_support_iff.1 h.1) (prod_ne_zero_iff.2 fun j _ => ?_) (left ▸ eq ▸ right)
  by_cases hj : j ∈ T <;> simp [hα', hj, hβ]

end ThreeQueryLCC.AnyField
