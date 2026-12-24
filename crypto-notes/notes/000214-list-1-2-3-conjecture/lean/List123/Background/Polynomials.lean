import Mathlib

/-! # General facts about polynomials in many variables -/

noncomputable section

open Finset MvPolynomial

namespace List123

variable {σ R : Type*}

/-- Induction on a monomial, multiplying by one variable at a time. -/
theorem exponent_induction {motive : (σ →₀ ℕ) → Prop} (zero : motive 0)
    (succ : ∀ d i, motive d → motive (d + Finsupp.single i 1)) (d : σ →₀ ℕ) : motive d := by
  induction d using Finsupp.induction with
  | zero => exact zero
  | single_add i n d _ hn ih =>
    clear hn
    induction n with
    | zero => simpa using ih
    | succ n ih => rw [Finsupp.single_add, add_right_comm]; exact succ _ i ih

variable [CommRing R]

section Commuting

variable {A : Type*} [Semiring A] (φ : R →+* A) (x : σ → A) (hx : ∀ i j, x i * x j = x j * x i)
  (hφ : ∀ a i, φ a * x i = x i * φ a)

open scoped IsMulCommutative in
/-- Elements of any ring can be substituted for the variables, provided that they commute. -/
def evalCommuting : MvPolynomial σ R →+* A :=
  let S := Subsemiring.closure (Set.range φ ∪ Set.range x)
  have : IsMulCommutative S := Subsemiring.isMulCommutative_closure <| by
    rintro _ (⟨a, rfl⟩ | ⟨i, rfl⟩) _ (⟨b, rfl⟩ | ⟨j, rfl⟩) _
    exacts [(Commute.all a b).map φ, hφ a j, (hφ b i).symm, hx i j]
  S.subtype.comp <| eval₂Hom (φ.codRestrict S fun a => Subsemiring.subset_closure (.inl ⟨a, rfl⟩))
    fun i => ⟨x i, Subsemiring.subset_closure (.inr ⟨i, rfl⟩)⟩

@[simp] theorem evalCommuting_C (a : R) : evalCommuting φ x hx hφ (C a) = φ a := by simp [evalCommuting]

@[simp] theorem evalCommuting_X (i : σ) : evalCommuting φ x hx hφ (X i) = x i := by simp [evalCommuting]

end Commuting

/-- Adds the integer `u i` to each variable `i`. -/
def translate (u : σ → ℤ) : MvPolynomial σ R →+* MvPolynomial σ R := eval₂Hom C fun i => X i + (u i : MvPolynomial σ R)

@[simp] theorem translate_C (u : σ → ℤ) (a : R) : translate u (C a) = C a := eval₂_C ..

@[simp] theorem translate_X (u : σ → ℤ) (i : σ) : translate u (X i : MvPolynomial σ R) = X i + (u i : MvPolynomial σ R) :=
  eval₂_X ..

theorem translate_translate_neg (u : σ → ℤ) (p : MvPolynomial σ R) : translate u (translate (-u) p) = p := by
  induction p using MvPolynomial.induction_on <;> simp [*]

/-- A nonempty sum of distinct variables is prime. -/
theorem prime_sum_X [IsDomain R] [UniqueFactorizationMonoid R] {I : Finset σ} (hI : I.Nonempty) :
    Prime (∑ i ∈ I, X i : MvPolynomial σ R) := by
  classical
  obtain ⟨k, hk⟩ := hI
  have one : (∑ i ∈ I, Finsupp.single i (1 : R)) k = 1 := by simp [Finsupp.single_apply, hk]
  simpa [sumSMulX] using (irreducible_sumSMulX (∑ i ∈ I, Finsupp.single i (1 : R))
    ⟨k, Finsupp.mem_support_iff.2 (one.trans_ne one_ne_zero)⟩ fun r hr => isUnit_of_dvd_one ((hr k).trans one.dvd)).prime

variable [Fintype σ]

/-- The linear polynomial with the coefficients `v`. -/
abbrev linear : (σ → R) →ₗ[R] MvPolynomial σ R := Fintype.linearCombination R X

theorem linear_apply (v : σ → R) : linear v = ∑ i, v i • X i := rfl

theorem linear_single [DecidableEq σ] (i : σ) : linear (Pi.single i (1 : R)) = X i := by simp

theorem linear_ne_zero {v : σ → R} (hv : v ≠ 0) : linear v ≠ 0 :=
  (map_ne_zero_iff _ (linearIndependent_X σ R).fintypeLinearCombination_injective).2 hv

end List123
