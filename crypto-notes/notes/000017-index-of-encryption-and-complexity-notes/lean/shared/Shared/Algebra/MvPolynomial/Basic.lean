import Shared.Algebra.MvPolynomial.Defs

/-! Supplements to Mathlib's rules for the coefficients, values and degrees of polynomials in many variables. -/

noncomputable section

open Finset

/-- Mathlib writes the degree of a monomial in two ways: the left in `IsHomogeneous`'s lemmas, the right in `totalDegree`. -/
theorem Finsupp.degree_eq_sum_id {σ : Type*} (s : σ →₀ ℕ) : s.degree = s.sum fun _ e => e := rfl

theorem Finsupp.sum_id_add {σ : Type*} (s t : σ →₀ ℕ) :
    ((s + t).sum fun _ e => e) = (s.sum fun _ e => e) + t.sum fun _ e => e := map_add degree s t

theorem Finsupp.sum_id_eq_sum {σ : Type*} [Fintype σ] (s : σ →₀ ℕ) : (s.sum fun _ e => e) = ∑ i, s i := degree_eq_sum s

theorem Finsupp.le_sum_id {σ : Type*} (s : σ →₀ ℕ) (i : σ) : s i ≤ s.sum fun _ e => e := le_degree i s

namespace MvPolynomial

variable {σ τ ι R S : Type*}

section CommSemiring
variable [CommSemiring R] [CommSemiring S] {p q : MvPolynomial σ R} {s : σ →₀ ℕ} {d e : ℕ} {i : σ}

/-! ### Coefficients and values -/

/-- Every monomial of a product is the product of a monomial of each factor. -/
theorem exists_add_of_mem_support_mul (h : s ∈ support (p * q)) : ∃ t ∈ p.support, ∃ u ∈ q.support, t + u = s := by
  classical exact Finset.mem_add.1 (support_mul p q h)

theorem eq_sum_of_support_subset {I : Finset (σ →₀ ℕ)} (h : p.support ⊆ I) : p = ∑ s ∈ I, monomial s (p.coeff s) :=
  (as_sum p).trans <| sum_subset h fun s _ hs => by rw [notMem_support_iff.1 hs, map_zero]

/-- The value at the origin is the constant term. -/
theorem eval_zero_eq_coeff_zero (p : MvPolynomial σ R) : eval 0 p = p.coeff 0 := by rw [eval_zero]; rfl

theorem eval_bind₁ (x : τ → R) (q : σ → MvPolynomial τ R) (p) :
    eval x (bind₁ q p) = eval (fun i => eval x (q i)) p := aeval_bind₁ x q p

/-- The value depends only on the variables that occur. -/
theorem eval₂_congr_vars (f : R →+* S) {x y : σ → S} (h : ∀ i ∈ p.vars, x i = y i) : eval₂ f x p = eval₂ f y p :=
  eval₂Hom_congr' (f₁ := f) rfl (fun i hi _ => h i hi) rfl

theorem eval_congr_vars {x y : σ → R} (h : ∀ i ∈ p.vars, x i = y i) : eval x p = eval y p := eval₂_congr_vars _ h

/-! ### Total degree -/

theorem totalDegree_le_iff : p.totalDegree ≤ d ↔ ∀ s ∈ p.support, (s.sum fun _ e => e) ≤ d := Finset.sup_le_iff

theorem sum_le_totalDegree [Fintype σ] (h : s ∈ p.support) : ∑ i, s i ≤ p.totalDegree :=
  s.sum_id_eq_sum ▸ le_totalDegree h

theorem exists_mem_support_eq_totalDegree (h : p ≠ 0) : ∃ s ∈ p.support, (s.sum fun _ e => e) = p.totalDegree :=
  (exists_mem_eq_sup _ (support_nonempty.2 h) _).imp fun _ h => ⟨h.1, h.2.symm⟩

theorem totalDegree_X_le (i : σ) : totalDegree (X i : MvPolynomial σ R) ≤ 1 :=
  (totalDegree_monomial_le ..).trans_eq (Finsupp.sum_single_index rfl)

theorem totalDegree_add_le (hp : p.totalDegree ≤ d) (hq : q.totalDegree ≤ d) : totalDegree (p + q) ≤ d :=
  (totalDegree_add p q).trans (max_le hp hq)

theorem totalDegree_mul_le (hp : p.totalDegree ≤ d) (hq : q.totalDegree ≤ e) : totalDegree (p * q) ≤ d + e :=
  (totalDegree_mul p q).trans (Nat.add_le_add hp hq)

theorem totalDegree_C_mul_le (a : R) (p : MvPolynomial σ R) : totalDegree (C a * p) ≤ p.totalDegree := by
  simpa using totalDegree_mul (C a) p

theorem totalDegree_map_le (f : R →+* S) (p : MvPolynomial σ R) : totalDegree (map f p) ≤ p.totalDegree :=
  sup_mono (support_map_subset f p)

/-- A bound on the degree after substitution, monomial by monomial. -/
theorem totalDegree_bind₁_le_of_forall {q : σ → MvPolynomial τ R}
    (h : ∀ s ∈ p.support, ∑ i ∈ s.support, s i * (q i).totalDegree ≤ d) : totalDegree (bind₁ q p) ≤ d :=
  totalDegree_finsetSum_le fun s hs => (totalDegree_C_mul_le ..).trans <| (totalDegree_finsetProd ..).trans <|
    (sum_le_sum fun _ _ => totalDegree_pow ..).trans (h s hs)

/-- Degrees multiply under substitution. -/
theorem totalDegree_bind₁_le {q : σ → MvPolynomial τ R} (h : ∀ i, (q i).totalDegree ≤ e) (p : MvPolynomial σ R) :
    totalDegree (bind₁ q p) ≤ p.totalDegree * e :=
  totalDegree_bind₁_le_of_forall fun _ hs => (sum_le_sum fun i _ => Nat.mul_le_mul_left _ (h i)).trans <|
    (sum_mul ..).symm.trans_le (Nat.mul_le_mul_right e (le_totalDegree hs))

/-! ### The degree in one variable -/

theorem totalDegree_le_sum_degreeOf [Fintype σ] (p : MvPolynomial σ R) : p.totalDegree ≤ ∑ i, degreeOf i p :=
  totalDegree_le_iff.2 fun s h => s.sum_id_eq_sum.trans_le (sum_le_sum fun i _ => monomial_le_degreeOf i h)

theorem degreeOf_monomial_le (s : σ →₀ ℕ) (i : σ) (a : R) : degreeOf i (monomial s a) ≤ s i :=
  degreeOf_le_iff.2 fun t h => by rw [mem_singleton.1 (support_monomial_subset h)]

theorem degreeOf_X_le [DecidableEq σ] (i j : σ) : degreeOf i (X j : MvPolynomial σ R) ≤ if i = j then 1 else 0 :=
  (degreeOf_monomial_le ..).trans_eq (by simp [Finsupp.single_apply, eq_comm])

theorem degreeOf_smul_le (i : σ) (a : R) (p : MvPolynomial σ R) : degreeOf i (a • p) ≤ degreeOf i p :=
  smul_eq_C_mul p a ▸ degreeOf_C_mul_le p i a

theorem degreeOf_finsetSum_le {I : Finset ι} {p : ι → MvPolynomial σ R} (h : ∀ j ∈ I, degreeOf i (p j) ≤ d) :
    degreeOf i (∑ j ∈ I, p j) ≤ d := (degreeOf_sum_le i I p).trans (Finset.sup_le h)

end CommSemiring

theorem totalDegree_sub_le [CommRing R] {p q : MvPolynomial σ R} {d : ℕ} (hp : p.totalDegree ≤ d)
    (hq : q.totalDegree ≤ d) : totalDegree (p - q) ≤ d := (totalDegree_sub p q).trans (max_le hp hq)

end MvPolynomial
