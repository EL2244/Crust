import Shared.Algebra.MvPolynomial.Functions

/-! Restricting a polynomial in many variables to a curve or a line, and applying a polynomial in one variable to it. -/

noncomputable section

open Finset

variable {σ Ω R : Type*} [CommRing R] {d e : ℕ}

namespace MvPolynomial

theorem polynomial_eval_aeval (c : σ → Polynomial R) (p : MvPolynomial σ R) (t : R) :
    (aeval c p).eval t = eval (fun i => (c i).eval t) p := by induction p using induction_on <;> simp [*]

/-- A bound on the degree along a curve, monomial by monomial. -/
theorem natDegree_aeval_le_of_forall {c : σ → Polynomial R} {p : MvPolynomial σ R}
    (h : ∀ s ∈ p.support, ∑ i ∈ s.support, s i * (c i).natDegree ≤ d) : (aeval c p).natDegree ≤ d :=
  Polynomial.natDegree_sum_le_of_forall_le _ _ fun s hs => (Polynomial.natDegree_C_mul_le _ _).trans <|
    (Polynomial.natDegree_prod_le _ _).trans ((sum_le_sum fun _ _ => Polynomial.natDegree_pow_le).trans (h s hs))

/-- `restrictLine a b p` is the polynomial `t ↦ p (a + t • b)`. -/
def restrictLine (a b : σ → R) : MvPolynomial σ R →ₐ[R] Polynomial R :=
  aeval fun i => Polynomial.C (a i) + Polynomial.X * Polynomial.C (b i)

@[simp] theorem eval_restrictLine (a b : σ → R) (p : MvPolynomial σ R) (t : R) :
    (restrictLine a b p).eval t = eval (a + t • b) p := by
  rw [restrictLine, polynomial_eval_aeval]; exact congrArg (eval · p) (_root_.funext fun i => by simp [mul_comm t])

theorem natDegree_restrictLine_le (a b : σ → R) (p : MvPolynomial σ R) : (restrictLine a b p).natDegree ≤ p.totalDegree :=
  (aeval_natDegree_le p le_rfl _ (n := 1) fun i => by compute_degree).trans_eq (mul_one _)

/-- `restrictAxis x i p` is `p` as a polynomial in the variable `i`, with the other variables fixed as in `x`. -/
def restrictAxis [DecidableEq σ] (x : σ → R) (i : σ) : MvPolynomial σ R →ₐ[R] Polynomial R :=
  aeval fun j => if j = i then Polynomial.X else Polynomial.C (x j)

@[simp] theorem eval_restrictAxis [DecidableEq σ] (x : σ → R) (i : σ) (p : MvPolynomial σ R) (t : R) :
    (restrictAxis x i p).eval t = eval (Function.update x i t) p := by
  rw [restrictAxis, polynomial_eval_aeval]
  exact congrArg (eval · p) (_root_.funext fun j => by by_cases h : j = i <;> simp [h])

theorem natDegree_restrictAxis_le [DecidableEq σ] (x : σ → R) (i : σ) (p : MvPolynomial σ R) :
    (restrictAxis x i p).natDegree ≤ degreeOf i p :=
  natDegree_aeval_le_of_forall fun s hs => by
    rw [sum_eq_single i (fun j _ h => by simp [h]) fun h => by simp [Finsupp.notMem_support_iff.1 h], ite_eq_left rfl]
    exact (Nat.mul_le_mul (monomial_le_degreeOf i hs) Polynomial.natDegree_X_le).trans_eq (mul_one _)

theorem eval_polynomial_aeval (x : σ → R) (p : MvPolynomial σ R) (g : Polynomial R) :
    eval x (Polynomial.aeval p g) = g.eval (eval x p) := by induction g using Polynomial.induction_on' <;> simp [*]

theorem totalDegree_polynomial_aeval_le (p : MvPolynomial σ R) (g : Polynomial R) :
    totalDegree (Polynomial.aeval p g) ≤ g.natDegree * p.totalDegree := by
  rw [Polynomial.aeval_eq_sum_range]
  exact totalDegree_finsetSum_le fun k hk => (totalDegree_smul_le ..).trans <| (totalDegree_pow ..).trans <|
    Nat.mul_le_mul_right _ (Nat.le_of_lt_succ (mem_range.1 hk))

theorem degreeOf_polynomial_aeval_le (i : σ) (p : MvPolynomial σ R) (g : Polynomial R) :
    degreeOf i (Polynomial.aeval p g) ≤ g.natDegree * degreeOf i p := by
  rw [Polynomial.aeval_eq_sum_range]
  exact degreeOf_finsetSum_le fun k hk => (degreeOf_smul_le ..).trans <| (degreeOf_pow_le ..).trans <|
    Nat.mul_le_mul_right _ (Nat.le_of_lt_succ (mem_range.1 hk))

end MvPolynomial

open MvPolynomial

theorem HasDegreeLE.exists_polynomial_on_line {f : (σ → R) → R} (hf : HasDegreeLE f d) (a b : σ → R) :
    ∃ g : Polynomial R, g.natDegree ≤ d ∧ ∀ t, f (a + t • b) = g.eval t :=
  have ⟨p, hp, ep⟩ := hf
  ⟨restrictLine a b p, (natDegree_restrictLine_le a b p).trans hp, by simp [ep]⟩

theorem HasDegreeLEIn.polynomial_eval {v : Ω → σ → R} {f : Ω → R} (hf : HasDegreeLEIn v f d) {g : Polynomial R}
    (hg : g.natDegree ≤ e) : HasDegreeLEIn v (fun x => g.eval (f x)) (e * d) :=
  have ⟨p, hp, ep⟩ := hf
  ⟨_, (totalDegree_polynomial_aeval_le p g).trans (Nat.mul_le_mul hg hp), by simp [ep, eval_polynomial_aeval]⟩
