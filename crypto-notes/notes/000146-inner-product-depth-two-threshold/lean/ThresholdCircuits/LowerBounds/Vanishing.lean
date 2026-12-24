import ThresholdCircuits.Polynomial.Statement
import Shared.Algebra.MvPolynomial.Homogeneous
import Shared.Algebra.Polynomial.Lagrange

/-!
# Orders of vanishing

A homogeneous polynomial that has low degree in the direction `S` vanishes to high order at the point `S`.
-/

noncomputable section

namespace ThresholdCircuits.LowerBounds

open Finset MvPolynomial

variable {σ : Type} {m : ℕ}

/-- If `p` vanishes to order `m` at `a`, and `x ≡ a` modulo an ideal, then `p(x)` lies in the `m`-th power of the
ideal. -/
theorem aeval_mem_pow {R S : Type} [CommRing R] [CommRing S] [Algebra R S] {p : MvPolynomial σ R} {a : σ → R}
    (h : p.VanishesToOrder a m) {J : Ideal S} {x : σ → S} (near : ∀ i, x i - algebraMap R S (a i) ∈ J) :
    aeval x p ∈ J ^ m := by
  have : aeval x p = aeval (fun i => x i - algebraMap R S (a i)) (taylor a p) := by
    simp [taylor, aeval_bind₁]
  rw [this, aeval_def, eval₂_eq]
  refine sum_mem fun s hs => Ideal.mul_mem_left _ _ (Ideal.pow_le_pow_right (h s hs) ?_)
  rw [Finsupp.sum, ← prod_pow_eq_pow_sum]
  exact Ideal.prod_mem_prod fun i _ => Ideal.pow_mem_pow (near i) _

/-- The order of vanishing is kept along every polynomial curve through the point. -/
theorem X_pow_dvd_aeval {p : MvPolynomial σ ℂ} {c : σ → Polynomial ℂ}
    (h : p.VanishesToOrder (fun i => (c i).eval 0) m) : Polynomial.X ^ m ∣ aeval c p := by
  rw [← Ideal.mem_span_singleton, ← Ideal.span_singleton_pow]
  exact aeval_mem_pow h fun i => by
    simp [Ideal.mem_span_singleton, Polynomial.X_dvd_iff, Polynomial.coeff_zero_eq_eval_zero]

theorem coeff_restrictLine (p : MvPolynomial σ ℂ) (a y : σ → ℂ) (j : ℕ) :
    (restrictLine a y p).coeff j = eval y (homogeneousComponent j (taylor a p)) := by
  have : restrictLine a y p = ∑ i ∈ range (max (taylor a p).totalDegree j + 1),
      Polynomial.monomial i (eval y (homogeneousComponent i (taylor a p))) := by
    refine Polynomial.funext fun u => ?_
    rw [eval_restrictLine, add_comm, ← eval_taylor, Polynomial.eval_finsetSum]
    conv_lhs => rw [← sum_homogeneousComponent_of_le (p := taylor a p) (le_max_left _ j), eval_sum]
    exact sum_congr rfl fun i _ => by
      rw [(homogeneousComponent_isHomogeneous i _).eval_smul, Polynomial.eval_monomial, mul_comm]
  rw [this, Polynomial.finsetSum_coeff]
  simp [Polynomial.coeff_monomial]

variable [Finite σ] {p : MvPolynomial σ ℂ} {a : σ → ℂ}

/-- The order of vanishing can be read off the lines through the point. -/
theorem vanishesToOrder_iff : p.VanishesToOrder a m ↔ ∀ y, Polynomial.X ^ m ∣ restrictLine a y p := by
  refine ⟨fun h y => X_pow_dvd_aeval (by simpa using h), fun h s hs => le_of_not_gt fun lt => ?_⟩
  have : homogeneousComponent s.degree (taylor a p) = 0 :=
    MvPolynomial.funext fun y => by simpa [coeff_restrictLine] using Polynomial.X_pow_dvd_iff.1 (h y) s.degree lt
  exact mem_support_iff.1 hs (by simpa [coeff_homogeneousComponent] using congrArg (·.coeff s) this)

theorem vanishesToOrder_of_lines
    (h : ∀ y, ∃ q : Polynomial ℂ, ∀ u : ℂ, u ≠ 0 → eval (a + u • y) p = u ^ m * q.eval u) : p.VanishesToOrder a m := by
  refine vanishesToOrder_iff.2 fun y => (h y).imp fun q hq => Polynomial.eq_of_infinite_eval_eq _ _ ?_
  exact (Set.finite_singleton 0).infinite_compl.mono fun u hu => by simp [eval_restrictLine, hq u hu]

theorem isHomogeneous_of_eval_smul (h : ∀ (u : ℂ) y, eval (u • y) p = u ^ m * eval y p) : p.IsHomogeneous m := by
  suffices homogeneousComponent m p = p from this ▸ homogeneousComponent_isHomogeneous m p
  refine MvPolynomial.funext fun y => ?_
  have : restrictLine 0 y p = Polynomial.monomial m (eval y p) :=
    Polynomial.funext fun u => by rw [eval_restrictLine, zero_add, h, Polynomial.eval_monomial, mul_comm]
  simpa [this] using (coeff_restrictLine p 0 y m).symm

/-- Degree at most `m` in the direction `a` means a zero of order `N - m` at the point `a`. -/
theorem vanishesToOrder_of_degreeAlong {N : ℕ} (hp : p.IsHomogeneous N) (h : DegreeAlongAtMost (eval · p) a m)
    (le : m ≤ N) : p.VanishesToOrder a (N - m) := by
  refine vanishesToOrder_of_lines fun y => ?_
  obtain ⟨q, degree, eq⟩ := h y
  refine ⟨q.reflect m, fun u hu => ?_⟩
  have line : a + u • y = u • (y + u⁻¹ • a) := by rw [smul_add, smul_inv_smul₀ hu, add_comm]
  have := invertibleOfNonzero (inv_ne_zero hu)
  have reflected : (q.reflect m).eval u * (u ^ m)⁻¹ = q.eval u⁻¹ := by
    simpa using q.eval₂_reflect_mul_pow (.id ℂ) u⁻¹ m degree
  rw [line, hp.eval_smul, show eval _ p = _ from eq _, ← reflected, pow_sub₀ u hu le]
  ring

/-- Degrees in two directions add. The proof interpolates along the first direction. -/
theorem degreeAlong_add {V : Type} [AddCommGroup V] [Module ℂ V] {f : V → ℂ} {S E : V} {m' : ℕ}
    (hS : DegreeAlongAtMost f S m) (hE : DegreeAlongAtMost f E m') : DegreeAlongAtMost f (S + E) (m + m') := by
  intro A
  have inj : Set.InjOn (Nat.cast : ℕ → ℂ) (range (m + 1)) := Nat.cast_injective.injOn
  choose q degree eq using fun i : ℕ => hE (A + (i : ℂ) • S)
  refine ⟨∑ i ∈ range (m + 1), Lagrange.basis (range (m + 1)) Nat.cast i * q i,
    Polynomial.natDegree_sum_le_of_forall_le _ _ fun i hi =>
      Polynomial.natDegree_mul_le_of_le (by simp [Lagrange.natDegree_basis inj hi]) (degree i), fun u => ?_⟩
  obtain ⟨r, degree', eq'⟩ := hS (A + u • E)
  rw [smul_add, add_comm (u • S), ← add_assoc, eq', Polynomial.eval_finsetSum,
    Lagrange.eval_eq_sum inj (Polynomial.mem_degreeLT.1 (by rwa [card_range, Polynomial.mem_degreeLT_succ]))]
  exact sum_congr rfl fun i _ => by rw [Polynomial.eval_mul, Lagrange.eval_basis, ← eq, ← eq', add_right_comm, mul_comm]

end ThresholdCircuits.LowerBounds
