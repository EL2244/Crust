import Shared.Algebra.Codes.Bivariate

/-! # Sudan's list decoding of Reed–Solomon codes

Given a set `Z` of points in the plane, find a nonzero `Q(X, Y)` of small weighted degree that vanishes on `Z`.
Every polynomial `ψ` of low degree whose graph meets `Z` often then has `Q(X, ψ(X)) = 0`. -/

open Finset Polynomial Polynomial.Bivariate

namespace Sudan

variable {F : Type*} [Field F] {e Δ : ℕ} {Z : Finset (F × F)} {Q : F[X][X]}

/-- Every monomial `X ^ i Y ^ j` of `Q` has `i + e j ≤ Δ`. -/
def WeightedDegreeLE (Q : F[X][X]) (e Δ : ℕ) : Prop := ∀ i j, (Q.coeff j).coeff i ≠ 0 → i + e * j ≤ Δ

/-- The exponents `(i, j)` with `i + e j ≤ Δ`. -/
def monomials (e Δ : ℕ) : Finset (ℕ × ℕ) := {m ∈ range (Δ + 1) ×ˢ range (Δ / e + 1) | m.1 + e * m.2 ≤ Δ}

/-- There are more than `Δ² / 2 e` of them. -/
theorem sq_lt_card_monomials (he : 0 < e) (Δ : ℕ) : Δ ^ 2 < 2 * e * #(monomials e Δ) := by
  have rows : #(monomials e Δ) = ∑ j ∈ range (Δ / e + 1), (Δ + 1 - e * j) := by
    rw [monomials, card_filter, sum_product, sum_comm]
    refine sum_congr rfl fun j _ => ?_
    rw [← card_filter, ← card_range (Δ + 1 - e * j)]
    exact congrArg card (Finset.ext fun i => by simp only [mem_filter, mem_range]; omega)
  have total (L : ℕ) : e * L ≤ Δ → 2 * ∑ j ∈ range (L + 1), (Δ + 1 - e * j) + (L + 1) * (e * L) = (L + 1) * (2 * Δ + 2) := by
    induction L with
    | zero => intro _; simp; omega
    | succ L ih =>
      intro h
      have h1 := ih (le_trans (Nat.mul_le_mul_left e L.le_succ) h)
      have h2 : Δ + 1 - e * (L + 1) + e * (L + 1) = Δ + 1 := by omega
      rw [sum_range_succ]
      linarith
  have h1 := total (Δ / e) (Nat.mul_div_le Δ e)
  have h2 := Nat.mul_le_mul_left (Δ / e + 1) (Nat.mul_div_le Δ e)
  have h3 : (Δ / e + 1) * (Δ + 1) ≤ 2 * #(monomials e Δ) := by rw [rows]; linarith [Nat.zero_le (Δ / e)]
  calc Δ ^ 2 < e * (Δ / e + 1) * (Δ + 1) := sq Δ ▸ Nat.mul_lt_mul'' (Nat.lt_mul_div_succ Δ he) Δ.lt_succ_self
    _ ≤ _ := by linarith [Nat.mul_le_mul_left e h3]

/-- The interpolation step. -/
theorem exists_interpolant (he : 0 < e) (h : 2 * e * #Z ≤ Δ ^ 2) :
    ∃ Q : F[X][X], Q ≠ 0 ∧ WeightedDegreeLE Q e Δ ∧ ∀ z ∈ Z, (atX z.1 Q).eval z.2 = 0 := by
  obtain ⟨c, h0, hZ⟩ := exists_vanishing (Z := Z) (Nat.lt_of_mul_lt_mul_left (h.trans_lt (sq_lt_card_monomials he Δ)))
  exact ⟨_, h0, fun i j hij => (mem_filter.1 (mem_of_coeff_ofCoeffs_ne_zero hij)).2, hZ⟩

/-- A polynomial of degree at most `e` whose graph has more than `Δ` zeros of `Q` is a root of `Q`. -/
theorem eval_eq_zero (hQ : WeightedDegreeLE Q e Δ) {ψ : F[X]} (hψ : ψ.natDegree ≤ e) {T : Finset F} (hT : Δ < #T)
    (h : ∀ t ∈ T, (atX t Q).eval (ψ.eval t) = 0) : Q.eval ψ = 0 := by
  refine eq_zero_of_natDegree_lt_card_of_eval_eq_zero' _ T (fun t ht => (eval_eval Q ψ t).trans (h t ht)) (lt_of_le_of_lt ?_ hT)
  rw [eval_eq_sum_range]
  refine natDegree_sum_le_of_forall_le _ _ fun j _ => ?_
  by_cases h0 : Q.coeff j = 0
  · simp [h0]
  refine natDegree_mul_le.trans (le_trans (Nat.add_le_add_left ?_ _) (hQ _ j (leadingCoeff_ne_zero.2 h0)))
  exact natDegree_pow_le.trans (mul_comm j e ▸ Nat.mul_le_mul_left j hψ)

/-- **Sudan's bound.** If `Δ ≥ √(2 e |Z|)`, then at most `Δ / e` polynomials of degree at most `e` pass through more than `Δ`
points of `Z`. -/
theorem mul_card_le (he : 0 < e) (h : 2 * e * #Z ≤ Δ ^ 2) {L : Finset F[X]}
    (hL : ∀ ψ ∈ L, ψ.natDegree ≤ e ∧ ∃ T : Finset F, Δ < #T ∧ ∀ t ∈ T, (t, ψ.eval t) ∈ Z) : e * #L ≤ Δ := by
  obtain ⟨Q, h0, hQ, hZ⟩ := exists_interpolant he h
  have roots : #L ≤ Q.natDegree := card_le_natDegree_of_eval_eq_zero h0 fun ψ hψ =>
    let ⟨hdeg, T, hT, hTZ⟩ := hL ψ hψ
    eval_eq_zero hQ hdeg hT fun t ht => hZ _ (hTZ t ht)
  exact (Nat.mul_le_mul_left e roots).trans
    ((Nat.le_add_left _ _).trans (hQ _ Q.natDegree (leadingCoeff_ne_zero.2 (leadingCoeff_ne_zero.2 h0))))

end Sudan
