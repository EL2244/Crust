import Shared.Algebra.Polynomial.Lagrange
import Shared.Algebra.Fields.Cyclotomic
import Shared.Algebra.Polynomial.Factorization
import Shared.LinearAlgebra.Vandermonde
import Shared.LinearAlgebra.Subspaces

/-!
# The expander of Guruswami, Umans and Vadhan

Each input has several polynomials, which at one point `ϑ` of a larger field are the powers `y, y ^ J, y ^ J², …` of an
element `y` that identifies the input. If the graphs of these polynomials for `n` inputs covered few points, some
polynomial of low degree would vanish on all of them. At `ϑ` it would give a polynomial in `y` of degree below `n` with `n` roots.
-/

noncomputable section
namespace ConcreteGap
open Finset Polynomial Matrix

/-- A number in base `J`, with `f` ordinary digits and a last one that may be large. -/
theorem exists_digits {J : ℕ} (pos : 0 < J) (f i : ℕ) :
    ∃ digit : Fin (f + 1) → ℕ, ∑ k : Fin (f + 1), J ^ (k : ℕ) * digit k = i ∧ ∑ k, digit k ≤ f * J + i / J ^ f := by
  induction f generalizing i with
  | zero => exact ⟨fun _ => i, by simp, by simp⟩
  | succ f ih =>
    obtain ⟨digit, value, small⟩ := ih (i / J)
    refine ⟨Fin.cons (i % J) digit, ?_, ?_⟩ <;> rw [Fin.sum_univ_succ]
    · simp only [Fin.cons_zero, Fin.cons_succ, Fin.val_succ, pow_succ', mul_assoc, ← Finset.mul_sum, value]
      simpa using Nat.mod_add_div i J
    · rw [Nat.div_div_eq_div_mul, ← pow_succ'] at small
      simp only [Fin.cons_zero, Fin.cons_succ]
      linarith [Nat.mod_lt i pos]

variable {F L : Type} [Field F] [Fintype F] [DecidableEq F] [Field L] [Algebra F L]

omit [Fintype F] [DecidableEq F] in
/-- With more coefficients than points, some combination vanishes on all the points. -/
theorem exists_vanishing {κ : Type} {n D : ℕ} (points : Finset κ) (ξ : κ → F) (a : κ → Fin n → F) (few : #points < n * D) :
    ∃ ψ : Fin n → F[X], ψ ≠ 0 ∧ (∀ i, (ψ i).natDegree ≤ D - 1) ∧ ∀ p ∈ points, ∑ i, a p i * (ψ i).eval (ξ p) = 0 := by
  obtain ⟨c, nonzero, vanishes⟩ := exists_ne_zero_mulVec_eq_zero_of_card_lt
    (.of fun (p : points) (c : Fin n × Fin D) => a p c.1 * ξ p ^ (c.2 : ℕ)) (by simpa using few)
  refine ⟨fun i => ∑ j : Fin D, monomial j (c (i, j)), fun zero => nonzero (funext fun ⟨i, j⟩ => ?_),
    fun i => natDegree_sum_le_of_forall_le _ _ fun j _ => (natDegree_monomial_le _).trans (by omega), fun p mem => ?_⟩
  · have : (∑ j : Fin D, monomial j (c (i, j))).coeff j = 0 := congrArg (coeff · j) (congrFun zero i)
    rwa [coeff_sum_fin_monomial, dite_eq_left j.2] at this
  · have : ∑ k : Fin n × Fin D, a p k.1 * ξ p ^ (k.2 : ℕ) * c k = 0 := congrFun vanishes ⟨p, mem⟩
    rw [← this, Fintype.sum_prod_type]
    simp only [eval_finsetSum, eval_monomial, Finset.mul_sum]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

/-- **The graphs of `n` inputs cover at least `D n` points.** -/
theorem le_card_graphs {n f J C D : ℕ} (pos : 0 < J) (R : Fin n → Fin (f + 1) → F[X]) (degree : ∀ y k, (R y k).natDegree ≤ C)
    (ϑ : L) (powers : ∀ y k, aeval ϑ (R y k) = aeval ϑ (R y 0) ^ J ^ (k : ℕ))
    (distinct : Function.Injective fun y => aeval ϑ (R y 0)) (small : D + C * (f * J + (n - 1) / J ^ f) ≤ Fintype.card F) :
    n * D ≤ ∑ ξ : F, #(univ.image fun y k => (R y k).eval ξ) := by
  choose digit value digitSum using exists_digits pos f
  obtain ⟨Q, hQ⟩ : ∃ Q : Matrix (Fin n) (Fin n) F[X], ∀ y i, Q y i = ∏ k, R y k ^ digit i k := ⟨_, fun _ _ => rfl⟩
  -- At `ϑ`, the matrix `Q` is a Vandermonde matrix.
  have atϑ : (aeval ϑ : F[X] →ₐ[F] L).toRingHom.mapMatrix Q = vandermonde fun y => aeval ϑ (R y 0) := Matrix.ext fun y i =>
    calc aeval ϑ (Q y i) = ∏ k : Fin (f + 1), aeval ϑ (R y 0) ^ (J ^ (k : ℕ) * digit i k) := by
          rw [hQ, map_prod]
          exact prod_congr rfl fun k _ => by rw [map_pow, powers y k, pow_mul]
      _ = aeval ϑ (R y 0) ^ (i : ℕ) := by rw [prod_pow_eq_pow_sum, value]
  have regular : Q.det ≠ 0 := fun zero =>
    det_vandermonde_ne_zero_iff.2 distinct (by rw [← atϑ, ← RingHom.map_det, zero, map_zero])
  have degreeQ (y i : Fin n) : (Q y i).natDegree ≤ C * (f * J + (n - 1) / J ^ f) := by
    have digits := (digitSum i).trans (Nat.add_le_add_left (Nat.div_le_div_right (show (i : ℕ) ≤ n - 1 by omega)) _)
    refine le_trans ?_ (Nat.mul_le_mul_left C digits)
    rw [hQ, mul_comm, Finset.sum_mul]
    exact (natDegree_prod_le _ _).trans (sum_le_sum fun k _ => natDegree_pow_le.trans (Nat.mul_le_mul_left _ (degree y k)))
  by_contra! few
  have D0 : 0 < D := Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt few)
  obtain ⟨ψ, nonzero, low, vanishes⟩ := exists_vanishing (n := n) (D := D)
    (univ.sigma fun ξ : F => univ.image fun y k => (R y k).eval ξ) (·.1) (fun p i => ∏ k, p.2 k ^ digit i k) (by rwa [card_sigma])
  refine nonzero (eq_zero_of_mulVec_eq_zero regular (funext fun y => ?_))
  change ∑ i, Q y i * ψ i = 0
  by_contra ne
  have short : (∑ i, Q y i * ψ i).natDegree ≤ Fintype.card F - 1 := natDegree_sum_le_of_forall_le _ _ fun i _ =>
    (natDegree_mul_le.trans (Nat.add_le_add (degreeQ y i) (low i))).trans (by omega)
  have roots := card_le_natDegree_of_eval_eq_zero (Z := univ) ne fun ξ _ => by
    simpa only [eval_finsetSum, eval_mul, hQ, eval_prod, eval_pow] using
      vanishes ⟨ξ, fun k => (R y k).eval ξ⟩ (mem_sigma.2 ⟨mem_univ _, mem_image.2 ⟨y, mem_univ _, rfl⟩⟩)
  rw [card_univ] at roots
  omega

omit [DecidableEq F] in
/-- Since 2 is a primitive root modulo every power of 3, a root of unity of such an order has a large degree over a binary
field. -/
theorem exists_large_factor {m : ℕ} (card : Fintype.card F = 2 ^ m) (three : (3 : F) ≠ 0) (k : ℕ) :
    ∃ g : F[X], Irreducible g ∧ g ∣ X ^ 3 ^ (k + 1) - 1 ∧ 2 * 3 ^ k ≤ g.natDegree * Nat.gcd (2 * 3 ^ k) m := by
  obtain ⟨g, -, irreducible, divides⟩ := exists_monic_irreducible_factor (∑ j ∈ range 3, (X ^ 3 ^ k : F[X]) ^ j) <|
    not_isUnit_of_natDegree_pos _ <| by
      rw [FiniteField.natDegree_sum_X_pow_pow (by norm_num)]
      exact Nat.mul_pos (by norm_num) (by positivity)
  refine ⟨g, irreducible, divides.trans ⟨X ^ 3 ^ k - 1, by simp only [sum_range_succ, sum_range_zero]; ring⟩, ?_⟩
  have order := FiniteField.natDegree_eq_orderOf_of_dvd Nat.prime_three (by exact_mod_cast three) irreducible divides
  have one : 2 ^ (m * g.natDegree) ≡ 1 [MOD 3 ^ (k + 1)] := by
    rw [← ZMod.natCast_eq_natCast_iff, pow_mul, ← card, order, Nat.cast_pow, pow_orderOf_eq_one, Nat.cast_one]
  have totient : 2 * 3 ^ k ∣ m * g.natDegree :=
    Nat.totient_dvd_of_pow_modEq_one (a := 1) Nat.prime_three (by decide) (by decide) (by decide) (by decide) k one
  rw [mul_comm g.natDegree]
  exact Nat.le_of_dvd (Nat.mul_pos (Nat.gcd_pos_of_pos_left _ (by positivity)) irreducible.natDegree_pos)
    (Nat.dvd_gcd_mul_iff_dvd_mul.2 totient)

end ConcreteGap
