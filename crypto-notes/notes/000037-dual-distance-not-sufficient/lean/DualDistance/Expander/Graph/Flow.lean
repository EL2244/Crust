import DualDistance.Expander.Graph.Series
import Shared.Algebra.Fields.Basic

/-!
# One-parameter groups of matrices, and telescoping products

The matrices `a(t)` and `b(t)` of Section 6 make sense for `t` in any commutative ring that contains `K`. We call such a
family a *flow*. The infinite product of Lemma 6.2 telescopes in two ways, one for each flow. This file has the argument
that the two ways have in common.
-/

noncomputable section
namespace DualDistance
open Polynomial Rows

variable (K n : Type) [Field K] [Fintype n] [DecidableEq n]

/-- A group of matrices whose entries are polynomials over `K` in one parameter. -/
structure Flow where
  eval {R : Type} [CommRing R] [Algebra K R] : R → Matrix n n R
  eval_zero {R : Type} [CommRing R] [Algebra K R] : eval (0 : R) = 1
  eval_add {R : Type} [CommRing R] [Algebra K R] (z z' : R) : eval (z + z') = eval z * eval z'
  map_eval {R R' : Type} [CommRing R] [Algebra K R] [CommRing R'] [Algebra K R'] (h : R →ₐ[K] R') (z : R) :
    h.mapMatrix (eval z) = eval (h z)

variable {K n}

/-- A sequence of matrices that changes only by ever higher powers of `y` converges row by row. -/
theorem Rows.exists_limit (V : ℕ → Matrix n n (Rows K))
    (cauchy : ∀ k, ∃ A : Matrix n n (Rows K), V (k + 1) = V k + (y ^ (k + 1) : Rows K) • A) :
    ∃ L : Matrix n n (Rows K),
      ∀ j k, j ≤ k → ∀ p p', PowerSeries.coeff j (L p p') = PowerSeries.coeff j (V k p p') := by
  refine ⟨.of fun p p' => PowerSeries.mk fun j => PowerSeries.coeff j (V j p p'), fun j k hk p p' => ?_⟩
  induction k, hk using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    obtain ⟨A, hA⟩ := cauchy k
    rw [ih, hA, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, map_add, y, PowerSeries.coeff_X_pow_mul',
      ite_eq_right (by omega), add_zero]

namespace Flow
variable {R : Type} [CommRing R] [Algebra K R] (f g : Flow K n)

theorem eval_apply (z : R) (p p' : n) : f.eval z p p' = aeval z (f.eval (X : K[X]) p p') := by
  conv_lhs => rw [← aeval_X (R := K) z, ← f.map_eval]
  rfl

/-- The matrix at `z` is the identity modulo `z`. -/
theorem exists_eq_one_add_smul (z : R) : ∃ A, f.eval z = 1 + z • A := by
  have divides (p p' : n) : z ∣ f.eval z p p' - f.eval 0 p p' := by
    simpa only [sub_zero, eval_map, ← aeval_def, ← f.eval_apply] using
      sub_dvd_eval_sub z 0 ((f.eval (X : K[X]) p p').map (algebraMap K R))
  choose A hA using divides
  refine ⟨.of A, Matrix.ext fun p p' => ?_⟩
  rw [← f.eval_zero]
  exact eq_add_of_sub_eq' (hA p p')

/-- The entries have bounded degree in the parameter. -/
theorem exists_mem_matrix {𝓕 : Filtration K R} {z : R} (hz : z ∈ 𝓕 1) : ∃ c : ℕ, f.eval z ∈ 𝓕.matrix n c := by
  obtain ⟨c, hc⟩ := Finite.exists_le fun p : n × n => (f.eval (X : K[X]) p.1 p.2).natDegree
  refine ⟨c, fun p p' => ?_⟩
  rw [eval_apply, aeval_eq_sum_range' (Nat.lt_succ_of_le (hc (p, p')))]
  exact Submodule.sum_mem _ fun i hi => Submodule.smul_mem _ _ <|
    𝓕.mono (𝓕.pow_mem hz i) (by have := Finset.mem_range.1 hi; omega)

/-- Translating `x` multiplies the matrix `V` by the flow, and the monomials `xⁱ yʲ` of `V` satisfy `i ≤ O(1) + ν j`. -/
structure Moves (ν : ℕ) (V : Matrix n n (Rows K)) : Prop where
  translate_eq : ∀ t, (Rows.translate t).mapMatrix V = f.eval (algebraMap K (Rows K) t) * V
  mem_slope : ∃ c : ℕ, V ∈ (slope K ν).matrix n c

/-- **Telescoping.** Let the matrices `W k` be invariant under translation. Suppose that `f(x ^ Q ^ k) W k` is
multiplied, from each `k` to the next, by a matrix `f(z) g(w) f(-z)` of slope `ν`, where `w` is divisible by
`y ^ Q ^ k`. Then the `W k` converge coefficient by coefficient, and the limit is no longer invariant: translation
multiplies it by the flow `f`. -/
theorem exists_moves [Fintype K] {Q ν : ℕ} (hQ : Fintype.card K = Q) (W : ℕ → Matrix n n (Rows K)) (start : W 0 = 1)
    (invariant : ∀ k t, (Rows.translate t).mapMatrix (W k) = W k)
    (step : ∀ k, ∃ z w : Rows K, y ^ Q ^ k ∣ w ∧ f.eval z * g.eval w * f.eval (-z) ∈ (slope K ν).matrix n 0 ∧
      f.eval (x ^ Q ^ (k + 1)) * W (k + 1) = f.eval z * g.eval w * f.eval (-z) * (f.eval (x ^ Q ^ k) * W k)) :
    ∃ L, f.Moves ν L ∧ ∀ i j p p', Rows.coeff i j (L p p') = Rows.coeff i j (W (i + j) p p') := by
  subst hQ
  have large (k : ℕ) : k < Fintype.card K ^ k := Nat.lt_pow_self Fintype.one_lt_card
  let V (k : ℕ) : Matrix n n (Rows K) := f.eval (x ^ Fintype.card K ^ k) * W k
  obtain ⟨L, hL⟩ := Rows.exists_limit V fun k => by
    obtain ⟨z, w, divides, -, next⟩ := step k
    obtain ⟨A, hA⟩ := g.exists_eq_one_add_smul w
    obtain ⟨w, rfl⟩ := (pow_dvd_pow y (large k)).trans divides
    refine ⟨w • (f.eval z * A * f.eval (-z) * V k), next.trans ?_⟩
    rw [hA, mul_add, mul_one, add_mul, ← f.eval_add, add_neg_cancel, f.eval_zero]
    simp only [add_mul, one_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul, V]
  refine ⟨L, ⟨fun t => ?_, ?_⟩, fun i j p p' => ?_⟩
  · -- Each `V k` is multiplied by the flow, because `(x + t) ^ Q ^ k = t + x ^ Q ^ k`.
    have moves (k : ℕ) : (Rows.translate t).mapMatrix (V k) = f.eval (algebraMap K (Rows K) t) * V k := by
      rw [map_mul, invariant, f.map_eval, map_pow, translate_x, FiniteField.add_pow_card_pow K, ← map_pow,
        FiniteField.pow_card_pow, add_comm, f.eval_add, mul_assoc]
    refine Matrix.ext fun p p' => PowerSeries.ext fun j => ?_
    have row := congrArg (fun A => PowerSeries.coeff j (A p p')) (moves j)
    have scalar (p'' : n) : f.eval (algebraMap K (Rows K) t) p p'' = PowerSeries.C (C (f.eval t p p'')) :=
      (congrFun₂ (f.map_eval (Algebra.ofId K (Rows K)) t) p p'').symm.trans
        (PowerSeries.algebraMap_apply (r := f.eval t p p''))
    simpa only [AlgHom.mapMatrix_apply, Matrix.map_apply, row_translate, Matrix.mul_apply, map_sum, scalar,
      PowerSeries.coeff_C_mul, hL j j le_rfl] using row
  · obtain ⟨c, hc⟩ := f.exists_mem_matrix (x_mem_slope ν)
    have bounded (k : ℕ) : V k ∈ (slope K ν).matrix n c := by
      induction k with
      | zero => simpa [V, start] using hc
      | succ k ih =>
        obtain ⟨z, w, -, factor, next⟩ := step k
        simpa only [V, next] using Filtration.mul_mem_of_le _ factor ih (zero_add _).le
    exact ⟨c, fun p p' i j h => by rw [coeff_apply, hL j j le_rfl]; exact bounded j p p' i j h⟩
  · -- The first factor of `V k` is the identity modulo a high power of `x`.
    obtain ⟨A, hA⟩ := f.exists_eq_one_add_smul (x ^ Fintype.card K ^ (i + j) : Rows K)
    rw [coeff_apply, hL j (i + j) (by omega), ← coeff_apply]
    simp only [V, hA, add_mul, one_mul, Matrix.smul_mul, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, map_add]
    rw [coeff_x_pow_mul, ite_eq_right (by have := large (i + j); omega), add_zero]

end Flow
end DualDistance
