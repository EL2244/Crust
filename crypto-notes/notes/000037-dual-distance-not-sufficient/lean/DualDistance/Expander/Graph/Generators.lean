import DualDistance.Expander.Graph.Flow
import DualDistance.Expander.Graph.Skew

/-!
# The two generators

The matrices `a(t) = (1 0; t 1)` and `b(t) = (1 τt; 0 1)`, and the result of conjugating each by the other. Conjugation
brings in high powers of the parameter, and how high they are decides how well the graph expands.
-/

noncomputable section
namespace DualDistance.Skew

variable (K : Type) {R : Type} {r : ℕ} [Field K] [Fintype K] [hK : QuarticField K r] [CommRing R] [Algebra K R] (m : ℕ)

/-- The flow `I + τʲ t E`, where `E` has a single 1, off the diagonal. -/
def elementary (j : ℕ) {i i' : Fin 2} (h : i ≠ i') : Flow K (Index m) where
  eval z := 1 + term K m j (Matrix.single i i' z)
  eval_zero := by simp
  eval_add z z' := by
    rw [mul_add, add_mul, add_mul, term_mul_term]
    simp [Matrix.single_add, add_assoc, h.symm]
  map_eval f z := by rw [map_add, map_one, AlgHom.mapMatrix_apply, term_map, Matrix.map_single]

/-- The matrices `a(t)`, which lead from an edge to the other edges at its site. -/
def a : Flow K (Index m) := elementary K m 0 (i := 1) (i' := 0) (by decide)

/-- The matrices `b(t)`, which lead from an edge to the other edges at its hub. -/
def b : Flow K (Index m) := elementary K m 1 (i := 0) (i' := 1) (by decide)

variable (r) in
/-- The matrix `X_θ` of rank one, the product of the column `(1, θʳ)` and the row `(θ, 1)`. -/
def rankOne (θ : R) : Block R := !![θ, 1; θ ^ (r + 1), θ ^ r]

variable {K m}
include hK

theorem a_eval (z : R) : (a K m).eval z = term K m 0 !![1, 0; z, 1] := by
  show 1 + _ = _
  rw [← term_zero_one (K := K), ← map_add]
  congr 1
  ext p p'
  fin_cases p <;> fin_cases p' <;> simp [Matrix.single_apply]

theorem b_eval (z : R) : (b K m).eval z = 1 + term K m 1 (Matrix.single 0 1 z) := rfl

/-- In characteristic two, every matrix of a flow is an involution. -/
theorem eval_mul_self (f : Flow K (Index m)) (z : R) : f.eval z * f.eval z = 1 := by
  rw [← f.eval_add, QuarticField.add_self K, f.eval_zero]

theorem eval_mul_eval_mul (f : Flow K (Index m)) (z : R) (A : Mat m R) : f.eval z * (f.eval z * A) = A := by
  rw [← mul_assoc, eval_mul_self, one_mul]

/-- The shape of the factor `C₁` in Lemma 6.2, and of a move between two sites. -/
theorem a_mul_b_mul_a (z w : R) :
    (a K m).eval z * (b K m).eval w * (a K m).eval z = 1 + term K m 1 (w • rankOne r z) := by
  rw [b_eval, mul_add, mul_one, add_mul, eval_mul_self, a_eval, term_mul_term, term_mul_term]
  congr 2
  ext p p'
  fin_cases p <;> fin_cases p' <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.single_apply, rankOne, twist_apply K _ z, twist_apply K 0] <;> ring

/-- The shape of the factor `C₂` in Lemma 6.2. -/
theorem b_mul_a_mul_b (z w : R) :
    (b K m).eval z * (a K m).eval w * (b K m).eval z =
      1 + term K m 0 (Matrix.single 1 0 w) + term K m 1 (Matrix.single 0 0 (z * w)) +
        term K m 1 (Matrix.single 1 1 (w ^ r * z)) + term K m 2 (Matrix.single 0 1 (z ^ r * w ^ r * z)) := by
  rw [show (a K m).eval w = 1 + term K m 0 (Matrix.single 1 0 w) from rfl, mul_add, mul_one, add_mul, eval_mul_self]
  simp [b_eval, mul_add, add_mul, term_mul_term, twist_apply, add_assoc, mul_pow]

/-- `(τ t X_θ)² = 0`. -/
theorem term_rankOne_mul_self (θ t : R) : term K m 1 (t • rankOne r θ) * term K m 1 (t • rankOne r θ) = 0 := by
  have involution : (1 + term K m 1 (t • rankOne r θ)) * (1 + term K m 1 (t • rankOne r θ)) = 1 := by
    simp only [← a_mul_b_mul_a, mul_assoc, eval_mul_eval_mul, eval_mul_self]
  rwa [mul_add, mul_one, add_mul, one_mul, ← add_assoc, add_assoc 1, QuarticField.add_self K, add_zero,
    add_eq_left] at involution

variable {𝓕 : Filtration K R} {z w : R} {e : ℕ}

/-- In `a(z) b(w) a(z)`, each power of `w` comes with at most `r + 1` powers of `z`. -/
theorem a_mul_b_mul_a_mem (hz : z ∈ 𝓕 e) (hw : w ∈ 𝓕 (-((r + 1) * e))) :
    (a K m).eval z * (b K m).eval w * (a K m).eval z ∈ 𝓕.matrix (Index m) 0 := by
  have entry {i : ℕ} (hi : i ≤ r + 1) : w * z ^ i ∈ 𝓕 0 :=
    𝓕.mul_mem_of_le hw (𝓕.pow_mem hz i) (neg_add_nonpos_iff.2 (by exact_mod_cast Nat.mul_le_mul_right e hi))
  rw [a_mul_b_mul_a]
  refine Submodule.add_mem _ (Filtration.one_mem _ le_rfl) (term_mem 1 fun p p' => ?_)
  fin_cases p <;> fin_cases p'
  · simpa [rankOne] using entry (i := 1) (by omega)
  · simpa [rankOne] using entry (i := 0) (by omega)
  · exact entry le_rfl
  · exact entry r.le_succ

/-- In `b(z) a(w) b(z)`, each power of `w` comes with at most `(r + 1) / r` powers of `z`. -/
theorem b_mul_a_mul_b_mem (hz : z ∈ 𝓕 (r * e)) (hw : w ∈ 𝓕 (-((r + 1) * e))) :
    (b K m).eval z * (a K m).eval w * (b K m).eval z ∈ 𝓕.matrix (Index m) 0 := by
  have add_term {A : Mat m R} {j : ℕ} {i i' : Fin 2} {c : R} (hA : A ∈ 𝓕.matrix (Index m) 0) (hc : c ∈ 𝓕 0) :
      A + term K m j (Matrix.single i i' c) ∈ 𝓕.matrix (Index m) 0 := by
    refine Submodule.add_mem _ hA (term_mem j fun p p' => ?_)
    rw [Matrix.single_apply]
    split_ifs
    exacts [hc, Submodule.zero_mem _]
  have : (0 : ℤ) ≤ r * r * e := by positivity
  rw [b_mul_a_mul_b]
  refine add_term (add_term (add_term (add_term (Filtration.one_mem _ le_rfl) ?_) ?_) ?_) ?_
  · exact 𝓕.mono hw (neg_nonpos.2 (by positivity))
  · exact 𝓕.mul_mem_of_le hz hw (by linarith [Int.natCast_nonneg e])
  · exact 𝓕.mul_mem_of_le (𝓕.pow_mem hw r) hz (by linarith)
  · exact 𝓕.mul_mem_of_le (𝓕.mul_mem (𝓕.pow_mem hz r) (𝓕.pow_mem hw r)) hz (by linarith)

end DualDistance.Skew
