import DualDistance.Expander.Graph.Generators

/-!
# A matrix of series that follows both generators

Lemma 6.2. The matrix `W` is the infinite product `⋯ B(x^Q, y^Q) B(x, y)`, where `B(x, y) = a(x + x^Q) b(y + y^Q)`. It
telescopes in two ways, so that translating `x` multiplies it by `a(t)`, and translating `y` multiplies it by `b(t)`.

The paper finds that the coefficients of `W` have type `(1, 1)`. The entries of our larger matrices are powers of those
coefficients, so we say only that they have some type, which is all that is used.
-/

noncomputable section
namespace DualDistance.Skew
open Rows

variable (K : Type) {R R' : Type} {r : ℕ} [Field K] [Fintype K] [hK : QuarticField K r]
  [CommRing R] [Algebra K R] [CommRing R'] [Algebra K R'] (m : ℕ)

/-- The slope `ν₁`, which belongs to the sites. -/
def siteSlope (r : ℕ) : ℕ := r + 1

/-- The slope `ν₂ = Q (r + 1) / r`, which belongs to the hubs. -/
def hubSlope (r : ℕ) : ℕ := r ^ 3 * (r + 1)

variable (r) in
/-- The polynomial `z + z ^ Q`, which is invariant under translation by the elements of `K`. -/
def hat (z : R) : R := z ^ r ^ 4 + z

/-- The last `k` factors of the product. -/
def partialProduct (u v : R) : ℕ → Mat m R
  | 0 => 1
  | k + 1 => (a K m).eval (u ^ (r ^ 4) ^ k) * (b K m).eval (v ^ (r ^ 4) ^ k) * partialProduct u v k

include hK in
theorem hat_pow (z : R) (k : ℕ) : hat r z ^ (r ^ 4) ^ k = z ^ (r ^ 4) ^ (k + 1) + z ^ (r ^ 4) ^ k := by
  rw [hat, ← hK.card_eq, FiniteField.add_pow_card_pow K, ← pow_mul, ← pow_succ']

omit [Algebra K R] in
include hK in
theorem hat_eq_mul (z : R) : hat r z = z * (z * z ^ (r ^ 4 - 2) + 1) := by
  obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le' (hK.card_eq ▸ Fintype.one_lt_card : 2 ≤ r ^ 4)
  rw [hat, hn, Nat.add_sub_cancel]
  ring

variable {K m}

omit [Fintype K] hK in
@[simp] theorem map_hat (f : R →ₐ[K] R') (z : R) : f (hat r z) = hat r (f z) := by simp [hat]

theorem map_partialProduct (f : R →ₐ[K] R') (u v : R) (k : ℕ) :
    f.mapMatrix (partialProduct K m u v k) = partialProduct K m (f u) (f v) k := by
  induction k with
  | zero => exact map_one _
  | succ k ih => simp only [partialProduct, map_mul, Flow.map_eval, map_pow, ih]

theorem translate_hat_x (t : K) : translate t (hat r x) = hat r x := by
  rw [map_hat, translate_x, hat, QuarticField.add_pow K, ← map_pow, hat, ← hK.card_eq, FiniteField.pow_card]
  linear_combination QuarticField.add_self K (algebraMap K (Rows K) t)

omit [Fintype K] hK in
theorem translate_hat_y (t : K) : translate t (hat r y) = hat r y := by simp

theorem hat_y_mem_slope (ν : ℕ) : hat r y ∈ slope K ν (-ν) := by
  have small : y ∈ slope K ν 0 := Filtration.mono _ (y_mem_slope ν) (by omega)
  rw [hat_eq_mul K]
  refine Filtration.mul_mem_of_le _ (y_mem_slope ν) (Submodule.add_mem _ ?_ (Filtration.one_mem _ le_rfl))
    (add_zero _).le
  exact Filtration.mul_mem_of_le _ small (Filtration.pow_mem _ small _) (by simp)

theorem hat_x_mem_slope (ν : ℕ) : hat r x ∈ slope K ν (r ^ 4 : ℕ) :=
  Submodule.add_mem _ (Filtration.mono _ (Filtration.pow_mem _ (x_mem_slope ν) _) (mul_one _).le)
    (Filtration.mono _ (x_mem_slope ν) (by exact_mod_cast hK.card_eq ▸ Fintype.card_pos))

include hK in
private theorem neg_eq (z : Rows K) : -z = z := neg_eq_of_add_eq_zero_left (QuarticField.add_self K z)

/-- The first way to telescope, with the factors `C₁ = a(x) b(ŷ) a(x)`. -/
theorem telescope_a : ∃ L, (a K m).Moves (siteSlope r) L ∧
    ∀ i j p p', Rows.coeff i j (L p p') = Rows.coeff i j (partialProduct K m (hat r x) (hat r y) (i + j) p p') := by
  refine (a K m).exists_moves (b K m) hK.card_eq _ rfl
    (fun k t => by rw [map_partialProduct, translate_hat_x, translate_hat_y]) fun k => ?_
  refine ⟨x ^ (r ^ 4) ^ k, hat r y ^ (r ^ 4) ^ k, pow_dvd_pow_of_dvd ⟨_, hat_eq_mul K y⟩ _, ?_, ?_⟩ <;> rw [neg_eq]
  · exact a_mul_b_mul_a_mem (e := (r ^ 4) ^ k)
      (Filtration.mono _ (Filtration.pow_mem _ (x_mem_slope _) _) (mul_one _).le)
      (Filtration.mono _ (Filtration.pow_mem _ (hat_y_mem_slope _) _) (by push_cast [siteSlope]; linarith))
  · simp only [partialProduct, hat_pow K x, Flow.eval_add, mul_assoc, eval_mul_eval_mul]

/-- The second way to telescope, with the factors `C₂ = b(y^Q) a(x̂) b(y^Q)`. The names of the variables are
exchanged. -/
theorem telescope_b : ∃ L, (b K m).Moves (hubSlope r) L ∧
    ∀ i j p p', Rows.coeff i j (L p p') = Rows.coeff i j (partialProduct K m (hat r y) (hat r x) (i + j) p p') := by
  refine (b K m).exists_moves (a K m) hK.card_eq _ rfl
    (fun k t => by rw [map_partialProduct, translate_hat_x, translate_hat_y]) fun k => ?_
  refine ⟨x ^ (r ^ 4) ^ (k + 1), hat r y ^ (r ^ 4) ^ k, pow_dvd_pow_of_dvd ⟨_, hat_eq_mul K y⟩ _, ?_, ?_⟩ <;>
    rw [neg_eq]
  · exact b_mul_a_mul_b_mem (e := r ^ 3 * (r ^ 4) ^ k)
      (Filtration.mono _ (Filtration.pow_mem _ (x_mem_slope _) _) (by push_cast [pow_succ (r ^ 4)]; linarith))
      (Filtration.mono _ (Filtration.pow_mem _ (hat_y_mem_slope _) _) (by push_cast [hubSlope]; linarith))
  · simp only [partialProduct, hat_pow K x, Flow.eval_add, mul_assoc]

variable (K m) in
/-- **Lemma 6.2.** There is a matrix `W(x, y)` of series of bounded type with `W(0, 0) = I`,
`W(x + t, y) = a(t) W(x, y)` and `W(x, y + t) = b(t) W(x, y)`. -/
theorem exists_series : ∃ W : Mat m (Series K), constant.mapMatrix (Series.inX.mapMatrix W) = 1 ∧
    (a K m).Moves (siteSlope r) (Series.inX.mapMatrix W) ∧ (b K m).Moves (hubSlope r) (Series.inY.mapMatrix W) := by
  obtain ⟨L, moves, limit⟩ := telescope_a (K := K) (m := m)
  obtain ⟨L', moves', limit'⟩ := telescope_b (K := K) (m := m)
  -- The two limits are the two readings of one matrix, because this is true of the partial products.
  have same (p p' : Index m) : (L p p').Transposes (L' p p') := fun i j => by
    have inX := congrFun₂ (map_partialProduct (m := m) Series.inX (hat r (.x : Series K)) (hat r .y) (i + j)) p p'
    have inY := congrFun₂ (map_partialProduct (m := m) Series.inY (hat r (.x : Series K)) (hat r .y) (i + j)) p p'
    simp only [map_hat, Series.inX_x, Series.inX_y, Series.inY_x, Series.inY_y] at inX inY
    rw [limit, limit', add_comm j, ← inX, ← inY]
    exact Series.transposes _ i j
  refine ⟨.of fun p p' => .mk _ _ (same p p'), ?_, moves, moves'⟩
  refine .trans (Matrix.ext fun p p' => ?_) (map_one (constant (K := K)).mapMatrix)
  exact constant_apply.trans ((limit 0 0 p p').trans constant_apply.symm)

end DualDistance.Skew
