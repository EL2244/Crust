import ShiftConjugacy.PolynomialGraphs.PositiveCone
/-!
# Non-negative vectors from an order isomorphism

A row vector u stands for an element of the dimension module D(N), and u N⁻¹ counts the paths that start from it. The
element lies in the positive cone exactly when these counts are non-negative in all large degrees. We need both
directions: an order isomorphism gives such counts (`eventually_nonneg`), and the edges that cross a late time then form
a non-negative vector for the same element (`late_front`).
-/
namespace ShiftConjugacy
open PowerSeries Matrix Finset Filter
noncomputable section
variable {τ ι κ ν : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype ν] [DecidableEq ν]
  {N : SeriesMatrix ι} {M : SeriesMatrix κ}

theorem Grows.not_mem_polys {x : Series} (h : Grows x) : x ∉ polys := fun hx => by
  obtain ⟨k, positive, zero⟩ := ((h.eventually_ge_atTop 1).and (mem_polys.1 hx)).exists
  omega

/-- If M = P N Q induces an order isomorphism, the rows of Q⁻¹ lie in the positive cone of D(N). So Q⁻¹ N⁻¹ is
non-negative up to a polynomial. -/
theorem eventually_nonneg [Fintype τ] {m : Matrix τ ι Series} {m' : Matrix τ κ Series} {e : ι ↪ ν} {e' : κ ↪ ν}
    {P Q : SeriesMatrix ν} (hN : Plain N) (coneN : GeneratesCone N m) (coneM : GeneratesCone M m') (hP : Word polys P)
    (hQ : Word polys Q) (eq : pad e' M = P * pad e N * Q) (marks : padCols e m * Q ≡ padCols e' m' [ROWS pad e' M])
    (i : κ) (j : ν) : ∀ᶠ k in atTop, 0 ≤ coeff k ((Q⁻¹ * (pad e N)⁻¹) (e' i) j) := by
  -- The vertices of M are combinations w ≥ 0 of the marked elements, and these are combinations n ≥ 0 of those of N.
  obtain ⟨w, polys_w, nonneg_w, spans⟩ := coneM.spans
  obtain ⟨n, nonneg_n, positive⟩ := coneN.positive
  have overM := marks.mul_left polys_w
  rw [← Matrix.mul_assoc, mul_padCols, mul_padCols] at overM
  have overN := (overM.trans (spans.pad e')).map (R := Q⁻¹) (M := pad e N) hP.matrixIn
    (by rw [eq, hQ.mul_inv_cancel_right])
  rw [hQ.mul_inv_cancel_right] at overN
  -- So the rows of Q⁻¹ are those of w n + Y N, for a polynomial matrix Y.
  obtain ⟨Y, polys_Y, rows⟩ := ((positive.symm.mul_left polys_w).pad e).trans overN
  have entry (Φ : SeriesMatrix ν) : Φ (e' i) j = (padCols e' (1 : SeriesMatrix κ) * Φ) i j := by
    rw [padCols, Matrix.one_mul]
    simp [Matrix.mul_apply, inclusion]
  rw [entry (Q⁻¹ * _), ← Matrix.mul_assoc, rows, Matrix.add_mul, Matrix.mul_assoc Y, (hN.pad e).acyclic.mul_inv,
    Matrix.mul_one]
  filter_upwards [mem_polys.1 (polys_Y i j)] with k vanishes
  rw [Matrix.add_apply, map_add, vanishes, add_zero]
  exact coeff_nonneg ((((nonneg_w.mul nonneg_n).mul (inclusion_nonneg e).transpose).mul (hN.pad e).inv_nonneg) i j) k

/-- A non-zero vector of non-negative polynomials. -/
structure PosVec (u : ι → Series) : Prop where
  mem : VectorIn polys u
  nonneg : 0 ≤ u
  ne : u ≠ 0

/-- Let ξ count the paths from a polynomial vector ξN, and be non-negative in large degrees without dying out. Then the
edges that cross a late time form a positive vector. -/
theorem posVec_front (hN : Plain N) {ξ : ι → Series} (start : VectorIn polys (ξ ᵥ* N))
    (late : ∀ j, ∀ᶠ k in atTop, 0 ≤ coeff k (ξ j)) (infinite : ¬ VectorIn polys ξ) :
    ∀ᶠ K in atTop, PosVec (front N K ξ) := by
  have coeff_tail (η : ι → Series) (K j n) : coeff n ((η - truncateVec K η) j) = if n < K then 0 else coeff n (η j) :=
    coeff_sub_truncate ..
  have finite (K) : VectorIn polys (front N K ξ) := by
    rw [front, sub_vecMul]; exact start.sub ((truncateVec_polys _ _).vecMul hN.polys)
  -- From time K₀ on, ξ is non-negative. Wait until all the edges that cross that time have ended.
  obtain ⟨K₀, nonneg⟩ := eventually_atTop.1 (eventually_all.2 late)
  obtain ⟨K₁, ended⟩ := eventually_atTop.1 (eventually_all.2 fun j => mem_polys.1 (finite K₀ j))
  filter_upwards [eventually_ge_atTop K₀, eventually_ge_atTop K₁] with K le₀ le₁
  refine ⟨finite K, ?_, fun zero => infinite ?_⟩
  · have tail (j) : 0 ≤ (ξ - truncateVec K₀ ξ) j :=
      nonneg_iff_coeff.2 fun n => by rw [coeff_tail]; split_ifs; exacts [le_rfl, nonneg n (by omega) j]
    have same : front N K (ξ - truncateVec K₀ ξ) = front N K ξ :=
      congrArg (· ᵥ* N) (funext fun j => PowerSeries.ext fun n => by simp only [coeff_tail]; split_ifs <;> omega)
    exact same ▸ front_nonneg hN.nonneg (fun j => truncate_nonneg (tail j) K) fun j k hk => (ended k (by omega) j).ge
  · have paths := congrArg (· ᵥ* N⁻¹) zero
    simp only [front, vecMul_vecMul, hN.acyclic.mul_inv, vecMul_one, zero_vecMul, sub_eq_zero] at paths
    exact paths ▸ truncateVec_polys K ξ

/-- The same when isolated vertices have been added. No path stays at them, so a late front does not involve them. -/
theorem late_front (hN : Plain N) (e : ι ↪ κ) {ξ u₀ : κ → Series} (counts : ξ ᵥ* pad e N = u₀)
    (start : VectorIn polys u₀) (late : ∀ j, ∀ᶠ k in atTop, 0 ≤ coeff k (ξ (e j))) (infinite : ¬ VectorIn polys ξ) :
    ∀ᶠ K in atTop, ∃ u, PosVec u ∧ padVec e u = u₀ - truncateVec K ξ ᵥ* pad e N := by
  subst counts
  have isolated (η : κ → Series) {k} (hk : ∀ i, e i ≠ k) : (η ᵥ* pad e N) k = η k := by
    simp [vecMul, dotProduct, pad_out_right e N hk, Matrix.one_apply]
  obtain ⟨K₀, degree⟩ := eventually_atTop.1 (eventually_all.2 fun k => mem_polys.1 (start k))
  have everywhere (k) : ∀ᶠ n in atTop, 0 ≤ coeff n (ξ k) := by
    obtain ⟨i, rfl⟩ | hk := in_or_out e k
    exacts [late i, eventually_atTop.2 ⟨K₀, fun n hn => isolated ξ hk ▸ (degree n hn k).ge⟩]
  filter_upwards [posVec_front (hN.pad e) start everywhere infinite, eventually_ge_atTop K₀] with K positive le
  have padded : padVec e (fun i => front (pad e N) K ξ (e i)) = front (pad e N) K ξ := funext fun k => by
    obtain ⟨i, rfl⟩ | hk := in_or_out e k
    · exact padVec_apply ..
    rw [padVec_out e _ hk, front, isolated _ hk]
    refine PowerSeries.ext fun n => .symm ((coeff_sub_truncate ..).trans ?_)
    rw [map_zero, ← isolated ξ hk]; split_ifs; exacts [rfl, degree n (by omega) k]
  refine ⟨_, ⟨fun i => positive.mem _, fun i => positive.nonneg _, fun zero => ?_⟩, padded.trans (sub_vecMul ..)⟩
  exact positive.ne (by rw [← padded, zero, padVec, mulVec_zero])

end
end ShiftConjugacy
