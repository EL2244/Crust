import DualDistance.Expander.Graph.Product

/-!
# The series of an edge

We attach to each matrix `ω` the series `Φ_ω = ∑ p_ω'(x + x^Q, y + y^Q) δ_ω'(ω W)`, where `ω'` runs over the edges, the
polynomial `δ_ω'` picks out the matrix `ω'`, and the polynomials `p_ω'` are unknown. By Lemma 6.2, `x` is translated as
`ω` moves around a site, and `y` as it moves around a hub. Counting unknowns and linear conditions shows that we can
make the series avoid the monomials with `i ≥ 2 ν₁ j` at every site, and those with `j ≥ 2 ν₂ i` at a few hubs.

The paper counts the forbidden monomials in a triangle. We count those in a parallelogram around it, and make up for the
loss by choosing the degrees of the `p_ω'` in another ratio.
-/

noncomputable section
namespace DualDistance
open Finset Rows

variable {K R R' n Ω : Type} [Field K] [CommRing R] [Algebra K R] [CommRing R'] [Algebra K R']

/-- In a series of slope `ν`, the monomials with `i ≥ 2 ν j` lie in a parallelogram. -/
theorem Rows.mem_slope_two_mul {s : Rows K} {ν N D : ℕ} (hs : s ∈ slope K ν D) (hD : D < ν * N)
    (h : ∀ (i : Fin (ν * N)) (j : Fin N), coeff (2 * ν * j + i) j s = 0) : s ∈ slope K (2 * ν) (-1) := by
  intro i j hij
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le (show 2 * ν * j ≤ i by zify at hij ⊢; omega)
  by_cases inside : ν * j + i < ν * N
  · exact h ⟨i, by omega⟩ ⟨j, Nat.lt_of_mul_lt_mul_left (a := ν) (by omega)⟩
  · exact hs _ _ (by zify at inside hD; push_cast; linarith)

variable [Fintype K] [Fintype n] [DecidableEq n] [Fintype Ω]

/-- A polynomial in the entries of a matrix that is 1 at `ω'` and 0 at all other matrices over `K`. -/
def indicator (ω' : Matrix n n K) : MvPolynomial (n × n) K := MvPolynomial.indicator fun p => ω' p.1 p.2

open Classical in
theorem eval_indicator (ω' ω : Matrix n n K) :
    MvPolynomial.eval (fun p => ω p.1 p.2) (indicator ω') = if ω = ω' then 1 else 0 := by
  split_ifs with h
  · exact h ▸ MvPolynomial.eval_indicator_apply_eq_one _
  · exact MvPolynomial.eval_indicator_apply_eq_zero _ _ fun same => h (Matrix.ext fun i j => congrFun same (i, j))

/-- The sum `∑ p_ω'(u, v) δ_ω'(ω W)`, as a linear function of the unknown coefficients. -/
def auxiliary (edge : Ω → Matrix n n K) (D₁ D₂ : ℕ) (u v : R) (W : Matrix n n R) (ω : Matrix n n K) :
    (Ω × Fin D₁ × Fin D₂ → K) →ₗ[K] R :=
  Fintype.linearCombination K fun s => u ^ (s.2.1 : ℕ) * v ^ (s.2.2 : ℕ) *
    MvPolynomial.aeval (fun p => ((Algebra.ofId K R).mapMatrix ω * W) p.1 p.2) (indicator (edge s.1))

variable {edge : Ω → Matrix n n K} {D₁ D₂ ν : ℕ} {p : Ω × Fin D₁ × Fin D₂ → K}

theorem map_auxiliary (f : R →ₐ[K] R') (u v : R) (W : Matrix n n R) (ω : Matrix n n K) :
    f (auxiliary edge D₁ D₂ u v W ω p) = auxiliary edge D₁ D₂ (f u) (f v) (f.mapMatrix W) ω p := by
  simp [auxiliary, Fintype.linearCombination_apply, MvPolynomial.comp_aeval_apply, Matrix.mul_apply, Algebra.ofId_apply]

section OneSide
variable {f : Flow K n} {u v : Rows K} {W : Matrix n n (Rows K)}

/-- Equation (6.1): moving the edge by the flow translates its series. -/
theorem Flow.Moves.auxiliary_mul (hW : f.Moves ν W) {t : K} (hu : translate t u = u) (hv : translate t v = v)
    (ω : Matrix n n K) :
    auxiliary edge D₁ D₂ u v W (ω * f.eval t) p = translate t (auxiliary edge D₁ D₂ u v W ω p) := by
  rw [map_auxiliary, hu, hv, hW.translate_eq, auxiliary, map_mul, f.map_eval, mul_assoc]
  rfl

/-- The type of the series is that of the unknown polynomials, plus a constant. -/
theorem Flow.Moves.auxiliary_mem (hW : f.Moves ν W) (edge : Ω → Matrix n n K) {α β : ℕ} (hu : u ∈ slope K ν α)
    (hv : v ∈ slope K ν β) :
    ∃ c : ℕ, ∀ D₁ D₂ ω p, auxiliary edge D₁ D₂ u v W ω p ∈ slope K ν (D₁ * α + D₂ * β + c : ℕ) := by
  obtain ⟨c, hc⟩ := hW.mem_slope
  obtain ⟨d, hd⟩ := Finite.exists_le fun ω' => (indicator (edge ω')).totalDegree
  refine ⟨d * c, fun D₁ D₂ ω p => Submodule.sum_mem _ fun ⟨ω', i, j⟩ _ => Submodule.smul_mem _ _ ?_⟩
  have entries := Filtration.mul_mem_of_le _ ((slope K ν).map_mem_matrix ω) hc (zero_add _).le
  refine Filtration.mul_mem_of_le _ (Filtration.mul_mem _ (Filtration.pow_mem _ hu i) (Filtration.pow_mem _ hv j))
    (Filtration.aeval_mem _ _ (fun p => entries p.1 p.2) (Int.natCast_nonneg c)) ?_
  norm_cast
  gcongr
  exacts [i.2.le, j.2.le, hd ω']

/-- If the unknowns are not all zero, then some edge has a nonzero series: a nonzero unknown of the least degree is a
coefficient of one of them. -/
theorem exists_auxiliary_ne_zero (injective : Function.Injective edge) (hW : constant.mapMatrix W = 1)
    (hu : constant u = 1) (hv : constant v = 1) (hp : p ≠ 0) :
    ∃ ω, auxiliary edge D₁ D₂ (x * u) (y * v) W (edge ω) p ≠ 0 := by
  classical
  obtain ⟨⟨ω, i, j⟩, nonzero, least⟩ := exists_min_image {s | p s ≠ 0} (fun s => (s.2.1 + s.2.2 : ℕ))
    ((Function.ne_iff.1 hp).imp fun s hs => by simpa using hs)
  simp only [mem_filter, mem_univ, true_and] at nonzero least
  suffices coeff i j (auxiliary edge D₁ D₂ (x * u) (y * v) W (edge ω) p) = p (ω, i, j) from
    ⟨ω, fun zero => nonzero (by rw [← this, zero, map_zero])⟩
  have regroup (i j : ℕ) (δ : Rows K) : (x * u) ^ i * (y * v) ^ j * δ = x ^ i * (y ^ j * (u ^ i * v ^ j * δ)) := by ring
  have leading (ω' : Ω) (i j : ℕ) : coeff 0 0 (u ^ i * v ^ j * MvPolynomial.aeval
      (fun p => ((Algebra.ofId K (Rows K)).mapMatrix (edge ω) * W) p.1 p.2) (indicator (edge ω'))) =
        if ω = ω' then 1 else 0 := by
    have entry (p p' : n) : constant (W p p') = if p = p' then 1 else 0 := congrFun₂ hW p p'
    simp [← constant_apply, hu, hv, MvPolynomial.comp_aeval_apply, Matrix.mul_apply, entry, Algebra.ofId_apply,
      MvPolynomial.aeval_eq_eval, eval_indicator, injective.eq_iff]
  simp only [auxiliary, Fintype.linearCombination_apply, map_sum, map_smul, regroup, coeff_x_pow_mul, coeff_y_pow_mul]
  rw [Fintype.sum_eq_single (ω, i, j)]
  · simp only [le_rfl, ite_true, Nat.sub_self, leading, smul_eq_mul, mul_one]
  · rintro ⟨ω', i', j'⟩ ne
    refine smul_eq_zero.2 (or_iff_not_imp_left.2 fun nonzero' => ?_)
    have := least _ nonzero'
    refine ite_eq_right_iff.2 fun hi => ite_eq_right_iff.2 fun hj => ?_
    obtain ⟨rfl, rfl⟩ : i' = i ∧ j' = j := by simp only at this hi hj; omega
    rw [Nat.sub_self, Nat.sub_self, leading, ite_eq_right fun same => ne (by rw [same])]

end OneSide

namespace Skew
variable {r m : ℕ}

/-- With `s` sites and at most `s / Q` hubs, there are fewer conditions than unknowns. -/
theorem conditions_lt_unknowns {s h A : ℕ} (hr : 16 ≤ r) (hs : 0 < s) (hA : 0 < A) (few : r ^ 4 * h ≤ s) :
    s * (siteSlope r * ((r ^ 4 + 1) * A) * ((r ^ 4 + 1) * A)) +
        h * (hubSlope r * ((r ^ 4 + 1) * (4 * A)) * ((r ^ 4 + 1) * (4 * A))) <
      s * r ^ 4 * (siteSlope r * A * (hubSlope r * (4 * A))) := by
  have cube : 1 ≤ r ^ 3 := Nat.one_le_pow _ _ (by omega)
  have fourth : 1 < r ^ 4 := Nat.one_lt_pow (by omega) (by omega)
  have few : r ^ 3 * 16 * h ≤ s := le_trans (by rw [pow_succ r 3]; gcongr) few
  unfold siteSlope hubSlope
  calc _ = (s + r ^ 3 * 16 * h) * (r + 1) * A ^ 2 * (r ^ 4 + 1) * (r ^ 4 + 1) := by ring
    _ ≤ (s + s) * (r + 1) * A ^ 2 * (r ^ 4 + r ^ 3) * (r ^ 4 + 1) := by gcongr
    _ < (s + s) * (r + 1) * A ^ 2 * (r ^ 4 + r ^ 3) * (r ^ 4 + r ^ 4) := by gcongr
    _ = _ := by ring

variable [hK : QuarticField K r]

/-- A series for each matrix, in which `x` is translated around the sites and `y` around the hubs. -/
structure IsEdgeSeries (Φ : Mat m K → Series K) : Prop where
  mul_a : ∀ ω t, Series.inX (Φ (ω * (a K m).eval t)) = translate t (Series.inX (Φ ω))
  mul_b : ∀ ω t, Series.inY (Φ (ω * (b K m).eval t)) = translate t (Series.inY (Φ ω))

/-- Choose one edge at each site and one at each of a few hubs. There are series on the edges, not all zero, that have
no monomial with `i ≥ 2 ν₁ j` at the former, and none with `j ≥ 2 ν₂ i` at the latter. -/
theorem exists_edgeSeries {Sites Hubs : Type} [Fintype Sites] [Nonempty Sites] [Fintype Hubs] (hr : 16 ≤ r)
    {edge : Sites × K → Mat m K} (injective : Function.Injective edge) (atSite : Sites → Mat m K)
    (atHub : Hubs → Mat m K) (few : r ^ 4 * Fintype.card Hubs ≤ Fintype.card Sites) :
    ∃ Φ, IsEdgeSeries Φ ∧ (∃ ω, Series.inX (Φ (edge ω)) ≠ 0) ∧
      (∀ g, Series.inX (Φ (atSite g)) ∈ slope K (2 * siteSlope r) (-1)) ∧
      ∀ v, Series.inY (Φ (atHub v)) ∈ slope K (2 * hubSlope r) (-1) := by
  obtain ⟨W, one, moves_a, moves_b⟩ := exists_series K m
  have hat_y (ν : ℕ) : hat r y ∈ slope K ν (0 : ℕ) := Filtration.mono _ (hat_y_mem_slope ν) (by omega)
  obtain ⟨c₁, type₁⟩ := moves_a.auxiliary_mem edge (hat_x_mem_slope _) (hat_y _)
  obtain ⟨c₂, type₂⟩ := moves_b.auxiliary_mem edge (hat_y _) (hat_x_mem_slope _)
  obtain ⟨A, large₁, large₂⟩ : ∃ A, c₁ < A ∧ c₂ < 4 * A := ⟨c₁ + c₂ + 1, by omega, by omega⟩
  let Φ := auxiliary edge (siteSlope r * A) (hubSlope r * (4 * A)) (hat r (.x : Series K)) (hat r .y) W
  -- One linear condition for each chosen edge and each monomial of the parallelogram.
  let Region (ν A : ℕ) := Fin (ν * ((r ^ 4 + 1) * A)) × Fin ((r ^ 4 + 1) * A)
  let condition : Sites × Region (siteSlope r) A ⊕ Hubs × Region (hubSlope r) (4 * A) → _ →ₗ[K] K :=
    Sum.elim (fun (g, i, j) => Rows.coeff (2 * siteSlope r * j + i) j ∘ₗ Series.inX.toLinearMap ∘ₗ Φ (atSite g))
      fun (v, i, j) => Rows.coeff (2 * hubSlope r * j + i) j ∘ₗ Series.inY.toLinearMap ∘ₗ Φ (atHub v)
  obtain ⟨p, solves, nonzero⟩ := (Submodule.ne_bot_iff _).1 <| LinearMap.ker_ne_bot_of_finrank_lt
    (f := LinearMap.pi condition) <| by
      simpa only [Module.finrank_pi, Region, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, hK.card_eq] using
        conditions_lt_unknowns hr Fintype.card_pos (Nat.zero_lt_of_lt large₁) few
  have room {ν A c : ℕ} (hν : 0 < ν) (hc : c < A) : ν * A * r ^ 4 + c < ν * ((r ^ 4 + 1) * A) := by
    linarith [Nat.le_mul_of_pos_left A hν]
  have inX (ω) : Series.inX (Φ ω p) = auxiliary edge _ _ (hat r x) (hat r y) (Series.inX.mapMatrix W) ω p := by
    rw [map_auxiliary, map_hat, map_hat, Series.inX_x, Series.inX_y]
  have inY (ω) : Series.inY (Φ ω p) = auxiliary edge _ _ (hat r y) (hat r x) (Series.inY.mapMatrix W) ω p := by
    rw [map_auxiliary, map_hat, map_hat, Series.inY_x, Series.inY_y]
  refine ⟨(Φ · p), ⟨fun ω t => ?_, fun ω t => ?_⟩, ?_, fun g => ?_, fun v => ?_⟩
  · rw [inX, inX, moves_a.auxiliary_mul (translate_hat_x t) (translate_hat_y t)]
  · rw [inY, inY, moves_b.auxiliary_mul (translate_hat_y t) (translate_hat_x t)]
  · simp only [inX, hat_eq_mul K]
    exact exists_auxiliary_ne_zero injective one (by simp) (by simp) nonzero
  · refine mem_slope_two_mul ?_ (room (Nat.succ_pos r) large₁) fun i j => congrFun solves (.inl (g, i, j))
    simpa only [inX, mul_zero, add_zero] using type₁ _ _ (atSite g) p
  · refine mem_slope_two_mul ?_ (room (by unfold hubSlope; positivity) large₂)
      fun i j => congrFun solves (.inr (v, i, j))
    simpa only [inY, mul_zero, zero_add] using type₂ _ _ (atHub v) p

end Skew
end DualDistance
