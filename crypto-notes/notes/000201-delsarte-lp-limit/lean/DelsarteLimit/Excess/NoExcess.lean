import DelsarteLimit.Contours.Bounds
import DelsarteLimit.Contours.Saddle
import DelsarteLimit.Excess.Bulk

/-! # No term has positive excess (Proposition 10.4, Step 4)

If the largest excess were positive, it would be attained only by light and heavy terms. Once the light terms of one
side are erased, all of these contribute with the same sign to one contour integral, whose value is zero. -/

noncomputable section

open Set Real Filter Topology

namespace DelsarteLimit.Sheet

variable (U : Sheet) (e : Edge) {M s : ℝ} {N : ℕ}

variable {U} in
/-- The light terms of the side `e` have been erased. -/
def Identity.Erased (I : U.Identity N) (e : Edge) : Prop := HasDistance (I.coeff e) (U.dist e * N)

variable {U e} in
/-- Outside the bulk of the erased side, only the zeroth term and the heavy terms remain. -/
theorem Identity.Erased.cases {I : U.Identity N} (h : I.Erased e) (hN : 0 < N) {j : ℕ}
    (light : e.order N j < U.dist e) : j = 0 ∨ I.coeff e j = 0 ∨ N < 2 * j ∧ e = .outer := by
  rcases e.order_cases hN j with ⟨-, -, eq⟩ | ⟨lt, -, ⟨he, -⟩ | ⟨-, eq⟩⟩
  · exact j.eq_zero_or_pos.imp_right fun pos => .inl (h j pos ((div_lt_iff₀ (by exact_mod_cast hN)).1 (eq ▸ light)))
  · exact .inr (.inr ⟨lt, he⟩)
  · linarith [(U.dist_mem e).2]

variable {U} in
/-- What a term contributes when the identity is integrated round the ring against the test function. -/
def Identity.contribution (I : U.Identity N) (s : ℝ) (ψ : ℂ → ℂ) (e : Edge) (j : ℕ) : ℝ :=
  I.coeff e j * flux U.σ (U.term N s ψ e j)

variable {U} in
/-- The two sides contribute equally. This is one linear relation between all the entries. -/
theorem Identity.sum_contribution (I : U.Identity N) {ρ : ℝ} {ψ : ℂ → ℂ} (hs : |s| = 1) (hρ : ρ ≤ U.ρ)
    (hψ : Admissible U.σ ρ ψ) :
    ∑ j ∈ Finset.range (N + 1), I.contribution s ψ e j = ∑ j ∈ Finset.range (N + 1), I.contribution s ψ e.other j := by
  have admissible (e' : Edge) (i) (hi : i ∈ Finset.range (N + 1)) := U.admissible_term e' hs hρ hψ (show i ≤ N by grind)
  unfold contribution
  rw [← U.flux_sum _ _ _ (admissible e), ← U.flux_sum _ _ _ (admissible e.other)]
  simp only [I.sum_term e]

/-- No term contributes much more than its excess. -/
theorem contribution_le (hs : |s| = 1) :
    ∃ L > 0, ∀ N > 0, ∀ (I : U.Identity N), ∀ j ≤ N, |I.contribution s (fun _ => 0) e j| ≤ L * I.excess e j := by
  obtain ⟨a, margin⟩ := U.exists_margin
  obtain ⟨L, hL, bound⟩ := U.flux_le e
  refine ⟨L * a⁻¹, mul_pos hL (inv_pos.2 margin.pos), fun N hN I j hj => ?_⟩
  rw [Identity.contribution, abs_mul, abs_of_nonneg (I.nonneg e j), Identity.excess]
  exact (mul_le_mul_of_nonneg_left (bound _ (e.order_mem hN hj) _ U.ρ_pos _ _ _
    (U.admissible_term e hs le_rfl admissible_zero hj) (margin.dominated e hs hN hj)) (I.nonneg e j)).trans_eq (by ring)

/-- A light or heavy term contributes nearly as much as its excess, with a known sign. -/
theorem le_contribution (hs : |s| = 1) {x : ℝ} (hx : x < U.dist e) :
    ∀ᶠ N in atTop, ∀ (I : U.Identity N), ∀ j ≤ N, e.order N j ≤ x →
      I.excess e j / N ^ 2 ≤ (if 2 * j ≤ N then 1 else s) * I.contribution s (fun _ => 0) e j := by
  obtain ⟨a, margin⟩ := U.exists_margin
  have ha := margin.pos
  obtain ⟨θ, hθ, C, -, saddle⟩ := U.le_flux e hx ha ha
  have gap : 0 < 1 - 2 * x := by linarith [(U.dist_mem e).2]
  filter_upwards [saddle, eventually_gt_atTop 0,
    (tendsto_natCast_atTop_atTop.atTop_mul_const gap).eventually_ge_atTop 2] with N saddle hN long I j hj light
  -- Near its saddle, the term times its sign is a light monomial with a positive amplitude. Apply Lemma 10.3.
  obtain ⟨i, hi, eq, along⟩ := U.exists_along e ha hs hN hj (long.trans (by gcongr))
  have sign : |if 2 * j ≤ N then 1 else s| = 1 := by split_ifs <;> simp [hs]
  generalize (if 2 * j ≤ N then 1 else s) = t at sign along
  have admissible := U.admissible_term e hs margin.le_ρ admissible_zero hj
  have bound := saddle i ((div_le_iff₀ (by exact_mod_cast hN)).1 (eq ▸ light)) (fun _ => 0)
    (fun q => t * U.term N s (fun _ => 0) e j q / U.monomial e N i q) _
    (admissible_zero (σ := 0)).1 (fun _ _ => by simpa using hθ.le)
    (admissible.const_mul t) (fun q hq => ?_) fun q hq => ?_
  · have linear := U.flux_sum {()} (fun _ => t) _ fun _ _ => admissible
    simp only [Finset.sum_singleton] at linear
    rw [linear, deriv_const, ← eq] at bound
    rw [Identity.excess, Identity.contribution, mul_div_assoc, mul_left_comm t]
    exact mul_le_mul_of_nonneg_left (by simpa using bound) (I.nonneg e j)
  · have tame := margin.tame q hq
    rw [norm_mul, Complex.norm_real, norm_eq_abs, sign, one_mul, tame.norm_monomial e hN hi, ← eq]
    refine (tame.norm_term_le_of_abs (m := U.height e (e.order N j) q) e ha hs hN hj (by simp)).trans ?_
    gcongr
    exact le_mul_of_one_le_right (by positivity) (one_le_exp (by positivity))
  · have near := margin.nearlyReal _ (U.saddle_mem e ⟨by positivity, by linarith⟩) q hq
    have ne : U.monomial e N i q ≠ 0 := norm_pos_iff.1 (near.norm_monomial e hN hi ▸ exp_pos _)
    obtain ⟨amp, eq, h⟩ := along q near
    simpa [eq, ne] using h

/-- Suppose that the light and heavy terms of one side, apart from the zeroth, all have the sign `t`. Then every term of
that side contributes its excess with the sign `t`, up to an error far smaller than the largest excess. -/
theorem contributions_of_one_sign (hs : |s| = 1) (hM : 0 < M) :
    ∀ᶠ η in 𝓝[>] 0, ∃ L > 0, ∀ᶠ N in atTop, ∀ (I : U.Identity N) K, I.Bounded M K → ∀ t : ℝ, |t| = 1 → ∀ j ≤ N,
      (j ≠ 0 → I.coeff e j ≠ 0 → e.order N j < U.dist e → (if 2 * j ≤ N then 1 else s) = t) →
      I.excess e j / N ^ 2 ≤ t * I.contribution s (fun _ => 0) e j + L * (K * exp (-η * N)) := by
  obtain ⟨L, hL, upper⟩ := U.contribution_le e hs
  filter_upwards [U.excess_bulk_le e hM, Ioo_mem_nhdsGT (half_pos hM)] with η bulk ⟨hη, ηM⟩
  refine ⟨L + 1, by positivity, ?_⟩
  filter_upwards [bulk, U.le_contribution e hs (sub_lt_self _ hη)] with N bulk lower I K bounded t ht j hj sign
  have hN := bounded.length_pos
  have error : 0 < K * exp (-η * N) := mul_pos bounded.pos (exp_pos _)
  rcases le_or_gt (I.excess e j) (K * exp (-η * N)) with small | large
  · -- A term of small excess disappears in the error.
    have shrink : I.excess e j / N ^ 2 ≤ I.excess e j :=
      div_le_self (I.excess_nonneg e j) (one_le_pow₀ (by exact_mod_cast hN))
    have size : |t * I.contribution s (fun _ => 0) e j| ≤ L * I.excess e j := by
      rw [abs_mul, ht, one_mul]; exact upper N hN I j hj
    linarith [(abs_le.1 size).1, mul_le_mul_of_nonneg_left small hL.le]
  · -- A term of large excess is not near the bulk, by Step 3, and is not the zeroth.
    have light : e.order N j < U.dist e - η := lt_of_not_ge fun h => not_le.2 large (bulk I K bounded j hj h)
    have zeroth : I.excess e 0 ≤ K * exp (-η * N) :=
      calc _ ≤ exp (M / 4 * N) := bounded.zero e
        _ ≤ exp (M * N) * exp (-η * N) := by rw [← exp_add, ← add_mul]; gcongr; linarith
        _ ≤ _ := by gcongr; exact bounded.large
    have saddle := lower I j hj light.le
    rw [sign (by rintro rfl; linarith) (fun none => by rw [Identity.excess, none] at large; linarith)
      (light.trans (sub_lt_self _ hη))] at saddle
    linarith [mul_pos hL error]

/-- **Proposition 10.4.** If the light terms of one side are erased and the zeroth terms have no excess, then no term
has. -/
theorem no_excess (hM : 0 < M) :
    ∀ᶠ N : ℕ in atTop, ∀ I : U.Identity N, I.Erased e → (∀ e', I.excess e' 0 ≤ exp (M / 4 * N)) →
      ∀ e', ∀ j ≤ N, I.excess e' j ≤ exp (M * N) := by
  have hs : |e.dir| = 1 := by cases e <;> simp [Edge.dir]
  obtain ⟨η, ⟨L, hL, own⟩, ⟨L', hL', other⟩, (hη : 0 < η)⟩ := ((U.contributions_of_one_sign e hs hM).and
    ((U.contributions_of_one_sign e.other hs hM).and self_mem_nhdsWithin)).exists
  filter_upwards [own, other, eventually_gt_atTop 0, eventually_poly_le_exp (L + L') 3 hη]
    with N own other hN poly I erased zero
  -- Suppose that the largest excess `K`, which is attained at the weight `j₀`, is exponentially large.
  obtain ⟨e₀, j₀, hj₀, largest⟩ := I.exists_largest
  have attained : I.excess e₀ j₀ ≤ I.excess e j₀ + I.excess e.other j₀ := by
    rcases e.eq_or_eq_other e₀ with rfl | rfl <;> simp [I.excess_nonneg]
  generalize I.excess e₀ j₀ = K at largest attained
  refine fun e' j hj => (largest e' j hj).trans (not_lt.1 fun large => ?_)
  have bounded : I.Bounded M K := ⟨hN, large.le, largest, zero⟩
  -- With the sign `e.dir` in the test function, the erased side contributes negatively and the other side positively.
  have negative (j) (hj : j ≤ N) := own I K bounded (-1) (by simp) j hj fun pos some light => by
    obtain ⟨heavy, rfl⟩ := ((erased.cases hN light).resolve_left pos).resolve_left some
    exact ite_eq_right (not_le.2 heavy)
  have positive (j) (hj : j ≤ N) := other I K bounded 1 abs_one j hj fun _ _ light => ite_eq_left_iff.2 fun heavy => by
    cases e
    · rfl
    · simp only [Edge.other, Edge.order, ite_eq_right heavy] at light; linarith [(U.dist_mem .inner).2]
  have hδ : 0 < K * exp (-η * N) := mul_pos bounded.pos (exp_pos _)
  have ratio : exp (η * N) * (K * exp (-η * N)) = K := by rw [mul_left_comm, ← exp_add]; simp
  generalize K * exp (-η * N) = δ at negative positive hδ ratio
  -- But the two sides contribute equally. So `K` is at most a polynomial times the error `δ`, which is absurd.
  have nonneg (e' j) : 0 ≤ I.excess e' j / N ^ 2 := div_nonneg (I.excess_nonneg e' j) (sq_nonneg _)
  have total := le_sum_weights_add (δ := (L + L') * δ)
    (f := fun j => I.contribution e.dir (fun _ => 0) e.other j - I.contribution e.dir (fun _ => 0) e j)
    (fun j hj => by linarith [negative j hj, positive j hj, nonneg e j, nonneg e.other j]) hj₀
  rw [Finset.sum_sub_distrib, I.sum_contribution e hs le_rfl admissible_zero, sub_self] at total
  have small : K ≤ (N + 1) * ((L + L') * δ) * N ^ 2 :=
    attained.trans ((div_le_iff₀ (by positivity)).1 (by rw [add_div]; linarith [negative j₀ hj₀, positive j₀ hj₀]))
  have spare : 0 < (L + L') * (N + 1) * (2 * N + 1) * δ := by positivity
  linarith [mul_le_mul_of_nonneg_right poly hδ.le]

end DelsarteLimit.Sheet
