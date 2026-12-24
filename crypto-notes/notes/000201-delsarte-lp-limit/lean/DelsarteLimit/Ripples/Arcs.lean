import DelsarteLimit.Ripples.Terms

/-! # The ceiling is reached on every arc (Proposition 11.1)

If the bulk of the erased side were exponentially small on an arc, we could afford a larger test function there and a
smaller one elsewhere. The zeroth term of the other side would then contribute a positive amount that nothing can
cancel. -/

noncomputable section

open Set Real Filter Topology

namespace DelsarteLimit.Sheet

variable {U : Sheet} (e : Edge) {a θ₁ θ₂ ρ r : ℝ} {N : ℕ}

/-- The weights of the bulk terms. -/
def bulk (U : Sheet) (e : Edge) (N : ℕ) : Finset ℕ := {j ∈ Finset.range (N + 1) | U.dist e ≤ e.order N j}

theorem mem_bulk {j : ℕ} : j ∈ U.bulk e N ↔ j ≤ N ∧ U.dist e ≤ e.order N j := by simp [bulk, Nat.lt_succ_iff]

/-- The paper's `P` or `Q`, times the test function. On the edge, its modulus is `|P| e^(-N Z)` or `|Q| e^(-N X)`. -/
def Identity.bulkSum (I : U.Identity N) (e : Edge) (q : ℂ) : ℂ := ∑ j ∈ U.bulk e N, I.coeff e j * U.monomial e N j q

/-- A multiplier is not small at its own corner. -/
theorem Multiplier.le_abs_corner_sub {c : ℝ} {ψ : ℂ → ℂ} (hψ : U.Multiplier e θ₁ θ₂ ρ r c ψ) (hr : 0 < r) (hc : 0 < c) :
    r ≤ |e.corner - e.other.corner| := not_lt.1 fun lt => by
  linarith [hψ.other_corner _ (ofReal_mem_quarter e.corner_mem)
    (by rw [← Complex.ofReal_sub, Complex.norm_real, norm_eq_abs]; linarith)]

/-- The other side contributes at least what its zeroth term does, up to a small error. -/
theorem Margin.other_side (margin : U.Margin a) (hr : 0 < r) (hρ : ρ ∈ Ioc 0 a) :
    ∃ θ > 0, ∃ C > 0, ∃ L > 0, ∀ᶠ N : ℕ in atTop, ∀ c > 0, ∀ ψ, U.Multiplier e θ₁ θ₂ ρ r c ψ →
      (∀ q ∈ quarter ∪ extendedHalfDisc ρ, ‖ψ q‖ ≤ θ) → ∀ (I : U.Identity N) K, (∀ j ≤ N, I.excess e.other j ≤ K) →
      I.excess e.other 0 * exp (N * ((ψ e.corner).re - C * ‖deriv ψ e.corner‖ ^ 2)) / N ^ 2 ≤
        ∑ j ∈ Finset.range (N + 1), I.contribution 1 ψ e.other j +
          (N + 1) * (L * exp (N * ((ψ e.corner).re - c)) * K) := by
  have hρ' : ρ ∈ Ioc 0 U.ρ := ⟨hρ.1, hρ.2.trans margin.le_ρ⟩
  obtain ⟨θ, hθ, C, hC, positive⟩ := margin.positive_of_saddle (θ₁ := θ₁) (θ₂ := θ₂) e hr hρ
  obtain ⟨θ', hθ', L, hL, light⟩ := U.small_of_saddle (θ₁ := θ₁) (θ₂ := θ₂) e e.other hr hρ'
  obtain ⟨L', hL', bulk⟩ := U.small_of_bulk (θ₁ := θ₁) (θ₂ := θ₂) (r := r) e hρ'
  refine ⟨_, lt_min hθ hθ', C, hC, _, add_pos hL hL', ?_⟩
  filter_upwards [positive, eventually_gt_atTop 0] with N positive hN c hc ψ hψ small I K hK
  specialize positive c ψ hψ fun q hq => (small q hq).trans (min_le_left _ _)
  specialize light c ψ hψ (fun q hq => (small q (.inl hq)).trans (min_le_right _ _)) N hN I
  specialize bulk c ψ hψ N hN I
  have hE := exp_pos (N * ((ψ e.corner).re - c))
  generalize exp (N * ((ψ e.corner).re - c)) = E at *
  have K₀ := (I.excess_nonneg _ _).trans (hK 0 N.zero_le)
  have error : 0 ≤ L * E * K ∧ 0 ≤ L' * E * K := ⟨by positivity, by positivity⟩
  -- Every term is small or positive.
  have each (j) (hj : j ≤ N) : 0 ≤ I.contribution 1 ψ e.other j + (L + L') * E * K := by
    rcases le_total (U.dist e.other) (e.other.order N j) with h | h
    · linarith [(abs_le.1 (bulk j hj h)).1, mul_le_mul_of_nonneg_left (hK j hj) (mul_pos hL' hE).le, error.1]
    by_cases which : |U.saddle e.other (e.other.order N j) - e.other.corner| ≤ r ∨ N < 2 * j
    · linarith [(abs_le.1 (light j hj h which)).1, mul_le_mul_of_nonneg_left (hK j hj) (mul_pos hL hE).le, error.2]
    obtain ⟨far, le⟩ := not_or.1 which
    rw [Edge.order_of_le _ (not_lt.1 le)] at h far
    have : 0 ≤ I.contribution 1 ψ e.other j :=
      mul_nonneg (I.nonneg e.other j) (le_trans (by positivity) (positive j (not_lt.1 le) h (not_le.1 far).le))
    positivity
  -- The zeroth term is among the positive ones, and its saddle is the corner.
  have zeroth := positive 0 N.zero_le
  simp only [Nat.cast_zero, zero_div, saddle_zero, Edge.other_other] at zeroth
  replace zeroth :=
    mul_le_mul_of_nonneg_left (zeroth (U.dist_mem _).1.le (hψ.le_abs_corner_sub e hr hc)) (I.nonneg e.other 0)
  rw [← mul_div_assoc, I.coeff_mul_exp, Edge.order_zero, add_sub_assoc, add_sub_cancel_left] at zeroth
  refine zeroth.trans (show I.contribution 1 ψ e.other 0 ≤ _ from ?_)
  linarith [le_sum_weights_add each N.zero_le, error.1, error.2]

/-- A bound on each bulk monomial in terms of its level gives a bound on the sum of the bulk terms. -/
theorem Identity.norm_sum_bulk_le (I : U.Identity N) {f : ℕ → ℂ} {B K m : ℝ} (hN : 0 < N)
    (hK : ∀ j ≤ N, I.excess e j ≤ K) (hB : 0 ≤ B)
    (h : ∀ j ≤ N, e.order N j ∈ Icc (U.dist e) (1 / 2) → ‖f j‖ ≤ B * exp (N * (U.level e (e.order N j) + m))) :
    ‖∑ j ∈ U.bulk e N, I.coeff e j * f j‖ ≤ (N + 1) * (B * exp (N * m) * K) := by
  have K₀ := (I.excess_nonneg _ _).trans (hK 0 N.zero_le)
  refine norm_sum_weights_le (Finset.filter_subset _ _) (by positivity) fun j hj => ?_
  obtain ⟨hj, bulk⟩ := (mem_bulk e).1 hj
  have := I.abs_coeff_mul_le e ((abs_norm _).trans_le (h j hj ⟨bulk, (e.order_mem hN hj).2⟩))
  exact le_trans (by simpa [abs_mul] using this) (mul_le_mul_of_nonneg_left (hK j hj) (by positivity))

/-- At a point of the edge where the sum of the bulk terms is small, that makes up for a large multiplier. -/
theorem Margin.norm_folded_bulk_le (margin : U.Margin a) (I : U.Identity N) {ψ : ℂ → ℂ} {φ θ m K : ℝ} (hN : 0 < N)
    (K₁ : 1 ≤ K) (hK : ∀ j ≤ N, I.excess e j ≤ K) (hφ : φ ∈ Icc 0 (e.maxFreq U.σ))
    (small : ‖ψ (e.path φ)‖ ≤ θ) (left : -(ψ (e.path φ)).re ≤ m)
    (faint : ‖I.bulkSum e (e.path φ)‖ ≤ exp (-(2 * θ) * N)) :
    ‖∑ j ∈ U.bulk e N, I.coeff e j * U.term N 1 ψ e j (e.path φ)‖ ≤ (N + 1) * (a⁻¹ * exp (N * m) * K) := by
  have ha := margin.pos
  have tame := margin.tame _ (e.path_mem_quarter hφ)
  have folded := I.norm_sum_bulk_le e (f := fun j => U.mirror N j (e.path φ) e) (m := 0) hN hK zero_le_one
    fun j hj bulk => (tame.norm_mirror_le e hN hj).trans
      (by rw [one_mul, add_zero]; gcongr; exact U.height_path_le_level e bulk hφ)
  generalize e.path φ = q at *
  have hN : (0 : ℝ) ≤ N := N.cast_nonneg
  -- In the right half the sum is small, and in the left half the multiplier is.
  have r : ‖Complex.exp (N * ψ q)‖ * ‖I.bulkSum e q‖ ≤ exp (N * m) * ((N + 1) * K) := by
    refine (mul_le_mul_of_nonneg_left faint (norm_nonneg _)).trans
      (le_trans ?_ (le_mul_of_one_le_right (exp_pos _).le (by nlinarith)))
    rw [Complex.norm_exp, ← exp_add, exp_le_exp, show (N * ψ q).re = N * (ψ q).re by simp]
    nlinarith [(Complex.re_le_norm _).trans small]
  have l : ‖Complex.exp (-(N * ψ q))‖ * ‖∑ j ∈ U.bulk e N, I.coeff e j * U.mirror N j q e‖ ≤
      exp (N * m) * ((N + 1) * K) :=
    mul_le_mul (by simpa [Complex.norm_exp] using mul_le_mul_of_nonneg_left left hN) (by simpa using folded)
      (norm_nonneg _) (exp_pos _).le
  have expand : ∑ j ∈ U.bulk e N, I.coeff e j * U.term N 1 ψ e j q =
      U.right (U.twist N 1) q * (Complex.exp (N * ψ q) * I.bulkSum e q) +
      U.left (U.twist N 1) q * (Complex.exp (-(N * ψ q)) * ∑ j ∈ U.bulk e N, I.coeff e j * U.mirror N j q e) := by
    simp only [Identity.bulkSum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by rw [term, Complex.ofReal_one]; ring
  rw [expand]
  refine (norm_add_le _ _).trans ?_
  simp only [norm_mul]
  linarith [mul_le_mul (tame.norm_right_le ha N 1) r (by positivity) (by positivity),
    mul_le_mul (tame.norm_left_le ha N 1) l (by positivity) (by positivity)]

/-- The bulk of the side `e` contributes little if its sum is small on the arc. -/
theorem Margin.own_bulk (margin : U.Margin a) (hρ : ρ ∈ Ioc 0 a) {c θ : ℝ} {ψ : ℂ → ℂ}
    (hψ : U.Multiplier e θ₁ θ₂ ρ r c ψ) (small : ∀ q ∈ quarter, ‖ψ q‖ ≤ θ) (sub : Icc θ₁ θ₂ ⊆ Icc 0 (e.maxFreq U.σ)) :
    ∃ L > 0, ∀ N > 0, ∀ (I : U.Identity N), ∀ K ≥ 1, (∀ j ≤ N, I.excess e j ≤ K) →
      (∀ φ ∈ Icc θ₁ θ₂, ‖I.bulkSum e (e.path φ)‖ ≤ exp (-(2 * θ) * N)) →
      ∑ j ∈ U.bulk e N, I.contribution 1 ψ e j ≤ (N + 1) * (L * exp (N * ((ψ e.corner).re - c)) * K) := by
  have ha := margin.pos
  obtain ⟨L, hL, contour⟩ := hψ.bulk
  refine ⟨L * a⁻¹, by positivity, fun N hN I K K₁ hK arc => ?_⟩
  have left := hψ.left_half
  generalize (ψ e.corner).re - c = m at contour left
  have admissible (j) (hj : j ∈ U.bulk e N) :=
    U.admissible_term e abs_one (hρ.2.trans margin.le_ρ) hψ.admissible ((mem_bulk e).1 hj).1
  unfold Identity.contribution
  rw [← U.flux_sum _ _ _ admissible]
  refine (le_abs_self _).trans ((contour _ ((N + 1) * (a⁻¹ * exp (N * m) * K))
    (.sum fun j hj => (admissible j hj).const_mul _) (fun φ hφ => ?_) fun q hq low => ?_).trans_eq (by ring))
  · -- On the arc, we bound the terms together.
    have hq := e.path_mem_quarter (sub hφ)
    exact margin.norm_folded_bulk_le e I hN K₁ hK (sub hφ) (small _ hq) (left _ hq) (arc φ hφ)
  · -- On the rest of the contour, we bound them one by one.
    have tame : U.Tame a q := hq.elim (margin.tame q) fun hq =>
      (margin.nearlyReal _ e.corner_mem q (Metric.ball_subset_ball hρ.2 hq)).toTame
    exact I.norm_sum_bulk_le e hN hK (inv_pos.2 ha).le fun j hj bulk =>
      tame.norm_term_le_of_abs e ha abs_one hN hj (by linarith [low _ bulk])

/-- The rest of the erased side contributes little. It consists of the zeroth term, whose saddle is on the other edge,
and the heavy terms. -/
theorem own_rest (U : Sheet) (e : Edge) (hr : 0 < r) (hρ : ρ ∈ Ioc 0 U.ρ) :
    ∃ θ > 0, ∃ L > 0, ∀ c ψ, U.Multiplier e θ₁ θ₂ ρ r c ψ → (∀ q ∈ quarter, ‖ψ q‖ ≤ θ) →
      ∀ N > 0, ∀ (I : U.Identity N) K, I.Erased e → (∀ j ≤ N, I.excess e j ≤ K) →
        ∑ j ∈ Finset.range (N + 1) \ U.bulk e N, I.contribution 1 ψ e j ≤
          (N + 1) * (L * exp (N * ((ψ e.corner).re - c)) * K) := by
  obtain ⟨θ, hθ, L, hL, light⟩ := U.small_of_saddle (θ₁ := θ₁) (θ₂ := θ₂) e e hr hρ
  refine ⟨θ, hθ, L, hL, fun c ψ hψ small N hN I K erased hK => ?_⟩
  have K₀ := (I.excess_nonneg _ _).trans (hK 0 N.zero_le)
  refine (le_abs_self _).trans (norm_sum_weights_le (E := ℝ) Finset.sdiff_subset (by positivity) fun j hj => ?_)
  simp only [Finset.mem_sdiff, Finset.mem_range, Nat.lt_succ_iff, mem_bulk, not_and, not_le] at hj
  have bound (which) := (light c ψ hψ small N hN I j hj.1 (hj.2 hj.1).le which).trans
    (mul_le_mul_of_nonneg_left (hK j hj.1) (by positivity))
  rcases erased.cases hN (hj.2 hj.1) with rfl | none | ⟨heavy, -⟩
  · exact bound (.inl (by simpa [saddle_zero] using hr.le))
  · rw [Identity.contribution, none, zero_mul, norm_zero]; positivity
  · exact bound (.inr heavy)

/-- **Proposition 11.1, for the edge of the erased side.** There is no arc of that edge on which the sum of the bulk
terms is exponentially below its ceiling. The paper says the same of the other edge, but neither main theorem uses
that. -/
theorem ceiling_reached (U : Sheet) (e : Edge) {ε : ℝ} (h₁ : 0 ≤ θ₁) (h : θ₁ < θ₂) (h₂ : θ₂ ≤ e.maxFreq U.σ)
    (hε : 0 < ε) :
    ∃ η > 0, ∀ᶠ N : ℕ in atTop, ∀ I : U.Identity N, I.Erased e → I.excess e.other 0 = 1 →
      (∀ e', I.excess e' 0 ≤ exp (η * N)) → ∃ θ ∈ Icc θ₁ θ₂, exp (-ε * N) < ‖I.bulkSum e (e.path θ)‖ := by
  obtain ⟨a, margin⟩ := U.exists_margin
  obtain ⟨ρ, hρ, r, hr, multipliers⟩ := U.exists_multiplier e h₁ h h₂ margin.pos
  have hρ' : ρ ∈ Ioc 0 U.ρ := ⟨hρ.1, hρ.2.trans margin.le_ρ⟩
  obtain ⟨t₁, ht₁, C, hC, L₁, -, other⟩ := margin.other_side (θ₁ := θ₁) (θ₂ := θ₂) e hr hρ
  obtain ⟨t₂, ht₂, L₂, -, rest⟩ := U.own_rest (θ₁ := θ₁) (θ₂ := θ₂) e hr hρ'
  -- Take a multiplier that is small enough for these estimates, and small compared with `ε`.
  obtain ⟨t, ht, lt⟩ := exists_between (lt_min (half_pos hε) (lt_min ht₁ ht₂))
  simp only [lt_min_iff] at lt
  obtain ⟨ψ, c, hc, hψ, small, gain⟩ := multipliers t ht C hC
  obtain ⟨L₃, -, bulk⟩ := margin.own_bulk e hρ hψ (fun q hq => small q (.inl hq)) (Icc_subset_Icc h₁ h₂)
  -- Its net gain is `3 M`. One third pays for the excesses, by Proposition 10.4, and the rest for polynomial factors.
  obtain ⟨M, hM, eq⟩ : ∃ M > 0, c = C * ‖deriv ψ e.corner‖ ^ 2 + 3 * M :=
    ⟨(c - C * ‖deriv ψ e.corner‖ ^ 2) / 3, by linarith, by ring⟩
  refine ⟨M / 4, by positivity, ?_⟩
  filter_upwards [other, U.no_excess e hM, eventually_gt_atTop 0, eventually_poly_le_exp (L₁ + L₂ + L₃) 1 hM,
    eventually_poly_le_exp 1 2 hM] with N other excess hN poly₁ poly₂ I erased one zero
  by_contra! faint
  specialize excess I erased zero
  -- The erased side contributes little, and the other side as much as its zeroth term. Yet they contribute equally.
  specialize bulk N hN I _ (one_le_exp (by positivity)) (excess e)
    fun φ hφ => (faint φ hφ).trans (by gcongr; linarith [lt.1])
  specialize rest c ψ hψ (fun q hq => (small q (.inl hq)).trans lt.2.2.le) N hN I _ erased (excess e)
  specialize other c hc ψ hψ (fun q hq => (small q hq).trans lt.2.1.le) I _ (excess e.other)
  rw [← I.sum_contribution e abs_one hρ'.2 hψ.admissible, one, one_mul,
    ← Finset.sum_sdiff (show U.bulk e N ⊆ Finset.range (N + 1) from Finset.filter_subset _ _)] at other
  have split : exp (N * ((ψ e.corner).re - C * ‖deriv ψ e.corner‖ ^ 2)) =
      exp (M * N) * (exp (N * ((ψ e.corner).re - c)) * exp (M * N)) * exp (M * N) := by
    simp only [← exp_add, eq]; congr 1; ring
  have hE := mul_pos (exp_pos (N * ((ψ e.corner).re - c))) (exp_pos (M * N))
  have total := other.trans (show _ ≤ exp (M * N) * (exp (N * ((ψ e.corner).re - c)) * exp (M * N)) by
    linarith [mul_le_mul_of_nonneg_right poly₁ hE.le])
  rw [split, div_le_iff₀ (by positivity)] at total
  linarith [le_of_mul_le_mul_left total (by positivity), N.cast_nonneg (α := ℝ)]

end DelsarteLimit.Sheet
