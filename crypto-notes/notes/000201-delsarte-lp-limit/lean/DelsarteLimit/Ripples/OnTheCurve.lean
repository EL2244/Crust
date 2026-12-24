import DelsarteLimit.Curve.Shape
import DelsarteLimit.Ripples.Windows
import DelsarteLimit.Sheet.Construction

/-! # A sequence on the curve is at most binomial, and ripples (Lemma 13.2)

We put the sequence on its side of the MacWilliams identity, and translate Propositions 10.4 and 11.1 back into
statements about its entries. The paper does this for codes, but only feasibility is used. -/

open Set Real Filter Topology

namespace DelsarteLimit

/-- The two branches share only their end. -/
theorem eq_one_of_alpha_eq_beta {k l : ℝ} (hk : k ∈ Ioc 0 1) (hl : l ∈ Ioc 0 1) (h : alpha k = beta l) :
    k = 1 ∧ l = 1 := by
  have one : (1 : ℝ) ∈ Icc 0 1 := ⟨zero_le_one, le_rfl⟩
  have le := (alpha_image.subset (mem_image_of_mem alpha hk)).2
  have ge := (beta_image.subset (mem_image_of_mem beta hl)).1
  exact ⟨alpha_strictMonoOn.injOn (Ioc_subset_Icc_self hk) one (by rw [alpha_one]; linarith),
    beta_strictAntiOn.injOn (Ioc_subset_Icc_self hl) one (by rw [beta_one]; linarith)⟩

/-- Each point of the curve belongs to one edge of one sheet. -/
theorem exists_edge {δ : ℝ} (hδ : δ ∈ Ioo 0 (1 / 2)) : ∃ (U : Sheet) (e : Edge),
    U.dist e = δ ∧ U.rate e = curve δ ∧ BeyondElias (U.rate e) (U.edgeWeight e (e.maxFreq U.σ)) ∧
    ∀ k ∈ Ioc 0 1, (δ = beta k → e.maxFreq U.σ = arcsin k ∧ U.edgeWeight e (e.maxFreq U.σ) = 1 / 2) ∧
      (δ = alpha k → e.maxFreq U.σ = π / 2 ∧
        U.edgeWeight e (e.maxFreq U.σ) = 1 / 2 - √(1 - k ^ 2) * ellipticK k / π) := by
  obtain ⟨cover, branches, -⟩ := curve_shape
  rw [← cover] at hδ
  rcases hδ with ⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩ <;> obtain ⟨U, α, β, R, freq, outer, inner, elias⟩ := exists_sheet hk
  · refine ⟨U, .inner, α, by rw [(branches k hk).2, ← R]; exact eq_sub_of_add_eq (U.rate_add .inner), elias _,
      fun l hl => ⟨fun h => ?_, fun h => ?_⟩⟩
    · obtain ⟨rfl, rfl⟩ := eq_one_of_alpha_eq_beta hk hl h
      exact ⟨arcsin_one.symm, by simpa using inner⟩
    · obtain rfl := alpha_strictMonoOn.injOn (Ioc_subset_Icc_self hk) (Ioc_subset_Icc_self hl) h
      exact ⟨rfl, inner⟩
  · refine ⟨U, .outer, β, R.trans (branches k hk).1.symm, elias _, fun l hl => ⟨fun h => ?_, fun h => ?_⟩⟩
    · obtain rfl := beta_strictAntiOn.injOn (Ioc_subset_Icc_self hk) (Ioc_subset_Icc_self hl) h
      exact ⟨freq, outer⟩
    · obtain ⟨rfl, rfl⟩ := eq_one_of_alpha_eq_beta hl hk h.symm
      exact ⟨freq.trans arcsin_one, by simpa using outer⟩

/-- A sequence near the curve has its light terms erased, and the zeroth terms have almost no excess. -/
theorem NearCurve.exists_identity {U : Sheet} {e : Edge} {η : ℝ} {N : ℕ} {A : ℕ → ℝ}
    (h : NearCurve (U.dist e) (η / log 2) N A) (rate : U.rate e = curve (U.dist e)) (hη : 0 < η) :
    ∃ I : U.Identity N, (∀ j, I.coeff e j = A j * (2 ^ N / size N A)) ∧
      I.Erased e ∧ I.excess e.other 0 = 1 ∧ ∀ e', I.excess e' 0 ≤ exp (η * N) := by
  obtain ⟨I, coeff, own, other⟩ := U.exists_identity e h.feasible
  refine ⟨I, coeff, fun w pos low => by rw [coeff, h.distance w pos low, zero_mul], other, fun e' => ?_⟩
  rcases e.eq_or_eq_other e' with rfl | rfl
  · have := log_pos one_lt_two
    rw [own, div_le_iff₀ h.feasible.size_pos]
    refine le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_left h.large (exp_pos _).le)
    rw [rate, rpow_def_of_pos two_pos, rpow_def_of_pos two_pos, ← exp_add]
    congr 1; field_simp; ring
  · exact other ▸ one_le_exp (by positivity)

/-- A sequence on the curve is at most binomial, because the allowance of a bulk term is its binomial value. -/
theorem no_excess : NoExcess := by
  intro δ hδ ε hε
  obtain ⟨U, e, rfl, rate, -⟩ := exists_edge hδ
  refine ⟨ε / 2 / 4 / log 2, div_pos (by positivity) (log_pos one_lt_two), ?_⟩
  filter_upwards [U.no_excess e (half_pos hε), eventually_poly_le_exp 1 1 (half_pos hε)]
    with N excess poly A near w pos hw
  obtain ⟨I, coeff, erased, -, zero⟩ := near.exists_identity rate (by positivity)
  have size := near.feasible.size_pos
  have le : w ≤ N := by omega
  rw [binomialEntry]
  rcases lt_or_ge (w : ℝ) (U.dist e * N) with low | bulk
  · rw [near.distance w pos low]; positivity
  have allowance : I.coeff e w = I.excess e w * 2 ^ (N * binaryEntropy (w / N)) := by
    rw [Sheet.Identity.excess, e.order_of_le hw,
      U.level_bulk e ((le_div_iff₀ (by exact_mod_cast show 0 < N by omega)).2 bulk),
      rpow_def_of_pos two_pos, mul_assoc, ← exp_add,
      exp_eq_one_iff _ |>.2 (by linear_combination N * binaryEntropy_mul_log_two (w / N)), mul_one]
  -- That differs from the binomial coefficient by at most a factor `N + 1`.
  have choose := (div_le_iff₀ (by positivity)).1 (two_rpow_binaryEntropy_div_le_choose le)
  have bound : I.coeff e w ≤ exp (ε / 2 * N) * (N.choose w * exp (ε / 2 * N)) :=
    allowance ▸ mul_le_mul (excess I erased zero e w le)
      (choose.trans (by gcongr; linarith)) (by positivity) (exp_pos _).le
  rw [coeff, ← le_div_iff₀ (by positivity), mul_left_comm, ← exp_add, ← add_mul, add_halves] at bound
  exact bound.trans_eq (by field_simp)

/-- A sequence on the curve ripples, at the weights and frequencies that the points of its edge stand for. -/
theorem ripples : Ripples := by
  intro δ hδ
  obtain ⟨U, e, rfl, rate, elias, ends⟩ := exists_edge hδ
  have mono := U.edgeWeight_strictMonoOn e
  refine ⟨e.maxFreq U.σ, ⟨e.maxFreq_pos U.σ_mem.1, e.maxFreq_le⟩, U.edgeWeight e, U.edgeWeight_continuousOn e,
    mono, U.edgeWeight_zero e, rate ▸ elias, ends, fun θ₁ θ₃ h₁ h h₃ ε hε => ?_⟩
  -- Stop short of the end of the arc, so that the window lies below `N / 2` and the heavy weights do not count.
  obtain ⟨θ₂, h₁₂, h₂₃⟩ := exists_between h
  have mem₂ : θ₂ ∈ Icc 0 (e.maxFreq U.σ) := ⟨by linarith, by linarith⟩
  have below : 0 < 1 / 2 - U.edgeWeight e θ₂ :=
    sub_pos.2 ((mono mem₂ ⟨(U.zero_mem_freq e).2, le_rfl⟩ (h₂₃.trans_le h₃)).trans_le (U.edgeWeight_le e))
  obtain ⟨γ, hγ, γε, γx⟩ : ∃ γ, 0 < γ ∧ γ ≤ ε ∧ γ ≤ 2 * (1 / 2 - U.edgeWeight e θ₂) ^ 2 :=
    ⟨min _ _, by positivity, min_le_left _ _, min_le_right _ _⟩
  -- By Proposition 11.1, the sum of the bulk terms is large at some frequency `θ` of the shorter arc.
  obtain ⟨η, hη, reached⟩ := U.ceiling_reached e h₁ h₁₂ mem₂.2 (half_pos hγ)
  refine ⟨η / log 2, div_pos hη (log_pos one_lt_two), ?_⟩
  filter_upwards [reached, eventually_gt_atTop 0, eventually_poly_le_exp 2 1 (half_pos hγ)]
    with N reached hN poly A near
  obtain ⟨I, coeff, erased, one, zero⟩ := near.exists_identity rate hη
  obtain ⟨θ, hθ, large⟩ := reached I erased one zero
  refine ⟨θ, ⟨hθ.1, hθ.2.trans h₂₃.le⟩, (show _ ≤ exp (-γ * N) by gcongr).trans ?_⟩
  -- That sum is the ripple of frequency `θ`, up to a far smaller error.
  have mem : θ ∈ Icc 0 (e.maxFreq U.σ) := Icc_subset_Icc h₁ mem₂.2 hθ
  have hx : U.edgeWeight e θ ∈ Ioc 0 (1 / 2) := ⟨(U.edgeWeight_mem_Ioo e mem).1, (U.edgeWeight_mem e mem).2⟩
  simp only [Sheet.Identity.bulkSum, coeff] at large
  rw [U.norm_sum_monomial e mem fun w hw => ((Sheet.mem_bulk e).1 hw).1] at large
  have lighter := mono.monotoneOn mem mem₂ hθ.2
  have close : exp (γ / 2 * N) * exp (-γ * N) < ripple N A (U.edgeWeight e θ) θ + (N + 1) * exp (-γ * N) :=
    calc _ = exp (-(γ / 2) * N) := by rw [← exp_add]; congr 1; ring
      _ < _ := large.trans_le (near.feasible.norm_sum_bulk_le_ripple hx hN near.distance)
      _ ≤ _ := by gcongr; exact γx.trans (by gcongr)
  have pos := (exp_pos (-γ * N)).le
  linarith [mul_le_mul_of_nonneg_right poly pos, mul_nonneg (N.cast_nonneg (α := ℝ)) pos]

end DelsarteLimit
