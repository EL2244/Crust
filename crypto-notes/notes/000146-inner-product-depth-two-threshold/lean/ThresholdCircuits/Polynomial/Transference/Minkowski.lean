import ThresholdCircuits.Polynomial.Transference.Seminorms

/-!
# A lattice or its dual has a short vector

A ball and its dual ball cannot both have a small volume, so Minkowski's theorem applies to one of them. We estimate the
volumes one coordinate at a time. If the layers of the lattice are at distance `u`, then a new coordinate multiplies the
volume by about `1 / u` for the ball, and by about `u` for the dual ball.
-/

namespace ThresholdCircuits.Transference

open Matrix MeasureTheory
open scoped ENNReal

variable {m : ℕ} {r s ℓ u : ℝ}

/-- If every fibre of `K` above `A` has volume at least `c`, then `K` is at least `c` times as large as `A`. -/
theorem mul_volume_le_of_fibres {α β γ : Type} [MeasureSpace α] [MeasureSpace β] [MeasureSpace γ]
    [SFinite (volume : Measure β)] {e : α × β → γ} (he : MeasurePreserving e) {K : Set γ} {A : Set α} {c : ℝ≥0∞}
    (h : ∀ a ∈ A, c ≤ volume {b | e (a, b) ∈ K}) : c * volume A ≤ volume K := by
  have hull := measurableSet_toMeasurable volume (e ⁻¹' K)
  calc c * volume A ≤ c * volume {a | c ≤ volume (Prod.mk a ⁻¹' toMeasurable volume (e ⁻¹' K))} := by
        gcongr
        exact fun a ha => (h a ha).trans (measure_mono fun b hb => subset_toMeasurable _ _ hb)
    _ ≤ volume (toMeasurable volume (e ⁻¹' K)) :=
      (mul_meas_ge_le_lintegral (measurable_measure_prodMk_left hull) c).trans (Measure.prod_apply hull).ge
    _ ≤ volume K := (measure_toMeasurable _).trans_le (he.measure_preimage_le K)

theorem measurePreserving_vecCons : MeasurePreserving fun p : ℝ × (Fin m → ℝ) => vecCons p.1 p.2 := by
  simpa [MeasurableEquiv.piFinSuccAbove] using! (volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) 0).symm

/-- A ball meets many layers if they are close together. -/
theorem le_volume_closedBall {ν : Seminorm ℝ (Fin (m + 1) → ℝ)} {b : Fin m → ℝ} (hb : ℓ * ν (vecCons 1 b) ≤ 2) :
    volume ((restrict ν).closedBall 0 r) * .ofReal (2 * ℓ) ≤ volume (ν.closedBall 0 (r + 2)) := by
  rw [← Real.volume_closedBall 0]
  refine mul_volume_le_of_fibres measurePreserving_vecCons fun t ht => ?_
  rw [← measure_preimage_add_right _ (-(t • b))]
  refine measure_mono fun x hx => ν.mem_closedBall_zero.2 ?_
  calc ν (vecCons t x) = ν (vecCons 0 (x + -(t • b)) + t • vecCons 1 b) := by simp
    _ ≤ restrict ν (x + -(t • b)) + ‖t‖ * ν (vecCons 1 b) := by grw [map_add_le_add, map_smul_eq_mul, restrict_apply]
    _ ≤ r + 2 := by grw [(restrict ν).mem_closedBall_zero.1 hx, mem_closedBall_zero_iff.1 ht, hb]

/-- A dual ball is long in the first coordinate if the layers are far apart. -/
theorem le_volume_dualBall {ν : Seminorm ℝ (Fin (m + 1) → ℝ)} (hs : 0 ≤ s) (hu : 0 < u)
    (far : vecCons u 0 ∈ dualBall ν 1) :
    .ofReal (2 * (2 * u)) * volume (dualBall (restrict ν) s) ≤ volume (dualBall ν (s + 2)) := by
  refine mul_volume_le_of_fibres (measurePreserving_vecCons.comp Measure.measurePreserving_swap) fun F hF => ?_
  obtain ⟨a, ha⟩ := exists_cons_mem_dualBall hs hF
  rw [← Real.volume_closedBall a]
  refine measure_mono fun t (ht : |t - a| ≤ 2 * u) => ?_
  have near : s + |(t - a) / u| * 1 ≤ s + 2 := by simpa [abs_div, abs_of_pos hu, div_le_iff₀ hu] using ht
  simpa [hu.ne'] using dualBall_mono near (add_mem_dualBall ha (smul_mem_dualBall far _))

/-- **A weak form of Mahler's inequality.** The product of the volumes of a ball and a dual ball is large. -/
theorem le_volume_mul_volume (ν : Seminorm ℝ (Fin m → ℝ)) (finite : volume (ν.closedBall 0 (2 * m)) ≠ ∞) :
    8 ^ m ≤ volume (ν.closedBall 0 (2 * m)) * volume (dualBall ν (2 * m)) := by
  induction m with
  | zero =>
    have all {K : Set (Fin 0 → ℝ)} (h : 0 ∈ K) : volume K = 1 := by
      simp [Subsingleton.eq_univ_of_nonempty ⟨0, h⟩, volume_pi]
    rw [all (ν.mem_closedBall_self (by simp)), all fun x => by simp, pow_zero, mul_one]
  | succ m ih =>
    rw [Nat.cast_succ, mul_add_one] at finite ⊢
    obtain ⟨u, nonneg, close, far⟩ := exists_spacing ν
    specialize ih (restrict ν)
    set V := volume ((restrict ν).closedBall 0 (2 * m))
    have layers {d : ℝ} (hd : u < d) : V * .ofReal (2 * (2 / d)) ≤ volume (ν.closedBall 0 (2 * m + 2)) := by
      obtain ⟨b, hb⟩ := close d hd
      have pos : 0 < d := nonneg.trans_lt hd
      exact le_volume_closedBall (b := b) (by grw [hb, div_mul_cancel₀ _ pos.ne'])
    specialize ih (ENNReal.lt_top_of_mul_ne_top_left (ne_top_of_le_ne_top finite (layers (lt_add_one u)))
      (by positivity)).ne
    -- If the layers were at distance zero, the ball would have infinite volume.
    have hu : 0 < u := nonneg.lt_of_ne' fun zero => by
      obtain ⟨n, hn, large⟩ := ENNReal.exists_nat_pos_mul_gt (a := V) (fun h => by simp [h] at ih) finite
      have := layers (d := 4 / n) (by rw [zero]; positivity)
      rw [show (2 * (2 / (4 / n)) : ℝ) = n by field, ENNReal.ofReal_natCast, mul_comm] at this
      exact large.not_ge this
    grw [← layers (lt_two_mul_self hu), ← le_volume_dualBall (by positivity) hu far, pow_succ, ih]
    rw [← mul_assoc, mul_assoc V (.ofReal _), ← ENNReal.ofReal_mul (by positivity),
      show 2 * (2 / (2 * u)) * (2 * (2 * u)) = 8 by field, ENNReal.ofReal_ofNat, mul_right_comm]

/-- Minkowski's theorem, for the lattice of integer vectors. -/
theorem exists_toReal_mem {K : Set (Fin m → ℝ)} (symmetric : ∀ x ∈ K, -x ∈ K) (convex : Convex ℝ K)
    (large : 2 ^ m < volume K) : ∃ v ≠ 0, toReal v ∈ K := by
  let b := Pi.basisFun ℝ (Fin m)
  have : Countable (Submodule.span ℤ (Set.range b)).toAddSubgroup :=
    inferInstanceAs (Countable (Submodule.span ℤ (Set.range b)))
  obtain ⟨⟨x, integer⟩, ne, mem⟩ := exists_ne_zero_mem_lattice_of_measure_mul_two_pow_lt_measure
    (ZSpan.isAddFundamentalDomain' b volume) symmetric convex
    (by simpa [b, ZSpan.fundamentalDomain_pi_basisFun, Real.volume_pi_Ico] using large)
  choose v hv using (b.mem_span_iff_repr_mem ℤ x).1 integer
  obtain rfl : toReal v = x := funext hv
  exact ⟨v, fun zero => ne (by simp [zero]), mem⟩

/-- There is a short nonzero integer vector, or a short nonzero integer functional. -/
theorem short_vector_or_functional (hm : m ≠ 0) (ν : Seminorm ℝ (Fin m → ℝ)) :
    (∃ v ≠ 0, ν (toReal v) ≤ 2 * m) ∨ ∃ F ≠ 0, toReal F ∈ dualBall ν (2 * m) := by
  obtain large | small := lt_or_ge (2 ^ m) (volume (ν.closedBall 0 (2 * m)))
  · exact .inl (by simpa using exists_toReal_mem (by simp) (ν.convex_closedBall ..) large)
  refine .inr (exists_toReal_mem (by simp [dualBall]) convex_dualBall (not_le.1 fun small' => ?_))
  have product := le_volume_mul_volume ν (ne_top_of_le_ne_top (by simp) small)
  grw [small, small', ← mul_pow] at product
  exact product.not_gt (ENNReal.pow_lt_pow_left hm (by norm_num))

end ThresholdCircuits.Transference
