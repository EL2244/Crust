import DelsarteLimit.Codes.Bound
import DelsarteLimit.Codes.Unbiased
import DelsarteLimit.Curve.ClosedForm
import DelsarteLimit.Curve.Value
import DelsarteLimit.Erasing.LowerBound
import DelsarteLimit.Ripples.Biased
import DelsarteLimit.Ripples.UpperBound

/-! # The two theorems

Erasing the short distances of a random code gives feasible sequences that approach the curve. Every sequence that
reaches the curve is at most binomial and ripples. The ripples begin at the minimum distance, so no sequence passes the
curve. Their frequencies fill an interval, so they are a bias modulo every large prime, and no code reaches it. -/

open Set Real Filter Topology

namespace DelsarteLimit

variable {δ R : ℝ}

/-- The program always has a solution, which comes from a code of one word. -/
theorem exists_solution (N : ℕ) (δ : ℝ) : ∃ A, Feasible N A ∧ HasDistance A (δ * N) := by
  obtain ⟨feasible, distance, -⟩ :=
    delsarte_bound N δ {fun _ => false} (Finset.singleton_nonempty _) (by simp [Code.DistanceAtLeast])
  exact ⟨_, feasible, distance⟩

theorem LP_pos (N : ℕ) (δ : ℝ) : 0 < LP N δ := by
  obtain ⟨A, feasible, distance⟩ := exists_solution N δ
  exact feasible.size_pos.trans_le (feasible.size_le_LP distance)

/-- No rate above the curve is feasible. -/
theorem LP_le (hδ : δ ∈ Ioo 0 (1 / 2)) (hR : curve δ < R) : ∀ᶠ N : ℕ in atTop, LP N δ ≤ 2 ^ (R * N) := by
  filter_upwards [size_lt_of_curve_lt hδ hR] with N small
  refine csSup_le (Set.Nonempty.image _ (exists_solution N δ)) ?_
  rintro _ ⟨A, ⟨feasible, distance⟩, rfl⟩
  exact (small A feasible distance).le

/-- **Theorem 1.1.** Every rate below the curve is feasible, and no rate above it is. -/
theorem limit : Limit := by
  intro δ hδ
  refine tendsto_order.2 ⟨fun R hR => ?_, fun R hR => ?_⟩ <;> obtain ⟨R', h₁, h₂⟩ := exists_between hR
  · filter_upwards [le_LP hδ h₂, eventually_gt_atTop 0] with N large hN
    exact h₁.trans_le ((le_div_iff₀ (by positivity)).2 ((le_logb_iff_rpow_le one_lt_two (LP_pos N δ)).2 large))
  · filter_upwards [LP_le hδ h₁, eventually_gt_atTop 0] with N small hN
    exact ((div_le_iff₀ (by positivity)).2 ((logb_le_iff_le_rpow one_lt_two (LP_pos N δ)).2 small)).trans_lt h₂

/-- **Theorem 1.2.** A code on the curve would be at most binomial and yet biased modulo a large prime. -/
theorem gap : Gap := by
  intro δ hδ
  -- Sequences on the curve are biased between the weights `x₁ N` and `x₂ N`. That is beyond the Elias–Bassalygo
  -- distance, even for a rate `R` slightly below the curve, so codes of rate `R` are unbiased there.
  obtain ⟨x₁, x₂, elias, half, biased⟩ := curve_is_biased δ hδ
  obtain ⟨R, elias, hR⟩ : ∃ R, BeyondElias R x₁ ∧ R ∈ Ioo 0 (curve δ) :=
    ((elias.eventually.2.filter_mono nhdsWithin_le_nhds).and (Ioo_mem_nhdsLT (curve_mem hδ).1)).exists
  have unbiased := codes_are_unbiased R ⟨hR.1, hR.2.trans (curve_mem hδ).2⟩ x₁ x₂ elias half
  -- Take a prime that is large enough for both, and the weight and the frequency of the bias.
  obtain ⟨p₀, both⟩ := eventually_atTop.1 (biased.and unbiased)
  obtain ⟨p, large, prime⟩ := Nat.exists_infinite_primes p₀
  obtain ⟨⟨x₀, hx₀, m, coprime, biased⟩, unbiased⟩ := both p large
  obtain ⟨c, hc, unbiased⟩ := unbiased prime x₀ hx₀ m coprime
  -- Within `η` of the curve, a sequence is both at most binomial and biased, up to factors `e^(c N)`.
  obtain ⟨η₁, hη₁, biased⟩ := biased c hc
  obtain ⟨η₂, hη₂, binomial⟩ := no_excess δ hδ c hc
  obtain ⟨η, hη, lt⟩ := exists_between (lt_min hη₁ (lt_min hη₂ (sub_pos.2 hR.2)))
  obtain ⟨lt₁, lt₂, lt₃⟩ : η < η₁ ∧ η < η₂ ∧ η < curve δ - R := by simpa only [lt_min_iff] using lt
  refine ⟨η, hη, ?_⟩
  filter_upwards [biased, unbiased, binomial] with N biased unbiased binomial code distance
  -- So no code is that close.
  by_contra! close
  have nonempty : code.Nonempty := Finset.card_pos.1 (by exact_mod_cast (rpow_pos_of_pos two_pos _).trans close)
  obtain ⟨feasible, erased, size, -⟩ := delsarte_bound N δ code nonempty distance
  have near {η' : ℝ} (lt : η < η') : NearCurve δ η' N (distanceDistribution code) :=
    nearCurve_of_le feasible erased (close.le.trans size.ge) (by linarith)
  have rate : (2 : ℝ) ^ (R * N) ≤ code.card :=
    (rpow_le_rpow_of_exponent_le one_le_two (by gcongr; linarith)).trans close.le
  obtain ⟨x, hx, strong⟩ := biased _ (near lt₁)
  exact strong.not_ge (unbiased code rate (binomial _ (near lt₂)) x _ hx (by simpa using hc.le))

/-- The two theorems together. -/
theorem overestimate : Overestimate := by
  intro δ hδ
  obtain ⟨c, hc, codes⟩ := gap δ hδ
  refine ⟨c / 2, half_pos hc, ?_⟩
  filter_upwards [codes, le_LP hδ (sub_lt_self _ (half_pos hc))] with N codes large code distance
  calc _ ≤ (2 : ℝ) ^ (c / 2 * N) * 2 ^ ((curve δ - c) * N) := by gcongr; exact codes code distance
    _ = 2 ^ ((curve δ - c / 2) * N) := by rw [← rpow_add two_pos]; congr 1; ring
    _ ≤ LP N δ := large

end DelsarteLimit
