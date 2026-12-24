import Majority.ParityShrinkage.DefectiveSegments
import Majority.DecisionLists.SimpleTests

/-!
# Only large members pass their Φ on

The heart of Lemma 13.7. The Φ of the members that are not large is wasted on the paths from which they hang. To see
this, restrict at the rate p. That multiplies Φ by at least p², puts the members in 𝒦, and leaves small values of Φ to
those that are not large, so Lemma 12.3 applies.

We apply this to a whole subformula at once, and so do without the paper's step about the influence terms.
-/

namespace Majority
open Complexity

variable {ι : Type} [Fintype ι] [DecidableEq ι] {p η s : ℝ} {g : BoolFn ι}

/-- A member that is not large rarely has Φ > 1/η³ after the restriction. -/
theorem ex_Φover_le_of_small (h0 : 0 < p) (h1 : p ≤ 1) (hη : 0 < η) (hη' : η ≤ 1) (size : L g ≤ s) (small : (η * p) ^ 2 * s ≤ 1) :
    ((ℛ ι p).ex fun ρ => Φover (1 / η ^ 3) (g ↾ ρ)) ≤ 2 * C₀ * η * (p ^ 2 * s) := by
  have hC := one_le_C₀
  have hs : 0 ≤ s := (Nat.cast_nonneg _).trans size
  calc _ ≤ (ℛ ι p).ex fun ρ => η ^ 3 * if 2 ≤ L (g ↾ ρ) then (L (g ↾ ρ) : ℝ) ^ 2 else 0 := Law.ex_mono _ fun ρ => by
          by_cases above : 1 / η ^ 3 < Φ (g ↾ ρ)
          · have big : 1 < η ^ 3 * L (g ↾ ρ) := (div_lt_iff₀' (by positivity)).1 (above.trans_le (Φ_le_L _))
            have two : 2 ≤ L (g ↾ ρ) :=
              Nat.one_lt_cast.1 (big.trans_le (mul_le_of_le_one_left (Nat.cast_nonneg _) (pow_le_one₀ hη.le hη')))
            rw [Φover, ite_eq_left above, ite_eq_left two]
            linarith [Φ_le_L (g ↾ ρ), mul_le_mul_of_nonneg_right big.le (Nat.cast_nonneg (L (g ↾ ρ)))]
          · rw [Φover, ite_eq_right above]; split_ifs <;> positivity
    _ ≤ η ^ 3 * (C₀ * (p ^ 2 * s) * (1 + p ^ 2 * s)) := by
          rw [Law.ex_const_mul]
          exact mul_le_mul_of_nonneg_left ((ex_L_restrict_sq_le h0 h1 g).trans (by gcongr)) (by positivity)
    _ = (η ^ 2 + (η * p) ^ 2 * s) * C₀ * η * (p ^ 2 * s) := by ring
    _ ≤ _ := by gcongr; linarith [pow_le_one₀ (n := 2) hη.le hη']

/-- For a large member, Φ shrinks by almost exactly p². -/
theorem ex_Φover_le_of_large (h0 : 0 < p) (h1 : p ≤ 1) (hη : 0 < η) (size : L g ≤ s) (large : 1 ≤ (η * p) ^ 2 * s) (θ : ℝ) :
    ((ℛ ι p).ex fun ρ => Φover θ (g ↾ ρ)) ≤ p ^ 2 * Φ g + η * (p ^ 2 * s) := by
  have hs : 0 ≤ s := (Nat.cast_nonneg _).trans size
  have influence : totalInfluence g ≤ η * p * s := le_of_sq_le_sq
    (by linarith [totalInfluence_sq_le_Φ g, Φ_le_L g, mul_le_mul_of_nonneg_right large hs]) (by positivity)
  refine (Law.ex_mono _ (ψ := fun ρ => Φ (g ↾ ρ)) fun ρ => ?_).trans ?_
  · unfold Φover; split_ifs; exacts [le_rfl, isMeasure_Φ.nonneg _]
  · rw [ex_Φ_restrict h0.le h1]
    linarith [mul_le_mul_of_nonneg_left influence h0.le, mul_nonneg (sq_nonneg p) (totalInfluence_nonneg g)]

namespace Parameters
variable (P : Parameters)

/-- What Lemma 12.3 charges to a member, on average. -/
theorem ex_Φover_member_le (h0 : 0 < p) (h1 : p ≤ 1) (m : Member ι) :
    (1 + 2 * P.η) * ((ℛ ι p).ex fun ρ => Φover (1 / P.η ^ 3) (m.test ↾ ρ)) ≤
      p ^ 2 * ((if P.s₂ p < m.formula.size then Φ m.formula.eval else 0) + 4 * C₀ * P.η * m.formula.size) := by
  have hC := one_le_C₀; have hη := P.η_pos; have half := P.η_le
  have size := m.L_test_le
  have unit : 0 ≤ P.η * (p ^ 2 * m.formula.size) := by positivity
  split_ifs with large
  · have h := ex_Φover_le_of_large h0 h1 hη size ((div_le_iff₀' (by positivity)).1 large.le) (1 / P.η ^ 3)
    rw [show Φ m.test = Φ m.formula.eval from isMeasure_Φ.beq _ _] at h
    refine (mul_le_mul_of_nonneg_left h (by positivity)).trans ?_
    linarith [mul_le_mul_of_nonneg_left (Φ_le_size m.formula) (by positivity : 0 ≤ P.η * p ^ 2),
      mul_le_mul_of_nonneg_right half unit, le_mul_of_one_le_left unit hC]
  · have h := ex_Φover_le_of_small h0 h1 hη (by linarith) size ((le_div_iff₀' (by positivity)).1 (not_lt.1 large))
    refine (mul_le_mul_of_nonneg_left h (by positivity)).trans ?_
    linarith [mul_le_mul_of_nonneg_right half (mul_nonneg (zero_le_one.trans hC) unit)]

/-- Φ of a formula is at most that of its large members, up to a small fraction of its size and the price of the
slack. -/
theorem Φ_le_massAbove (h0 : 0 < p) (hp : p ≤ P.γ) {F : DeMorganFormula ι} (large : P.l₂ p < F.size) :
    Φ F.eval ≤ massAbove (P.s₂ p) (P.l₂ p) F + 166 * C₀ * P.η * F.size + P.price * P.bandSlack p F := by
  have hη := P.η_pos; have hW := P.W_pos
  have h1 := hp.trans P.γ_le_one
  have restricted := P.ex_measure_le isMeasure_Φ Φ_le_L h0 hp
    (fun ms ρ => (1 + 2 * P.η) * (∑ₗ m ∈ ms, Φover (1 / P.η ^ 3) (m.test ↾ ρ)) + P.η * P.W)
    (fun H => (if P.s₂ p < H.size then Φ H.eval else 0) + 4 * C₀ * P.η * H.size) ?nonneg ?intact ?mean large
  case nonneg =>
    exact fun ms ρ => add_nonneg (mul_nonneg (by positivity) (List.sum_nonneg (by simp [Φover_nonneg]))) (by positivity)
  case intact =>
    refine fun ms f ρ intact => (Φ_decisionList_le (θ := 1 / P.η ^ 3) hη P.η_le (by positivity) intact f).trans ?_
    refine add_le_add le_rfl (add_le_add le_rfl ?_)
    exact (mul_le_mul_of_nonneg_right P.W_large (by positivity)).trans_eq (by field_simp)
  case mean =>
    intro ms
    rw [Law.ex_add, Law.ex_const, Law.ex_const_mul, ex_listSum, ← List.sum_map_mul_left]
    exact add_le_add (List.sum_le_sum fun m _ => P.ex_Φover_member_le h0 h1 m) (by linarith [P.one_le_η_mul_W])
  rw [ex_Φ_restrict h0.le h1, sumMaximal_add, sumMaximal_const_mul, sumMaximal_size, ← massAbove] at restricted
  have influence : 0 ≤ (p - p ^ 2) * totalInfluence F.eval := mul_nonneg (by nlinarith) (totalInfluence_nonneg _)
  exact le_of_mul_le_mul_left (by linarith) (pow_pos h0 2)

/-- The same, summed over the members of a higher scale that are larger than `s`. -/
theorem massAbove_le_massAbove (h0 : 0 < p) (hp : p ≤ P.γ) {l : ℝ} (hs : P.l₂ p ≤ s) (hl : P.l₂ p ≤ l) (F : DeMorganFormula ι) :
    massAbove s l F ≤ massAbove (P.s₂ p) (P.l₂ p) F + 166 * C₀ * P.η * F.size + P.price * P.bandSlack p F := by
  have hC := one_le_C₀; have hη := P.η_pos
  refine (sumMaximal_mono F
    (w' := fun H => massAbove (P.s₂ p) (P.l₂ p) H + 166 * C₀ * P.η * H.size + P.price * P.bandSlack p H) fun H => ?_).trans_eq ?_
  · split_ifs with large
    · exact P.Φ_le_massAbove h0 hp (hs.trans_lt large)
    · exact add_nonneg (add_nonneg (massAbove_nonneg H) (by positivity)) (mul_nonneg P.price_pos.le (P.bandSlack_nonneg H))
  · simp only [massAbove, bandSlack, mass, sumMaximal_add, sumMaximal_sub, sumMaximal_const_mul, sumMaximal_size,
      sumMaximal_sumMaximal F hl, sumMaximal_sumMaximal F (P.l₀_le_l₂.trans hl)]

end Parameters

end Majority
