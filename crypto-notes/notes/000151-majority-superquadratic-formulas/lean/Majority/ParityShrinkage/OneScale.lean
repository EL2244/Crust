import Majority.ParityShrinkage.DefectiveSegments

/-!
# The size of the restricted formula

Section 13.5. An intact segment takes five parity leaves for each live member. Few tiny members are live, by Lemma 12.2,
and there are few large members. A member of intermediate size is constant unless it keeps some influence, and the
chance of that is bounded by its Φ.
-/

namespace Majority
open Complexity

variable {ι : Type} [Fintype ι] [DecidableEq ι] {p : ℝ}

/-- For a function in 𝒦, this is 0 if it is constant and 1 if it is not. -/
noncomputable def survives (g : BoolFn ι) : ℝ := min 1 (4 * totalInfluence g)

theorem survives_nonneg (g : BoolFn ι) : 0 ≤ survives g := le_min zero_le_one (by linarith [totalInfluence_nonneg g])

theorem Simple.one_le_survives {g : BoolFn ι} (h : Simple g) (varies : ¬IsConstant g) : 1 ≤ survives g :=
  le_min le_rfl ((Nat.one_le_cast.2 (relevant_nonempty varies).card_pos).trans h.card_relevant_le)

namespace Parameters
variable (P : Parameters)

/-- The chance that a member that is not tiny survives. -/
theorem ex_survives_le (h0 : 0 < p) (h1 : p ≤ 1) {m : Member ι} (notTiny : P.s₁ p < m.formula.size) :
    ((ℛ ι p).ex fun ρ => survives (m.test ↾ ρ)) ≤
      p ^ 2 * (P.ε * m.formula.size +
        4 / P.ε ^ 11 * (Φ m.formula.eval - if P.s₂ p < m.formula.size then Φ m.formula.eval else 0)) := by
  have hε := P.ε_pos; have hη := P.η_pos
  split_ifs with large
  · have few : 1 < (P.η * p) ^ 2 * m.formula.size := (div_lt_iff₀' (by positivity)).1 large
    have smaller : P.η ^ 2 ≤ P.ε := by nlinarith [P.η_le, P.η_le_ε]
    refine (Law.ex_le_const _ fun _ => min_le_left _ _).trans ?_
    linarith [mul_le_mul_of_nonneg_right smaller (by positivity : 0 ≤ p ^ 2 * m.formula.size)]
  · have size := mul_le_mul_of_nonneg_left ((div_le_iff₀' (by positivity)).1 notTiny.le) hε.le
    calc _ ≤ 4 * (p * totalInfluence m.test) := by
            rw [← ex_totalInfluence_restrict h0.le h1, ← Law.ex_const_mul]
            exact Law.ex_mono _ fun _ => min_le_right _ _
      _ ≤ P.ε ^ 11 + 4 / P.ε ^ 11 * p ^ 2 * totalInfluence m.test ^ 2 := by
            have h : 0 ≤ (P.ε ^ 11 - 2 * p * totalInfluence m.test) ^ 2 / P.ε ^ 11 := by positivity
            exact sub_nonneg.1 (h.trans_eq (by field_simp; ring))
      _ ≤ P.ε ^ 11 + 4 / P.ε ^ 11 * p ^ 2 * Φ m.formula.eval := by
            gcongr; exact (totalInfluence_sq_le_Φ _).trans_eq (isMeasure_Φ.beq _ _)
      _ ≤ _ := by linarith

/-- A rate is good if its members of intermediate size have little Φ and its band has little slack. -/
theorem ex_Lxor_le (h0 : 0 < p) (hp : p ≤ P.γ) {F : DeMorganFormula ι} (large : P.l₂ p < F.size) :
    ((ℛ ι p).ex fun ρ => Lxor (F.eval ↾ ρ)) ≤
      p ^ 2 * (167 * C₀ * P.ε * F.size + 20 / P.ε ^ 11 * P.intermediate p F + P.price * P.bandSlack p F) := by
  have hC := one_le_C₀; have hε := P.ε_pos
  have h1 := hp.trans P.γ_le_one
  let tiny (m : Member ι) := m.formula.size ≤ P.s₁ p
  let other (ρ : Restriction ι) (m : Member ι) : ℝ := if tiny m then 0 else survives (m.test ↾ ρ)
  have other_nonneg (ρ m) : 0 ≤ other ρ m := by unfold other; split_ifs; exacts [le_rfl, survives_nonneg _]
  have restricted := P.ex_measure_le isMeasure_Lxor Lxor_le_L h0 hp
    (fun ms ρ => 5 * (live (fun m => Member.test m ↾ ρ) (ms.filter tiny) + ∑ₗ m ∈ ms, other ρ m))
    (fun H => 5 * C₀ * P.ε * H.size +
      20 / P.ε ^ 11 * ((if P.s₁ p < H.size then Φ H.eval else 0) - if P.s₂ p < H.size then Φ H.eval else 0))
    ?nonneg ?intact ?mean large
  case nonneg =>
    exact fun ms ρ => mul_nonneg (by norm_num) (add_nonneg (Nat.cast_nonneg _) (List.sum_nonneg (by simp [other_nonneg])))
  case intact =>
    refine fun ms f ρ intact => (isMeasure_Lxor.decisionList_le_live (fun m hm => (intact m hm).Lxor_le) f).trans ?_
    gcongr
    exact live_le_live_filter tiny (other_nonneg ρ) fun m hm h varies =>
      ((intact m hm).one_le_survives varies).trans (ite_eq_right h).ge
  case mean =>
    intro ms
    have few := ex_live_le h0 h1 hε (by linarith [P.ε_small]) Member.test (ms.filter tiny) fun m hm =>
      (le_div_iff₀' (by positivity)).1 (m.L_test_le.trans (of_decide_eq_true (List.mem_filter.1 hm).2))
    have member (m : Member ι) : 5 * C₀ * P.ε * p ^ 2 * (if tiny m then (L m.test : ℝ) else 0) + 5 * (ℛ ι p).ex (other · m) ≤
        p ^ 2 * (5 * C₀ * P.ε * m.formula.size + 20 / P.ε ^ 11 * ((if P.s₁ p < m.formula.size then Φ m.formula.eval else 0) -
          if P.s₂ p < m.formula.size then Φ m.formula.eval else 0)) := by
      by_cases h : tiny m
      · simp only [other, ite_eq_left h, ite_eq_right (not_lt.2 h), ite_eq_right (not_lt.2 (le_trans h P.s₁_le_s₂)), Law.ex_const]
        linarith [mul_le_mul_of_nonneg_left m.L_test_le (by positivity : 0 ≤ C₀ * P.ε * p ^ 2)]
      · simp only [other, ite_eq_right h, ite_eq_left (not_le.1 h), show 20 / P.ε ^ 11 = 5 * (4 / P.ε ^ 11) by ring]
        linarith [P.ex_survives_le h0 h1 (not_le.1 h),
          le_mul_of_one_le_left (by positivity : 0 ≤ P.ε * p ^ 2 * m.formula.size) hC]
    have members := List.sum_le_sum (l := ms) fun m _ => member m
    rw [List.sum_map_add, List.sum_map_mul_left, List.sum_map_mul_left, List.sum_map_ite, List.sum_map_zero] at members
    have once : C₀ * P.ε * P.ε ^ 2 ≤ 1 / 2 :=
      (mul_le_of_le_one_right (by positivity) (pow_le_one₀ hε.le (by linarith [P.ε_le]))).trans P.ε_small
    rw [Law.ex_const_mul, Law.ex_add, ex_listSum]
    linarith [P.one_le_η_mul_W]
  refine restricted.trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg p))
  simp only [intermediate, massAbove, sumMaximal_add, sumMaximal_sub, sumMaximal_const_mul, sumMaximal_size]
  linarith [mul_le_mul_of_nonneg_right P.η_le_ε (by positivity : 0 ≤ C₀ * F.size)]

end Parameters

end Majority
