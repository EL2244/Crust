import DeterminantPCP.Tests.Vote
import DeterminantPCP.Tests.Line

/-!
# The low-degree test

Lemma 7.2. A table that passes the test may still break a few rules all over the space, so those are discarded. The
neighbors that the remaining rules read still mix, and repeated votes repair the table until it obeys those rules
everywhere. Along a direction in which most rules were kept, the repaired table has low degree.
-/

noncomputable section

namespace DeterminantPCP

open Vote

variable {F X Y : Type} [Field F] [Fintype F] [AddCommGroup X] [Module F X] [AddCommGroup Y] [Module F Y]
  {H : Law X} {d : ℕ} {r c : ℝ}

/-- The neighbors mix, even after a fraction `r` of the rules has been discarded. -/
theorem Evading.bias_neighbor [Fintype X] (hH : Evading F H r) (hd : d + 2 ≤ Fintype.card F)
    (lower : 1 / (Fintype.card F - 1) ≤ r) (upper : r ≤ 1 / 2) {Kept : Rule F X d → Prop}
    (few : (H.prod (offsets F d)).pr (¬ Kept ·) ≤ r) : BiasAtMost (neighbor ((H.prod (offsets F d)).cond Kept)) (4 * r) :=
  .mixture _ fun i =>
    have all : BiasAtMost ((H.prod (offsets F d)).map fun π => π.2 i • π.1) r :=
      hH.linear.bias_nonzero_multiple lower (mass_offset_zero hd i) (mass_offset hd i)
    have pos : 0 < r := (one_div_pos.2 (sub_pos.2 (by exact_mod_cast Fintype.one_lt_card))).trans_le lower
    (all.cond few (by linarith)).mono ((div_le_iff₀ (by linarith)).2 (by nlinarith))

/-- A table that obeys most of the rules in some direction has low degree along it. -/
theorem degreeAlong_of_obeys {g : X → Y} {h : X} (hc : (d + 2) * c = 1 / 4) (large : (d + 2) ^ 2 / Fintype.card F ≤ c)
    (most : (offsets F d).pr (fun t => predict h t g ≠ g) ≤ c) : DegreeAlong F g d h := by
  refine degreeAlong_iff.2 fun x => mem_polynomials_of_predictedBy (ε := c + c) ?_ (by linarith)
  have broken : (unif (Fin (d + 1) → F)).pr (fun t => IsOffsets t ∧ predict h t g ≠ g) ≤ c :=
    (Law.pr_mul_pr_cond _ _ _).ge.trans ((mul_le_of_le_one_left (Law.pr_nonneg _ _) (Law.pr_le_one _ _)).trans most)
  refine le_trans (Law.pr_le_add _ fun t unpredicted => ?_) (add_le_add (pr_not_isOffsets_le.trans large) broken)
  refine imp_iff_not_or.1 fun ht => ⟨ht, fun obeys => unpredicted ⟨ht, fun τ => ?_⟩⟩
  simpa only [predict, lagrangeCoeff, add_smul, add_assoc] using congrFun obeys (x + τ • h)

/-- The hypotheses on `r` make the field much larger than the degree. -/
theorem field_large (lower : 1 / (Fintype.card F - 1) ≤ r) (upper : r ≤ 1 / (2 ^ 9 * (d + 2) ^ 3)) :
    4 * (d + 2) ^ 3 ≤ Fintype.card F := by
  have pos : (0 : ℝ) < Fintype.card F - 1 := sub_pos.2 (by exact_mod_cast Fintype.one_lt_card)
  have cube : (0 : ℝ) < (d + 2) ^ 3 := by positivity
  have le := (div_le_div_iff₀ pos (by positivity)).1 (lower.trans upper)
  exact_mod_cast show (4 * (d + 2) ^ 3 : ℝ) ≤ Fintype.card F by linarith

theorem lowDegreeTest : LowDegreeTest := by
  intro F X Y _ _ _ _ _ _ _ H d r f lower upper hH passes
  -- The constants.
  obtain ⟨c, c_eq⟩ : ∃ c : ℝ, c = 1 / (4 * (d + 2)) := ⟨_, rfl⟩
  have c_pos : 0 < c := by rw [c_eq]; positivity
  have hc : (d + 2) * c = 1 / 4 := by rw [c_eq]; field_simp
  have c_le : c ≤ 1 := by linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) d) c_pos.le]
  have r_pos : 0 < r := (one_div_pos.2 (sub_pos.2 (by exact_mod_cast Fintype.one_lt_card))).trans_le lower
  have r_cube : r ≤ c ^ 3 / 8 := upper.trans_eq (by rw [c_eq]; field_simp; norm_num)
  have r_square : r ≤ c ^ 2 / 2 := by linarith [pow_le_pow_of_le_one c_pos.le c_le (show 2 ≤ 3 by omega)]
  have r_half : r ≤ 1 / 2 := by linarith [pow_le_one₀ (n := 2) c_pos.le c_le]
  have size := field_large lower upper
  have hd : d + 2 ≤ Fintype.card F := by have := Nat.le_self_pow (n := 3) (by omega) (d + 2); omega
  have large : (d + 2) ^ 2 / Fintype.card F ≤ c := by
    rw [c_eq, div_le_div_iff₀ (Nat.cast_pos.2 Fintype.card_pos) (by positivity)]
    linarith [show (4 * (d + 2) ^ 3 : ℝ) ≤ Fintype.card F by exact_mod_cast size]
  -- Discard the rules that fail often.
  let rules : Law (Rule F X d) := H.prod (offsets F d)
  let Kept (ρ : Rule F X d) : Prop := (unif X).pr (fun x => f x ≠ predict ρ.1 ρ.2 f x) ≤ r
  have few : rules.pr (¬ Kept ·) ≤ r := by
    simp only [Kept, not_le]
    refine (rules.pr_gt_le (fun _ => Law.pr_nonneg _ _) r_pos).trans ((div_le_iff₀ r_pos).2 ?_)
    exact le_of_le_of_eq passes (sq r)
  have kept (ρ : Rule F X d) : ρ ∈ (rules.cond Kept).support ↔ ρ ∈ rules.support ∧ Kept ρ :=
    Law.mem_support_cond (by linarith [rules.pr_not Kept])
  -- Repair the table by votes among the other rules.
  have start : FailsAtMost (rules.cond Kept) f r := fun ρ hρ => by
    simp only [error, sub_ne_zero]
    exact ((kept ρ).1 hρ).2
  obtain ⟨g, close, obeys⟩ :=
    start.exists_repair c_pos hc ((hH.bias_neighbor hd lower r_half few).mono (by linarith)) r_square
  have broken : rules.pr (fun ρ => predict ρ.1 ρ.2 g ≠ g) ≤ r :=
    (rules.pr_mono_support fun ρ hρ ne h => ne (obeys ρ ((kept ρ).2 ⟨hρ, h⟩))).trans few
  -- In most directions, most of the rules were kept.
  have high : H.pr (¬ DegreeAlong F g d ·) ≤ 4 * (d + 2) * r := calc
    _ ≤ H.pr fun h => c < (offsets F d).pr fun t => predict h t g ≠ g :=
      H.pr_mono fun h high => not_le.1 fun most => high (degreeAlong_of_obeys hc large most)
    _ ≤ r / c := (H.pr_gt_le (fun _ => Law.pr_nonneg _ _) c_pos).trans (div_le_div_of_nonneg_right broken c_pos.le)
    _ = _ := by rw [c_eq]; field_simp
  exact ⟨g, close, by linarith [H.pr_not (DegreeAlong F g d)]⟩

end DeterminantPCP
