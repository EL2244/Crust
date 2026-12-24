import SumOfPermutations.Real.Placements

/-!
# The influence of one vertex (Lemma 10.3)

Forbidding a vertex `v` matters only if some hidden input held it, which is rare. That input then moves to another edge,
which frees one vertex and forbids two, for a smaller set of inputs. So the effects die out geometrically.
-/

noncomputable section
namespace SumOfPermutations.Placement
open Finset
variable {Γ : Graph} {P : Params Γ} {U : Finset Γ.V} {R : Finset (Γ.X × Γ.Z)} {p : Γ.X × Γ.Z} {v : Γ.V}
  {Φ : Finset Γ.V → ℝ} {b : Γ.V → ℝ} {c : ℝ}

/-- Adding any vertex `v` to any small set `U` changes `Φ[U, R]` by at most `b v`. -/
def Influence (P : Params Γ) (R : Finset (Γ.X × Γ.Z)) (Φ : Finset Γ.V → ℝ) (b : Γ.V → ℝ) : Prop :=
  ∀ (U : Finset Γ.V) v, U.card + 2 * R.card < 2 * P.q → |mean (insert v U) R Φ - mean U R Φ| ≤ b v

/-- Adding an edge is adding two vertices. -/
theorem Influence.edge (h : Influence P R Φ b) (few : U.card + 2 * R.card + 2 ≤ 2 * P.q) (v : Γ.V) (z : Γ.Z) :
    |mean (Γ.edge v z ∪ U) R Φ - mean U R Φ| ≤ b (Γ.mate v z) + b v := by
  have := card_insert_le v U
  rw [edge_union]
  exact (abs_sub_le _ _ _).trans (add_le_add (h (insert v U) _ (by omega)) (h U v (by omega)))

/-- Adding an input is adding a random edge. -/
theorem Influence.input (h : Influence P (R.erase p) Φ b) (hp : p ∈ R) (few : U.card + 2 * R.card ≤ 2 * P.q) :
    |mean U R Φ - mean U (R.erase p) Φ| ≤ (uniform U R).ex fun f => b (Γ.mate (f p) p.2) + b (f p) := by
  have := card_erase_add_one hp
  rw [mean, ex_eq_ex_mean (room_pos few) hp fun _ => Φ, ← (uniform U R).ex_const (mean U (R.erase p) Φ)]
  exact Law.abs_ex_sub_le _ fun f => h.edge (by omega) _ _

/-- The recursion (10.5). -/
theorem mean_insert_sub (pos : 0 < room U R) (hv : v ∉ U) (Φ : Finset Γ.V → ℝ) :
    mean (insert v U) R Φ - mean U R Φ = mean U R (fun C => Φ (insert v C) - Φ C) +
      ∑ p ∈ R, hit U R p v * (mean (insert v U) R Φ - mean (Γ.edge v p.2 ∪ U) (R.erase p) Φ) := by
  have split : mean U R (fun C => Φ (insert v C) - Φ C) =
      mean U R (fun C => outside v C * Φ (insert v C)) + mean U R (fun C => (1 - outside v C) * Φ C) - mean U R Φ := by
    simp only [mean, ← Law.ex_add, ← Law.ex_sub]
    refine Law.ex_congr _ fun f => ?_
    by_cases h : v ∈ covered U R f <;> simp [outside, h]
  rw [split, mean_outside_mul pos, mean_covers_mul pos hv, mean_outside pos hv]
  simp only [mul_sub, sum_sub_distrib, ← sum_mul]
  ring

/-- The step of the induction, where `B` bounds the effect of adding an input. -/
theorem influence_step {B : ℝ} (ih : ∀ p ∈ R, Influence P (R.erase p) Φ b) (few : U.card + 2 * R.card < 2 * P.q) (hv : v ∉ U)
    (input : ∀ p ∈ R, |mean (insert v U) R Φ - mean (insert v U) (R.erase p) Φ| ≤ B) :
    |mean (insert v U) R Φ - mean U R Φ| ≤
      |mean U R fun C => Φ (insert v C) - Φ C| + ∑ p ∈ R, hit U R p v * (B + b (Γ.mate v p.2)) := by
  rw [mean_insert_sub (room_pos few.le) hv]
  refine (abs_add_le _ _).trans (add_le_add le_rfl ((abs_sum_le_sum_abs _ _).trans (sum_le_sum fun p hp => ?_)))
  have := card_erase_add_one hp
  have := card_insert_le v U
  rw [abs_mul, abs_of_nonneg (hit_nonneg p v), edge_union]
  refine mul_le_mul_of_nonneg_left ((abs_sub_le _ _ _).trans (add_le_add (input p hp) ?_)) (hit_nonneg p v)
  rw [abs_sub_comm]
  exact ih p hp _ _ (by omega)

/-! ## Functions that no vertex changes much -/

/-- Adding a vertex to a small set changes `Φ` by at most `c`. -/
def Smooth (P : Params Γ) (Φ : Finset Γ.V → ℝ) (c : ℝ) : Prop :=
  ∀ u (C : Finset Γ.V), C.card < 2 * P.q → |Φ (insert u C) - Φ C| ≤ c

theorem Smooth.nonneg (h : Smooth P Φ c) : 0 ≤ c :=
  (abs_nonneg _).trans (h default ∅ (Nat.mul_pos two_pos P.q_pos))

/-- **Lemma 10.3(a),** for real functions. -/
theorem Smooth.influence (h : Smooth P Φ c) (R : Finset (Γ.X × Γ.Z)) : Influence P R Φ fun _ => 1.03 * c := by
  induction R using Finset.strongInduction with
  | H R ih =>
    intro U v few
    have nonneg := h.nonneg
    by_cases hv : v ∈ U
    · rw [insert_eq_of_mem hv, sub_self, abs_zero]
      positivity
    have ih (p) (hp : p ∈ R) := ih _ (erase_ssubset hp)
    have := card_insert_le v U
    have step := influence_step ih few hv fun p hp => ((ih p hp).input hp (by omega)).trans_eq (Law.ex_const _ _)
    have direct : |mean U R fun C => Φ (insert v C) - Φ C| ≤ c :=
      Law.abs_ex_le_const _ fun f => h _ _ ((card_covered_le U R f).trans_lt few)
    have rare : ∑ p ∈ R, hit U R p v ≤ 1 / 125 := by linarith [sum_hit_le few.le v, P.σ_le]
    rw [← sum_mul] at step
    linarith [mul_le_mul_of_nonneg_right rare nonneg]

theorem Smooth.input (h : Smooth P Φ c) (few : U.card + 2 * R.card ≤ 2 * P.q) (p : Γ.X × Γ.Z) :
    |mean U R Φ - mean U (R.erase p) Φ| ≤ 2.06 * c := by
  by_cases hp : p ∈ R
  · linarith [((h.influence _).input hp few).trans_eq (Law.ex_const _ _)]
  · rw [erase_eq_of_notMem hp, sub_self, abs_zero]
    linarith [h.nonneg]

/-! ## The probability that a given vertex is free -/

def η (P : Params Γ) : ℝ := 1.1 * P.μ / Γ.L

theorem η_ge (P : Params Γ) : 2 * (1.016 / Γ.L) ≤ η P := by
  have : (2 : ℝ) ≤ P.μ := by exact_mod_cast P.μ_ge
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right (by linarith) Γ.L_pos.le

theorem η_nonneg (P : Params Γ) : 0 ≤ η P := div_nonneg (by positivity) Γ.L_pos.le

/-- Each color occurs at most `μ` times in `R`. -/
def FewAlike (P : Params Γ) (R : Finset (Γ.X × Γ.Z)) : Prop := ∀ z, (R.filter (·.2 = z)).card ≤ P.μ

theorem FewAlike.erase (h : FewAlike P R) (p : Γ.X × Γ.Z) : FewAlike P (R.erase p) :=
  fun z => (card_le_card (filter_subset_filter _ (erase_subset p R))).trans (h z)

/-- At most `μ` inputs could hold both `v` and `y`. -/
theorem FewAlike.sum_hit_both_le (h : FewAlike P R) (few : U.card + 2 * R.card ≤ 2 * P.q) (v y : Γ.V) :
    ∑ p ∈ R, hit U R p v * (if Γ.mate v p.2 = y then 1 else 0) ≤ P.μ * (1.016 / Γ.L) := by
  have count : (R.filter fun p => Γ.mate v p.2 = y).card ≤ P.μ := by
    by_cases adjacent : ∃ z, Γ.mate v z = y
    · obtain ⟨z, rfl⟩ := adjacent
      simpa only [(Γ.mate_injective v).eq_iff] using h z
    · simp [not_exists.1 adjacent]
  have := Γ.L_pos
  simp only [mul_ite, mul_one, mul_zero, ← sum_filter]
  refine (sum_le_sum fun p hp => hit_le few (mem_filter.1 hp).1 v).trans ?_
  rw [sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 count) (by positivity)

theorem Influence.input_outside {y : Γ.V} (h : Influence P (R.erase p) (outside y) fun v => η P + if v = y then 1 else 0)
    (few : U.card + 2 * R.card ≤ 2 * P.q) : |mean U R (outside y) - mean U (R.erase p) (outside y)| ≤ 3 * η P := by
  have nonneg := η_nonneg P
  by_cases hp : p ∈ R
  · calc _ ≤ (uniform U R).ex fun f => 2 * η P + if y ∈ Γ.edge (f p) p.2 then 1 else 0 :=
          (h.input hp few).trans (Law.ex_mono _ fun f => by
            have := Γ.mate_ne (f p) p.2
            simp only [Graph.mem_edge]
            grind)
      _ = 2 * η P + hit U R p y := by rw [Law.ex_add, Law.ex_const, hit, Law.pr_eq]
      _ ≤ 3 * η P := by linarith [hit_le few hp y, η_ge P]
  · rw [erase_eq_of_notMem hp, sub_self, abs_zero]
    linarith

/-- **Lemma 10.3(b).** Forbidding a vertex other than `y` changes the probability that `y` is free by at most `η`. -/
theorem FewAlike.influence (h : FewAlike P R) (y : Γ.V) :
    Influence P R (outside y) fun v => η P + if v = y then 1 else 0 := by
  induction R using Finset.strongInduction with
  | H R ih =>
    intro U v few
    have nonneg := η_nonneg P
    by_cases same : v = y
    · have unit (U : Finset Γ.V) : 0 ≤ mean U R (outside y) ∧ mean U R (outside y) ≤ 1 :=
        ⟨Law.ex_nonneg _ _ fun _ => outside_nonneg _ _, Law.ex_le_const _ fun _ => outside_le_one _ _⟩
      simp only [ite_eq_left same, abs_le]
      constructor <;> linarith [(unit U).1, (unit U).2, (unit (insert v U)).1, (unit (insert v U)).2]
    simp only [ite_eq_right same, add_zero]
    by_cases hv : v ∈ U
    · rwa [insert_eq_of_mem hv, sub_self, abs_zero]
    have ih (p) (hp : p ∈ R) := ih _ (erase_ssubset hp) (h.erase p)
    have := card_insert_le v U
    have step := influence_step ih few hv fun p hp => (ih p hp).input_outside (by omega)
    have direct : (mean U R fun C => outside y (insert v C) - outside y C) = 0 := by simp [mean, outside, Ne.symm same]
    have rare : ∑ p ∈ R, hit U R p v ≤ 1 / 125 := by linarith [sum_hit_le few.le v, P.σ_le]
    have both : P.μ * (1.016 / Γ.L) = 1.016 / 1.1 * η P := by rw [η]; ring
    simp only [direct, abs_zero, mul_add, sum_add_distrib, ← sum_mul] at step
    linarith [mul_le_mul_of_nonneg_right rare nonneg, h.sum_hit_both_le few.le v y]

/-- The two ends of an edge are free almost independently, and one input more or less hardly matters. -/
theorem FewAlike.mean_vacant_near (h : FewAlike P R) (few : U.card + 2 * R.card < 2 * P.q) (p : Γ.X × Γ.Z)
    (v : Γ.V) (z : Γ.Z) :
    |mean U (R.erase p) (vacant v z) - mean U R (outside v) * mean U R (outside (Γ.mate v z))| ≤
      7.2 * η P * (mean U R (outside v) * mean U R (outside (Γ.mate v z))) := by
  by_cases hv : v ∈ U
  · simp [mean, vacant, outside_covered hv]
  by_cases hu : Γ.mate v z ∈ U
  · simp [mean, vacant, outside_covered hu]
  have fewer : U.card + 2 * (R.erase p).card < 2 * P.q := by have := card_le_card (erase_subset p R); omega
  have unit (U R y) : |mean U R (outside (Γ := Γ) y)| ≤ 1 :=
    Law.abs_ex_le_const _ fun _ => (abs_of_nonneg (outside_nonneg _ _)).trans_le (outside_le_one _ _)
  have likely {y} (hy : y ∉ U) : 0.992 ≤ mean U R (outside y) := by
    linarith [mean_outside (room_pos few.le) hy, sum_hit_le few.le y, P.σ_le]
  have drop (y) := (abs_sub_comm _ _).trans_le (((h.erase p).influence y).input_outside few.le)
  have forbid := (h.erase p).influence (Γ.mate v z) U v fewer
  simp only [ite_eq_right (Γ.mate_ne v z).symm, add_zero] at forbid
  have first := mul_le_mul (unit (insert v U) (R.erase p) (Γ.mate v z)) (drop v) (abs_nonneg _) zero_le_one
  have second := mul_le_mul (unit U R v) ((abs_sub_le _ _ _).trans (add_le_add forbid (drop _))) (abs_nonneg _) zero_le_one
  have large := mul_le_mul_of_nonneg_left
    (mul_le_mul (likely hv) (likely hu) (by norm_num) (by linarith [likely hv])) (η_nonneg P)
  rw [← abs_mul, abs_le] at first second
  rw [vacant_eq_insert, mean_outside_mul (room_pos fewer.le), abs_le]
  constructor <;> linarith [first.1, first.2, second.1, second.2, η_nonneg P]

end SumOfPermutations.Placement
