import OilAndVinegar.Corollary.PolarForms
import OilAndVinegar.Corollary.Values

/-!
# The oil space is almost always the only solution (Section 8)

At most `q ^ (2 j n)` subspaces are at distance `j` from the oil space, and a form vanishes on any one of them with
probability at most `q ^ (-j (o - 1) / 4)`. The paper has 2 in place of 4: it counts a triangle of free values, where a
rectangle is counted here.
-/

noncomputable section
namespace OilAndVinegar.Corollary
open Matrix Module Submodule
open Fintype (card)

variable {F : Type} [Field F] {o n K a b j : ℕ} {type : FormType} {O O' : Submodule F (Fin n → F)}

/-- All the forms vanish on a second subspace with the dimension of `O`. -/
def HasRival (O : Submodule F (Fin n → F)) (M : Fin K → Matrix (Fin n) (Fin n) F) : Prop :=
  ∃ O', O' ≠ O ∧ finrank F O' = finrank F O ∧ ∀ u, VanishesOn (M u) O'

variable [Fintype F]

theorem one_lt_card : (1 : ℝ) < card F := Nat.one_lt_cast.2 Fintype.one_lt_card

/-- If `O'` has dimension `b + a` and shares at most `b` dimensions with the oil space, then each form has `a b` uniform
values on it. -/
theorem pr_vanishesOn_le (dimension : b + a = finrank F O') (common : finrank F ↥(O ⊓ O') ≤ b) :
    ((unifIn (vanishingForms type K O)).pr fun M => ∀ u, VanishesOn (M u) O') ≤ 1 / (card F : ℝ) ^ (K * (a * b)) := by
  -- Take a basis of `O'` whose first `b` vectors `y` span a space that contains `O ⊓ O'`.
  obtain ⟨Y, common_le, Y_le, rfl⟩ := exists_between_finrank_eq (inf_le_right : O ⊓ O' ≤ O') common (by omega)
  obtain ⟨y, independent, spans⟩ := Y.exists_linearIndependent_span_eq rfl
  obtain ⟨x, outside_Y, completes⟩ := exists_completion Y_le dimension
  have y_mem (j) : y j ∈ Y := spans.le (subset_span ⟨j, rfl⟩)
  have x_mem (i) : x i ∈ O' := completes.le (mem_sup_right (subset_span ⟨i, rfl⟩))
  -- The other `a` vectors `x` are independent of these and of the oil space together.
  have outside : IndependentModulo (O ⊔ Y) x := independentModulo_iff.2 fun c mem => by
    obtain ⟨v, hv, w, hw, sum⟩ := mem_sup.1 mem
    have sum_mem : v + w ∈ O' := sum ▸ O'.sum_mem fun i _ => O'.smul_mem _ (x_mem i)
    have v_mem : v ∈ Y := common_le ⟨hv, (O'.add_mem_iff_left (Y_le hw)).1 sum_mem⟩
    exact independentModulo_iff.1 outside_Y c (sum ▸ Y.add_mem v_mem hw)
  calc
    _ ≤ ((unifIn (vanishingForms type K O)).map fun M i => values M (x i) y).mass 0 := by
      rw [Law.mass_map]
      refine Law.pr_mono _ fun M vanishes => ?_
      ext i u j
      exact vanishes u _ (x_mem i) _ (Y_le (y_mem j))
    _ = _ := by
      rw [map_values le_sup_left outside independent fun j => mem_sup_right (y_mem j), mass_unif', Nat.card_fun,
        ← Nat.card_congr of]
      simp only [Nat.card_fun, Nat.card_fin, Nat.card_eq_fintype_card (α := F), Nat.cast_pow]
      ring

/-- For a subspace at distance `j`, take `a = ⌈j / 2⌉`. Then `K a b ≥ K j (o - 1) / 4 ≥ 3 j n`. -/
theorem AtDistance.pr_vanishesOn_le (distance : AtDistance j O O') (dimension : finrank F O = o)
    (enough : 12 * n ≤ K * (o - 1)) :
    ((unifIn (vanishingForms type K O)).pr fun M => ∀ u, VanishesOn (M u) O') ≤ 1 / (card F : ℝ) ^ (3 * j * n) := by
  obtain ⟨in_O, in_O'⟩ := distance
  obtain ⟨a, a_ge, a_le⟩ : ∃ a, j ≤ 2 * a ∧ 2 * a ≤ j + 1 := ⟨(j + 1) / 2, by omega⟩
  have exponent : 4 * (3 * j * n) ≤ 4 * (K * (a * (o - a))) := calc
    _ = j * (12 * n) := by ring
    _ ≤ 2 * a * (K * (2 * (o - a))) := Nat.mul_le_mul a_ge (enough.trans (Nat.mul_le_mul_left K (by omega)))
    _ = _ := by ring
  exact (Corollary.pr_vanishesOn_le (O' := O') (a := a) (b := o - a) (by omega) (by omega)).trans
    (one_div_pow_le_one_div_pow_of_le one_lt_card.le (by omega))

/-- The union bound over the subspaces at one distance `j ≥ 1`. -/
theorem pr_rival_atDistance_le (dimension : finrank F O = o) (enough : 12 * n ≤ K * (o - 1)) (positive : 1 ≤ j) :
    ((unifIn (vanishingForms type K O)).pr fun M => ∃ O' : {O' // AtDistance j O O'}, ∀ u, VanishesOn (M u) O'.val) ≤
      1 / (card F : ℝ) ^ n := by
  have := Fintype.ofFinite {O' // AtDistance j O O'}
  have count : (card {O' // AtDistance j O O'} : ℝ) ≤ (card F : ℝ) ^ (2 * j * n) := by
    rw [← Nat.card_eq_fintype_card]
    exact_mod_cast card_atDistance_le j O
  calc
    _ ≤ card {O' // AtDistance j O O'} * (1 / (card F : ℝ) ^ (3 * j * n)) :=
      Law.pr_exists_le_card_mul_const _ fun O' => O'.2.pr_vanishesOn_le dimension enough
    _ ≤ (card F : ℝ) ^ (2 * j * n) * (1 / (card F : ℝ) ^ (3 * j * n)) := by gcongr
    _ = 1 / (card F : ℝ) ^ (j * n) := by
      field_simp
      ring
    _ ≤ _ := one_div_pow_le_one_div_pow_of_le one_lt_card.le (Nat.le_mul_of_pos_left n positive)

/-- **The oil space has no rival,** except with exponentially small probability. -/
theorem pr_hasRival_le (dimension : finrank F O = o) (enough : 12 * n ≤ K * (o - 1)) :
    (unifIn (vanishingForms type K O)).pr (HasRival O) ≤ o / (card F : ℝ) ^ n := calc
  _ ≤ (unifIn (vanishingForms type K O)).pr fun M =>
      ∃ j ∈ Finset.Icc 1 o, ∃ O' : {O' // AtDistance j O O'}, ∀ u, VanishesOn (M u) O'.val := by
    refine Law.pr_mono _ fun M ⟨O', ne, same, vanishes⟩ => ?_
    obtain ⟨j, range, distance⟩ := exists_atDistance ne same
    exact ⟨j, dimension ▸ range, ⟨O', distance⟩, vanishes⟩
  _ ≤ (Finset.Icc 1 o).card * (1 / (card F : ℝ) ^ n) :=
    Law.pr_exists_mem_le_card_mul _ _ fun j range => pr_rival_atDistance_le dimension enough (Finset.mem_Icc.1 range).1
  _ = _ := by simp [div_eq_mul_inv]

/-- When a solver succeeds on the polar forms of a key, it has almost always found the oil space. -/
theorem solver_finds_oilSpace (le : o ≤ n) (enough : 12 * n ≤ o * (o - 1))
    (solver : (Fin o → Matrix (Fin n) (Fin n) F) → Fin o → Fin n → F) :
    1 - failureRate F (polarType F) solver ≤ (findRate fun P => solver (polarForms P)) + o / (card F : ℝ) ^ n := by
  have rivals_rare : ((randomKey F o n).pr fun key => HasRival key.1 (polarForms key.2)) ≤ o / (card F : ℝ) ^ n := by
    rw [pr_polarForms]
    exact Law.ex_le_const_support _ fun O hO => pr_hasRival_le ((mem_support_randomSubspace le).1 hO) enough
  have success : 1 - failureRate F (polarType F) solver =
      (randomKey F o n).pr fun key => IsSolution (polarForms key.2) (solver (polarForms key.2)) := by
    rw [failureRate, Law.pr_not, sub_sub_cancel, pr_polarForms fun _ M => IsSolution M (solver M), randomForms_eq,
      Law.pr_bind]
  -- A solution spans the oil space or a rival.
  rw [success, findRate]
  refine le_trans (Law.pr_mono_support _ ?_) ((Law.pr_or_le ..).trans (add_le_add le_rfl rivals_rare))
  rintro ⟨O, P⟩ possible ⟨independent, vanishes⟩
  refine or_iff_not_imp_left.2 fun ne => ⟨_, ne, ?_, vanishes⟩
  rw [finrank_span_eq_card independent, Fintype.card_fin, (of_mem_support_randomKey le possible).1]

end OilAndVinegar.Corollary
