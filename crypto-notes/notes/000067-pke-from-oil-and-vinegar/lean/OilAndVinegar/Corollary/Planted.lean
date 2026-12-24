import OilAndVinegar.Corollary.Uniqueness
import Shared.LinearAlgebra.Growth
import Shared.LinearAlgebra.GrowthTactic

/-!
# Recovering the planted subspace (Section 1)

With `⌈n / log n⌉` forms, too, the planted subspace almost never has a rival. So if it is hard to recover, then it is
hard to find any subspace of its dimension on which the forms vanish.
-/

noncomputable section
namespace OilAndVinegar.Corollary
open Complexity Filter Module Shared Submodule
open Fintype (card)

variable {F : Type} [Field F] [Fintype F] {type : FormType} {o n K : ℕ} {r b c p : ℝ}

theorem plantedForms_eq : plantedForms F type o n K =
    (randomSubspace F o n).bind fun O => (unifIn (vanishingForms type K O)).map fun M => (O, M) := rfl

/-- When a solver succeeds, it has almost always found the planted subspace. -/
theorem solver_finds_plantedSpace (le : o ≤ n) (enough : 12 * n ≤ K * (o - 1))
    (solver : (Fin K → Matrix (Fin n) (Fin n) F) → Fin o → Fin n → F) :
    1 - failureRate F type solver ≤
      ((plantedForms F type o n K).pr fun planted => span F (Set.range (solver planted.2)) = planted.1) +
        o / (card F : ℝ) ^ n := by
  rw [failureRate, Law.pr_not, sub_sub_cancel, randomForms_eq, plantedForms_eq, Law.pr_bind, Law.pr_bind,
    ← (randomSubspace F o n).ex_const (o / (card F : ℝ) ^ n), ← Law.ex_add]
  refine Law.ex_mono_support _ fun O possible => ?_
  have dimension := (mem_support_randomSubspace le).1 possible
  -- A solution spans the planted subspace or a rival.
  refine le_trans (Law.pr_le_add _ ?_) (add_le_add le_rfl (pr_hasRival_le dimension enough))
  rintro M ⟨independent, vanishes⟩
  refine or_iff_not_imp_left.2 fun ne => ⟨_, ne, ?_, vanishes⟩
  rw [finrank_span_eq_card independent, Fintype.card_fin, dimension]

/-- The ratio that gives a subspace of dimension `⌈n / r⌉`. -/
def plantedRatio (r : ℝ) (n : ℕ) : ℝ := n / ⌈n / r⌉₊

theorem oilDimension_plantedRatio (positive : 0 < n) : oilDimension (plantedRatio r n) n = ⌈n / r⌉₊ := by
  rw [oilDimension, plantedRatio, div_div_cancel₀ (Nat.cast_pos.2 positive).ne', Nat.floor_natCast]

/-- These parameters are in the range of Theorem 1.1. -/
theorem inRange_planted (hr : 2 < r) (hb : 1 < b) (hc : 0 < c) :
    InRange (1 / 2) c (plantedRatio r) fun n => ⌈n / Real.logb b n⌉₊ := by
  have positive : 0 < r := by linarith
  have log_pos := Real.log_pos hb
  have few_forms : ∀ᶠ n : ℕ in atTop, ⌈n / Real.logb b n⌉₊ ≤ n := by
    simp only [Real.logb]
    growth
  have many_forms : ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ (1 / 2 : ℝ) ≤ ⌈n / Real.logb b n⌉₊ := by
    simp only [Real.logb]
    growth
  have above : ∀ᶠ n : ℕ in atTop, 2 < plantedRatio r n := by
    simp only [plantedRatio]
    growth
  have below : ∀ᶠ n : ℕ in atTop, plantedRatio r n ≤ (n : ℝ) ^ c := by
    simp only [plantedRatio]
    growth
  exact ⟨PolyBounded.id.of_eventually_le few_forms, above.and (below.and many_forms)⟩

/-- **If the planted subspace is hard to recover, then so is any solution.** -/
theorem searchSometimesFails_planted [Bits F] (hr : 2 < r) (hb : 1 < b) (hc : 0 < c) (hp : p < 1)
    (h : PlantedSpaceIsHidden F type (fun n => ⌈n / r⌉₊) (fun n => ⌈n / Real.logb b n⌉₊) p) :
    SearchSometimesFails F type c (plantedRatio r) fun n => ⌈n / Real.logb b n⌉₊ := by
  intro C
  have positive : 0 < r := by linarith
  have log_pos := Real.log_pos hb
  have q := one_lt_card (F := F)
  have gap := sub_pos.2 hp
  have le : ∀ᶠ n : ℕ in atTop, ⌈n / r⌉₊ ≤ n := by growth
  have enough : ∀ᶠ n : ℕ in atTop, 12 * n ≤ ⌈n / Real.logb b n⌉₊ * (⌈n / r⌉₊ - 1) := by
    simp only [Real.logb]
    growth
  have errors : ∀ᶠ n : ℕ in atTop, (card F : ℝ) ^ (-(n : ℝ) ^ (1 + c)) + ⌈n / r⌉₊ / (card F : ℝ) ^ n < 1 - p := by
    generalize (card F : ℝ) = q at *
    generalize 1 - p = δ at *
    growth
  filter_upwards [h C, le, enough, errors, eventually_gt_atTop 0] with n hidden le enough errors n_pos
  suffices ∀ o, o = ⌈n / r⌉₊ →
      ∀ solver : _ → Fin o → Fin n → F, HasCirc solver (n ^ C) → _ < failureRate F type solver from
    this _ (oilDimension_plantedRatio n_pos)
  rintro _ rfl solver circuit
  linarith only [errors, hidden solver circuit, solver_finds_plantedSpace (type := type) le enough solver]

end OilAndVinegar.Corollary
