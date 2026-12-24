import QuantumMerkle.Statements
import QuantumMerkle.Parameters
import QuantumMerkle.Tree.Entries
import Shared.LinearAlgebra.Estimates

/-! # Every list has about `m` elements (Lemma 5.1)

Given the two lists below a node, each pair of their elements meets the target with probability `1 / m`. Two pairs do so
independently, because one of them has an entry that the other lacks. The two lists come from independent halves of the
table, so the first two moments follow by induction on the height. -/

noncomputable section
namespace QuantumMerkle
open Finset

namespace Setup
variable {ℓ h : ℕ} (S : Setup ℓ)

/-- The length of a list divided by `m`: the paper's `ζ`. -/
def density (s : Targets S.Label h) (F : S.Table h) : ℝ := #(S.list F s) / 2 ^ ℓ

theorem density_leaf (F : S.Table 0) : S.density .leaf F = 1 := by simp [density, list_leaf, S.card_label]

/-! ## One merge -/

section Merge
variable (a : S.Label) (child : Bool → Targets S.Label h)

/-- All pairs of elements of the two lists below a node. -/
def allPairs (F : S.Table (h + 1)) : Finset (S.Tuple (h + 1)) :=
  {z | ∀ side, z ∘ leafOf side ∈ S.list (S.below side F) (child side)}

theorem card_allPairs (F : S.Table (h + 1)) : (#(S.allPairs child F) : ℝ) =
    (2 ^ ℓ) ^ 2 * (S.density (child false) (S.below false F) * S.density (child true) (S.below true F)) := by
  rw [card_equiv (t := S.list (S.below false F) (child false) ×ˢ S.list (S.below true F) (child true)) (halves false)
    fun z => by simp [allPairs], card_product, density, density]
  push_cast
  field_simp

theorem mem_list_iff_mem_allPairs {F : S.Table (h + 1)} {z : S.Tuple (h + 1)} :
    z ∈ S.list F (.node a child) ↔ S.halfLabel F z false + S.halfLabel F z true = a ∧ z ∈ S.allPairs child F := by
  simp only [mem_list_node, allPairs, mem_filter, mem_univ, true_and]

variable (lt : h < depth ℓ)

theorem allPairs_redraw (F : S.Table (h + 1)) (p : S.Position (h + 1)) (σ : Entry ℓ) (f : S.Affine h) :
    S.allPairs child (Function.update F p (S.redraw lt σ f)) = S.allPairs child (Function.update F p σ) := by
  obtain ⟨i, x⟩ := p
  obtain ⟨side, j, rfl⟩ := exists_eq_leafOf i
  ext z
  simp only [allPairs, mem_filter, Bool.forall_bool' side, below_update, below_not_update, list_update_redraw]

/-- A pair meets the target with probability `1 / m`, independently of any event that ignores the function `f_h` of one of
its entries. -/
theorem pr_meets_and (z : S.Tuple (h + 1)) (i : Fin (2 ^ (h + 1))) {E : S.Table (h + 1) → Prop}
    (ignores : ∀ F σ f, E (Function.update F (i, z i) (S.redraw lt σ f)) ↔ E (Function.update F (i, z i) σ)) :
    ((unif (S.Table (h + 1))).pr fun F => S.halfLabel F z false + S.halfLabel F z true = a ∧ E F) =
      (unif (S.Table (h + 1))).pr E / 2 ^ ℓ := by
  classical
  obtain ⟨side, j, rfl⟩ := exists_eq_leafOf i
  rw [unif_pi, Law.pr_pi_update _ (leafOf side j, z (leafOf side j)),
    Law.pr_pi_update _ (leafOf side j, z (leafOf side j)) E, ← Law.ex_div_const]
  refine Law.ex_congr _ fun F => ?_
  obtain ⟨c, labels⟩ : ∃ c, ∀ σ, S.halfLabel (Function.update F (leafOf side j, z (leafOf side j)) σ) z false +
      S.halfLabel (Function.update F (leafOf side j, z (leafOf side j)) σ) z true = S.affine σ (z ∘ leafOf side) + c := by
    refine ⟨S.labelWithout (S.below side F) j (z ∘ leafOf side) + S.halfLabel F z (!side), fun σ => ?_⟩
    rw [S.halfLabel_add _ _ side, ← add_assoc, ← label_update]
    simp only [halfLabel, below_update, below_not_update, Function.comp_apply]
  rw [Law.pr_eq, Law.pr_eq, S.ex_redraw lt, ← Law.ex_div_const]
  refine Law.ex_congr _ fun σ => ?_
  simp only [labels, ignores, affine_redraw]
  by_cases holds : E (Function.update F (leafOf side j, z (leafOf side j)) σ)
  · simp only [holds, and_true, ite_true]
    rw [← Law.pr_eq, pr_eq_of_unif (S.law_eval_add _ c), S.card_label, Nat.cast_pow, Nat.cast_ofNat]
  · simp [holds]

private theorem ex_card {Ω ι : Type} [Fintype ι] [DecidableEq ι] (μ : Law Ω) (L : Ω → Finset ι) :
    (μ.ex fun ω => (#(L ω) : ℝ)) = ∑ z, μ.pr fun ω => z ∈ L ω := by
  simp [← Law.ex_card_filter]

private theorem ex_card_sq {Ω ι : Type} [Fintype ι] [DecidableEq ι] (μ : Law Ω) (L : Ω → Finset ι) :
    (μ.ex fun ω => (#(L ω) : ℝ) ^ 2) = ∑ z, ∑ z', μ.pr fun ω => z ∈ L ω ∧ z' ∈ L ω := by
  simpa [sq, Fintype.sum_prod_type] using ex_card μ fun ω => L ω ×ˢ L ω

include lt

theorem ex_density_node : (unif (S.Table (h + 1))).ex (S.density (.node a child)) =
    (unif (S.Table h)).ex (S.density (child false)) * (unif (S.Table h)).ex (S.density (child true)) := by
  have each (z) : ((unif (S.Table (h + 1))).pr fun F => z ∈ S.list F (.node a child)) =
      ((unif (S.Table (h + 1))).pr fun F => z ∈ S.allPairs child F) / 2 ^ ℓ := by
    simp only [mem_list_iff_mem_allPairs]
    exact S.pr_meets_and a lt z 0 fun _ _ _ => by rw [allPairs_redraw]
  refine (Law.ex_div_const _ _ _).trans ?_
  rw [ex_card, sum_congr rfl fun z _ => each z, ← sum_div, ← ex_card]
  simp only [card_allPairs, Law.ex_const_mul, ex_below_mul_below]
  field_simp

theorem ex_density_node_sq_le : ((unif (S.Table (h + 1))).ex fun F => S.density (.node a child) F ^ 2) ≤
    ((unif (S.Table h)).ex fun F => S.density (child false) F ^ 2) *
      ((unif (S.Table h)).ex fun F => S.density (child true) F ^ 2) +
    (unif (S.Table (h + 1))).ex (S.density (.node a child)) / 2 ^ ℓ := by
  have each (z z') : ((unif (S.Table (h + 1))).pr fun F => z ∈ S.list F (.node a child) ∧ z' ∈ S.list F (.node a child)) ≤
      ((unif (S.Table (h + 1))).pr fun F => z ∈ S.allPairs child F ∧ z' ∈ S.allPairs child F) / 2 ^ ℓ / 2 ^ ℓ +
        if z = z' then (unif (S.Table (h + 1))).pr fun F => z ∈ S.list F (.node a child) else 0 := by
    split_ifs with same
    · simp only [← same, and_self]
      exact le_add_of_nonneg_left (div_nonneg (div_nonneg (Law.pr_nonneg _ _) (by positivity)) (by positivity))
    obtain ⟨i, differ⟩ := Function.ne_iff.1 same
    have lacks (F σ side) : S.halfLabel (Function.update F (i, z i) σ) z' side = S.halfLabel F z' side :=
      congrArg S.label <| funext fun j => congrArg (Prod.mk _) <| Function.update_of_ne (by grind) ..
    rw [add_zero, ← S.pr_meets_and a lt z' 0 fun _ _ _ => by rw [allPairs_redraw],
      ← S.pr_meets_and a lt z i fun _ _ _ => by simp only [allPairs_redraw, lacks]]
    exact Law.pr_mono _ fun F => by simp +contextual only [mem_list_iff_mem_allPairs, and_self, implies_true]
  have total := sum_le_sum (s := univ) fun z _ => sum_le_sum (s := univ) fun z' _ => each z z'
  simp only [sum_add_distrib, sum_ite_eq, mem_univ, ite_true, ← sum_div, ← ex_card_sq, ← ex_card, card_allPairs, mul_pow,
    Law.ex_const_mul] at total
  rw [S.ex_below_mul_below (S.density _ · ^ 2) (S.density _ · ^ 2)] at total
  rw [show S.density (.node a child) = fun F => (#(S.list F (.node a child)) : ℝ) / 2 ^ ℓ from rfl]
  simp only [div_pow, Law.ex_div_const]
  rw [div_le_iff₀ (by positivity)]
  exact total.trans_eq (by field_simp)

end Merge

/-! ## The whole tree -/

theorem ex_density (le : h ≤ depth ℓ) (s : Targets S.Label h) : (unif (S.Table h)).ex (S.density s) = 1 := by
  induction s with
  | leaf => rw [funext S.density_leaf, Law.ex_const]
  | node a child ih => rw [S.ex_density_node a child le, ih _ (by omega), ih _ (by omega), mul_one]

theorem ex_density_sq_le (le : h ≤ depth ℓ) (s : Targets S.Label h) :
    ((unif (S.Table h)).ex fun F => S.density s F ^ 2) ≤ (1 + 1 / 2 ^ ℓ) ^ (2 ^ h - 1) := by
  induction s with
  | leaf => simp [density_leaf]
  | @node h a child ih =>
    have pos : (0 : ℝ) < 1 / 2 ^ ℓ := by positivity
    have one : (1 : ℝ) ≤ (1 + 1 / 2 ^ ℓ) ^ (2 ^ h - 1) := one_le_pow₀ (by linarith)
    have children := mul_le_mul (ih false (by omega)) (ih true (by omega)) (Law.ex_nonneg _ _ fun _ => sq_nonneg _)
      (by linarith)
    have last := mul_le_mul_of_nonneg_right (one_le_mul_of_one_le_of_one_le one one) pos.le
    have := Nat.two_pow_pos h
    refine (S.ex_density_node_sq_le a child le).trans ?_
    rw [S.ex_density le, show 2 ^ (h + 1) - 1 = (2 ^ h - 1) + (2 ^ h - 1) + 1 by omega, pow_succ, pow_add]
    linarith

theorem variance_density_le (large : 12 ≤ ℓ) (le : h ≤ depth ℓ) (s : Targets S.Label h) :
    (unif (S.Table h)).variance (S.density s) ≤ leaves ℓ / 2 ^ ℓ := by
  have second := S.ex_density_sq_le le s
  have few : (leaves ℓ : ℝ) ^ 2 ≤ 2 ^ ℓ := by exact_mod_cast leaves_sq_le large
  have nodes : ((2 ^ h - 1 : ℕ) : ℝ) + 1 ≤ leaves ℓ := by
    exact_mod_cast (Nat.sub_add_cancel (Nat.two_pow_pos h)).trans_le (Nat.pow_le_pow_right two_pos le)
  have pos : (0 : ℝ) < 2 ^ ℓ := by positivity
  rw [Law.variance_eq, S.ex_density le, one_pow, sub_le_iff_le_add']
  refine second.trans ?_
  clear second
  generalize (2 : ℝ) ^ ℓ = m, (leaves ℓ : ℝ) = k, 2 ^ h - 1 = n at *
  have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have room : n < m := by nlinarith
  calc (1 + 1 / m) ^ n ≤ Real.exp (n / m) :=
        mul_one_div (n : ℝ) m ▸ Real.one_add_pow_le_exp_mul (neg_one_lt_zero.le.trans (by positivity)) n
    _ ≤ 1 / (1 - n / m) := Real.exp_bound_div_one_sub_of_interval (by positivity) ((div_lt_one pos).2 room)
    _ ≤ 1 + k / m := by
      rw [one_sub_div pos.ne', one_div_div, one_add_div pos.ne', div_le_div_iff₀ (sub_pos.2 room) pos]
      nlinarith

end Setup

/-- **Lemma 5.1.** -/
theorem many_solutions : ManySolutions := fun _ large S _ le s => ⟨S.ex_density le s, S.variance_density_le large le s⟩

end QuantumMerkle
