import Garbling.Common.Guessing
import Garbling.Common.RandomTable
import Garbling.Separation.Strings

/-!
# Collision-free tables

An implementation has to be correct at every security parameter, so here collisions are excluded for all shapes, however
small. At least half of the tables have none.
-/

noncomputable section
namespace Garbling.Separation
open Cryptography MeasureTheory Classical
open scoped ENNReal

theorem large_zero (τ : Shape) : τ.Large 0 := by simp [Shape.Large]

/-! ## One more garbling -/

/-- `G` is the garbling of some circuit of shape `τ`. -/
def Taken (H : Table) (τ : Shape) (G : Word (4 * τ.u)) : Prop :=
  ∃ z : LabeledCircuit, z.shape = τ ∧ H (.garble z) = .word G

theorem pr_taken_le (H : Table) (τ : Shape) : (unif _).pr (Taken H τ) ≤ 1 / 2 ^ τ.u := calc
  _ ≤ (unif (Word (4 * τ.u))).pr fun G => ∃ z ∈ circuitsOf τ, H (.garble z) = .word G :=
    Law.pr_mono _ fun _ ⟨z, shape, h⟩ => ⟨z, mem_circuitsOf.2 shape, h⟩
  _ ≤ 2 ^ τ.u * (1 / 2 ^ (τ.u + τ.u)) := pr_exists_circuit_le _ (by positivity) fun _ _ =>
    pr_word_le (by omega) fun _ _ a b => word_inj.1 (a.symm.trans b)
  _ = _ := by rw [pow_add]; field_simp

/-- A garbling that is not taken creates no collision. -/
theorem collisionFree_update {H : Table} {z : LabeledCircuit} {G} (free : CollisionFree 0 H)
    (new : ¬Taken H z.shape G) : CollisionFree 0 (Function.update H (.garble z) (.word G)) := by
  intro a b large shape
  by_cases ha : a = z <;> by_cases hb : b = z <;>
    simp only [Function.update_apply, Query.garble.injEq, ha, hb, ite_true, ite_false]
  · simp
  · exact fun same _ => (new ⟨b, ha ▸ shape.symm, same.symm⟩).elim
  · exact fun same _ => (new ⟨a, hb ▸ shape, same⟩).elim
  · exact free a b large shape

/-! ## The whole table -/

/-- Two circuits of shape `τ` have the same garbling. -/
def Collides (τ : Shape) (H : Table) : Prop :=
  ∃ z ∈ circuitsOf τ, ∃ z' ∈ circuitsOf τ, z ≠ z' ∧ H (.garble z) = H (.garble z') ∧ H (.garble z') ≠ .error

theorem collisionFree_iff {H : Table} : CollisionFree 0 H ↔ ∀ τ, ¬Collides τ H := by
  simp only [CollisionFree, Collides, mem_circuitsOf, large_zero]
  exact ⟨by grind, fun none z z' _ shape same answered =>
    by_contra fun ne => none z.shape ⟨z, rfl, z', shape.symm, ne, same, same ▸ answered⟩⟩

theorem collides_dependsOn {τ : Shape} {L : ℕ} (short : 4 * τ.u ≤ L) : DependsOn (Collides τ) (queriesUpTo L) := by
  intro H H' agree
  have same (z) (mem : z ∈ circuitsOf τ) : H (.garble z) = H' (.garble z) :=
    agree _ (mem_queriesUpTo.2 (by rwa [Query.length, mem_circuitsOf.1 mem]))
  unfold Collides
  grind

theorem measure_collides_le (mode : Mode) (τ : Shape) : randomTable mode {H | Collides τ H} ≤ 2⁻¹ ^ (τ.u * 2) := by
  refine (ENNReal.toReal_le_toReal (by finiteness) (by finiteness)).1 ?_
  exact (randomTable_real (collides_dependsOn le_rfl)).trans_le ((pr_collision_shape_le τ).trans_eq (by simp [pow_mul]))

/-- The random table has a collision with probability at most one half. The union bound over all shapes is at most a
product of four geometric series, one for each parameter. -/
theorem measure_collision_le (mode : Mode) : randomTable mode {H | ¬CollisionFree 0 H} ≤ 2⁻¹ := by
  let g (k : ℕ) : ℝ≥0∞ := 2⁻¹ ^ (k + 1)
  have geometric : ∑' k, g k = 1 := by simp [g, ENNReal.tsum_geometric_add_one, ENNReal.inv_mul_cancel]
  let digits (τ : Shape) := (τ.κ - 1, τ.size - 1, τ.inputs - 1, τ.outputs - 1)
  have injective : Function.Injective digits := by
    rintro ⟨_, _, _, _, _⟩ ⟨_, _, _, _, _⟩ h
    simp only [digits, Prod.mk.injEq, Shape.mk.injEq] at h ⊢; omega
  let weight (p : ℕ × ℕ × ℕ × ℕ) := g p.1 * (g p.2.1 * (g p.2.2.1 * (g p.2.2.2 * 2⁻¹)))
  have each (τ : Shape) : 2⁻¹ ^ (τ.u * 2) ≤ weight (digits τ) := by
    have := τ.proper
    have := Nat.le_mul_of_pos_left τ.κ τ.proper.2.1
    have := Nat.le_mul_of_pos_right τ.inputs τ.proper.1
    simp only [weight, g, digits, ← pow_succ, ← pow_add, Shape.u]
    exact pow_le_pow_right_of_le_one' (by simp) (by omega)
  calc _ = randomTable mode (⋃ τ, {H | Collides τ H}) := congrArg _ (Set.ext (by simp [collisionFree_iff]))
    _ ≤ ∑' τ, randomTable mode {H | Collides τ H} := measure_iUnion_le _
    _ ≤ ∑' τ, weight (digits τ) := ENNReal.tsum_le_tsum fun τ => (measure_collides_le mode τ).trans (each τ)
    _ ≤ ∑' p, weight p := ENNReal.tsum_comp_le_tsum_of_injective injective _
    _ = 2⁻¹ := by
      simp only [weight, ENNReal.tsum_prod', ENNReal.tsum_mul_left, ENNReal.tsum_mul_right, geometric, one_mul]

/-- The collision-free tables are not a null set. -/
theorem often_collisionFree (mode : Mode) : ∃ᵐ H ∂randomTable mode, CollisionFree 0 H := fun never => by
  have half := measure_collision_le mode
  rw [measure_congr (Filter.eventuallyEq_univ.2 never), measure_univ] at half
  simp at half

end Garbling.Separation
