import FourierGrowth.Modules.Cube
import FourierGrowth.Modules.Function
/-!
# Every function is represented by an object

The module of a single point represents the indicator of that point, and cones subtract. So every function with integer
values is represented, as Section 2.1 says of the indicators of sets. The main proof does not need this.
-/
noncomputable section
namespace FourierGrowth
open CategoryTheory Limits GradedModule Module

variable (K : Type) [Field K] {n : ℕ} (x : Fin n → Bool)

namespace GradedModule

/-- The module Aₙ/(uᵢ - xᵢ t), which is K[t] with all variables fixed to their values at `x`. -/
abbrev point : GradedModule K n :=
  ofAction (fun j => (line K 0).obj ⟨j⟩) (fun S j k _ => monomial (K := K) S x • (line K 0).act ⊥ j k)
    (fun _ _ v => by rw [LinearMap.smul_apply, act_self, monomial_bot, Pi.one_apply, one_smul])
    fun _ _ _ _ _ _ _ v => by
      rw [LinearMap.smul_apply, LinearMap.smul_apply, map_smul, act_act, smul_smul, monomial_sup]
      rfl

theorem isFinite_point : (point K x).IsFinite :=
  have line := isFinite_line (K := K) (a := 0)
  ⟨line.finiteDimensional, line.low, by simpa only [act_ofAction, monomial_bot, Pi.one_apply, one_smul] using line.high⟩

theorem select_point (i b) (w : (point K x).Ungraded) : (point K x).select i b w = if x i = b then w else 0 := by
  have times (S) : (point K x).times S w = monomial (K := K) S x • w := by
    obtain ⟨j, v, rfl⟩ := exists_classOf w
    rw [← classOf_act le_rfl, ← classOf_act_bot _ (k := j + weight S) (by simp) v, ← map_smul]
    exact congrArg _ (by simp)
  cases b <;> cases h : x i <;> simp [select, times, h]

/-- Forgetting the one variable of a point leaves K[t]. -/
def resPoint (x : Fin 1 → Bool) : (point K x).res ≅ line K 0 :=
  isoMk (fun _ => .refl K _) fun S j k fits v => by
    obtain rfl := Subsingleton.elim S ⊥
    change monomial (K := K) (Fin.cons false ⊥) x • (line K 0).act ⊥ j k fits v = (line K 0).act ⊥ j k fits v
    rw [cons_bot, monomial_bot, Pi.one_apply, one_smul]

end GradedModule

theorem r_point : r (.of (isFinite_point K x)) = Pi.single x 1 := funext fun y => by
  rw [r_of]
  change (finrank K ((point K x).classesAt y) : ℝ) = _
  obtain rfl | ne := eq_or_ne y x
  · obtain ⟨j, bijective, nonneg⟩ := ((isFinite_point K y).bijective_classOf.and (Filter.eventually_ge_atTop 0)).exists
    have all : (point K y).classesAt y = ⊤ := eq_top_iff.2 fun w _ i => by simp [select_point]
    rw [all, finrank_top, ← (LinearEquiv.ofBijective _ bijective).finrank_eq, Pi.single_eq_same, Nat.cast_eq_one]
    exact (finrank_onlyIf K (0 ≤ j)).trans (ite_eq_left nonneg)
  · obtain ⟨i, differ⟩ := Function.ne_iff.1 ne
    have none : (point K x).classesAt y = ⊥ := eq_bot_iff.2 fun w mem => by
      simpa [select_point, differ.symm] using (mem i).symm
    rw [none, finrank_bot, Pi.single_eq_of_ne ne, Nat.cast_zero]

open ZeroObject in
/-- **Every function with integer values is represented**, so Proposition 5.3 says something about each of them. -/
theorem exists_object (f : (Fin n → Bool) → ℤ) : ∃ E : 𝒟 K n, ∀ x, r E x = f x := by
  let represented : AddSubgroup ((Fin n → Bool) → ℝ) :=
    { carrier := Set.range (r (K := K))
      zero_mem' := ⟨0, r_additive.eq_zero (isZero_zero _)⟩
      add_mem' := fun ⟨X, hX⟩ ⟨Y, hY⟩ => ⟨X ⊞ Y, hX ▸ hY ▸ r_additive (.of_biprod X Y)⟩
      neg_mem' := fun ⟨X, hX⟩ => ⟨_, hX ▸ r_additive.map_shift X⟩ }
  obtain ⟨E, hE⟩ : ∑ x, f x • Pi.single x 1 ∈ represented := sum_mem fun x _ => zsmul_mem (by exact ⟨_, r_point K x⟩) _
  exact ⟨E, by simp [hE, Pi.single_apply]⟩

end FourierGrowth
