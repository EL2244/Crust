import AaronsonAmbainis.Basics.Trees
import Shared.Quantum.Queries.Influence

/-!
# Components on the leaves of a decision tree

The Efron–Stein decomposition is in the shared library. There `component μ f S` is the part of `f` that belongs to the set `S`
of coordinates, and `weight μ f S` is its squared norm.

On a leaf, the coordinates that the tree has not read are independent and have their original distributions. So the mean
of `φ` on the leaf of `x` is `condEx μ φ Q x`, where `Q` is the set of coordinates read, and the Efron–Stein components
that avoid `Q` behave there as they do on the whole space.
-/

noncomputable section
namespace AaronsonAmbainis.Compatibility
open Finset EfronStein

variable {Ω : ProductSpace} {β : Type}

/-- An expectation can be taken leaf by leaf. The function `φ` may depend on the set of coordinates read. -/
theorem ex_eq_ex_leaves (t : QueryTree Ω β) (φ : Finset Ω.Coord → Ω → ℝ) :
    (Ω.law.ex fun x => φ (t.queried x) x) = Ω.law.ex fun x => condEx Ω.marginal (φ (t.queried x)) (t.queried x) x := by
  -- Two independent points exchange the coordinates that are not read at the first. That point stays in its leaf.
  have stays (x y : Ω) : t.queried ((t.queried x).piecewise x y) = t.queried x :=
    QueryTree.queried_eq_of_mem_leaf fun i hi => piecewise_eq_of_mem _ _ _ hi
  have exchange : Function.Involutive fun p : Ω × Ω =>
      ((t.queried p.1).piecewise p.1 p.2, (t.queried p.1).piecewise p.2 p.1) := fun p => by
    dsimp only
    rw [stays]
    ext i <;> by_cases hi : i ∈ t.queried p.1 <;> simp [hi]
  suffices ((Ω.law.prod Ω.law).ex fun p => φ (t.queried p.1) ((t.queried p.1).piecewise p.1 p.2)) =
      (Ω.law.prod Ω.law).ex fun p => φ (t.queried p.1) p.1 by
    simpa only [Law.ex_prod, Law.ex_const, condEx, ProductSpace.law] using this.symm
  rw [Law.ex_eq_sum_mass, Law.ex_eq_sum_mass]
  refine Fintype.sum_bijective _ exchange.bijective _ _ fun p => ?_
  simp only [stays, Law.mass_prod, ProductSpace.law, Law.mass_pi, ← prod_mul_distrib]
  congr 1
  exact prod_congr rfl fun i _ => by by_cases hi : i ∈ t.queried p.1 <;> simp [hi, mul_comm]

/-- The sum of the components of `a` that belong to the sets in `𝒮`. -/
def part (a : Ω → ℝ) (𝒮 : Finset (Finset Ω.Coord)) (x : Ω) : ℝ := ∑ S ∈ 𝒮, component Ω.marginal a S x

variable (a : Ω → ℝ) {S T Q : Finset Ω.Coord} {𝒮 𝒯 : Finset (Finset Ω.Coord)}

theorem component_piecewise (avoids : Disjoint S Q) (x y : Ω) :
    component Ω.marginal a S (Q.piecewise x y) = component Ω.marginal a S y :=
  component_congr _ _ fun _ hi => piecewise_eq_of_notMem _ _ _ (disjoint_left.1 avoids hi)

/-- Given the coordinates in `Q`, a component that avoids `Q` is orthogonal to any that misses one of its coordinates. -/
theorem condEx_component_mul (avoids : Disjoint S Q) (misses : ¬S ⊆ T) (x : Ω) :
    condEx Ω.marginal (fun z => component Ω.marginal a S z * component Ω.marginal a T z) Q x = 0 := by
  simp only [condEx, component_piecewise a avoids]
  rw [← ex_condEx_mul (T := T) _ _ _ fun y y' agree => component_congr _ _ fun i hi => by
    by_cases hQ : i ∈ Q <;> simp [hQ, agree i hi]]
  simp [condEx_component, misses]

/-- Parseval's identity given the coordinates in `Q`. -/
theorem condEx_part_mul (subset : 𝒮 ⊆ 𝒯) (avoids : ∀ S ∈ 𝒮, ∀ T ∈ 𝒯, S ⊆ T → Disjoint T Q) (x : Ω) :
    condEx Ω.marginal (fun z => part a 𝒮 z * part a 𝒯 z) Q x = ∑ S ∈ 𝒮, weight Ω.marginal a S := by
  simp only [condEx, part, sum_mul_sum, Law.ex_sum]
  refine sum_congr rfl fun S hS => ?_
  have avoidsS := avoids S hS S (subset hS) Subset.rfl
  rw [sum_eq_single_of_mem S (subset hS) fun T hT ne => ?_]
  · simp only [component_piecewise a avoidsS, weight, sq]
  by_cases h : S ⊆ T
  · simpa only [condEx, mul_comm] using
      condEx_component_mul a (avoids S hS T hT h) (fun h' => ne (Subset.antisymm h' h)) x
  · exact condEx_component_mul a avoidsS h x

theorem condEx_part_sq (avoids : ∀ S ∈ 𝒮, Disjoint S Q) (x : Ω) :
    condEx Ω.marginal (fun z => part a 𝒮 z ^ 2) Q x = ∑ S ∈ 𝒮, weight Ω.marginal a S := by
  simpa only [sq] using condEx_part_mul a Subset.rfl (fun _ _ T hT _ => avoids T hT) x

theorem ex_part_sq (𝒮 : Finset (Finset Ω.Coord)) :
    (Ω.law.ex fun x => part a 𝒮 x ^ 2) = ∑ S ∈ 𝒮, weight Ω.marginal a S := by
  obtain ⟨x⟩ := Ω.law.nonempty
  rw [← condEx_part_sq a (fun S _ => disjoint_empty_right S) x, condEx_empty, ProductSpace.law]

end AaronsonAmbainis.Compatibility
