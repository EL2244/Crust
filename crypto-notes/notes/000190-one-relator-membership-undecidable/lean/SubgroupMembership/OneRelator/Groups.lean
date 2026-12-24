import SubgroupMembership.Definitions
import Shared.Algebra.Groups.FreeGroup

/-!
# The two one-relator groups

In the group of Burns, Karrass and Solitar, `a` commutes with `b = t⁻¹ a t`. The group `E` adjoins a square root `s` of `t`.
-/

namespace SubgroupMembership.OneRelator

open PresentedGroup (of)
open scoped commutatorElement

variable {G : Type} [Group G]

theorem relation (k : ℕ) : Commute (of 0 : OneRelatorGroup k) ((of 1 ^ k)⁻¹ * of 0 * of 1 ^ k) := by
  have := PresentedGroup.one_of_mem (Set.mem_singleton ⁅(.of 0 : F 2), ((.of 1 ^ k)⁻¹ * .of 0 * .of 1 ^ k : F 2)⁆)
  simpa [map_commutatorElement, commutatorElement_eq_one_iff_commute] using this

theorem exists_hom {k : ℕ} {x y : G} (h : Commute x ((y ^ k)⁻¹ * x * y ^ k)) :
    ∃ f : OneRelatorGroup k →* G, f (of 0) = x ∧ f (of 1) = y :=
  ⟨PresentedGroup.toGroup (f := ![x, y]) (by simpa [map_commutatorElement] using h.commutator_eq), by simp⟩

export BKS (t)

def a : BKS := of 0

def b : BKS := t⁻¹ * a * t

def s : E := of 1

theorem commute_a_b : Commute a b := by simpa only [a, b, t, pow_one] using relation 1

theorem a_mul_t : a * t = t * b := by simp [b, mul_assoc]

/-- The relations `ab = ba` and `at = tb` define the group. -/
theorem exists_hom_of_relations {a' b' t' : G} (commute : Commute a' b') (intertwine : a' * t' = t' * b') :
    ∃ f : BKS →* G, f a = a' ∧ f b = b' ∧ f t = t' := by
  have eq : t'⁻¹ * a' * t' = b' := by simp [mul_assoc, intertwine]
  obtain ⟨f, ha, ht⟩ := exists_hom (k := 1) (x := a') (y := t') (by rwa [pow_one, eq])
  exact ⟨f, ha, by simp [a, b, t, ha, ht, eq], ht⟩

private theorem exists_toE : ∃ f : BKS →* E, f a = of 0 ∧ f t = s ^ 2 := exists_hom (by rw [pow_one]; exact relation 2)

/-- The homomorphism that keeps `a` and sends `t` to `s²`. -/
noncomputable def toE : BKS →* E := exists_toE.choose

theorem toE_a : toE a = of 0 := exists_toE.choose_spec.1

theorem toE_t : toE t = s ^ 2 := exists_toE.choose_spec.2

/-- To extend a homomorphism to `E`, it is enough to find a square root of the image of `t`. -/
theorem exists_extension (f : BKS →* G) {root : G} (h : root ^ 2 = f t) :
    ∃ f' : E →* G, f'.comp toE = f ∧ f' s = root := by
  obtain ⟨f', ha, hs⟩ := exists_hom (k := 2) (x := f a) (y := root) (by simpa [h, b] using commute_a_b.map f)
  refine ⟨f', PresentedGroup.ext (Fin.forall_fin_two.2 ⟨?_, ?_⟩), hs⟩
  · exact (congrArg f' toE_a).trans ha
  · exact (congrArg f' toE_t).trans (by rw [map_pow, s, hs]; exact h)

end SubgroupMembership.OneRelator
