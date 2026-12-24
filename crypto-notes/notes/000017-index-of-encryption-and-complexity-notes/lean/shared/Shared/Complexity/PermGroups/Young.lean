import Shared.Algebra.Groups.Permutations
import Shared.Complexity.PermGroups.Cosets

/-! Young subgroups, whose cosets are the isomorphisms between two colorings of the points. -/

noncomputable section

namespace PermGroups

open Equiv Pointwise

variable {V L : Type}

/-- The permutations that take the coloring `x` of the points to the coloring `y`. -/
def colorIsos (x y : V → L) : Set (Perm V) := {g | ∀ v, y (g v) = x v}

theorem isCoset_colorIsos (x y : V → L) : IsCoset (colorIsos x y) := fun f hf g hg h hh v => by
  rw [Perm.mul_apply, Perm.mul_apply, hf, ← hg, ← Perm.mul_apply, mul_inv_cancel, Perm.one_apply, hh]

variable [DecidableEq V]

theorem smul_eq_iff_mem_colorIsos {c c' : Finset V} {g : Perm V} :
    g • c = c' ↔ g ∈ colorIsos (fun v => decide (v ∈ c)) fun v => decide (v ∈ c') := by
  rw [Finset.ext_iff, g.surjective.forall]
  exact forall_congr' fun v =>
    ((iff_congr (Finset.smul_mem_smul_finset_iff g) .rfl).trans Iff.comm).trans decide_eq_decide.symm

variable [Fintype V] {J : Subgroup (Perm V)}

/-- A Young subgroup consists of all permutations that preserve its orbits. -/
theorem IsYoung.mem_iff (young : IsYoung J) {g : Perm V} : g ∈ J ↔ ∀ v, g v ∈ orb J v := by
  refine ⟨fun hg _ => smul_mem_orb hg, fun h => ?_⟩
  induction hn : g.support.card using Nat.strong_induction_on generalizing g with
  | _ n ih =>
    by_cases one : ∀ v, g v = v
    · exact (Equiv.ext one : g = 1) ▸ J.one_mem
    obtain ⟨v, moved⟩ := not_forall.1 one
    obtain ⟨j, hj, eq⟩ := mem_orb.1 (h v)
    have mem : swap v (g v) ∈ J := eq ▸ young j hj v
    exact (mul_mem_cancel_left mem).1
      (ih _ (hn ▸ Perm.card_support_swap_mul moved) (fun w => invariant_orb _ mem _ (h w)) rfl)

/-- Matching two colorings inside a coset of a Young subgroup is matching two finer colorings. -/
theorem IsYoung.smul_inter_colorIsos (young : IsYoung J) (g : Perm V) (x y : V → L) :
    g • (J : Set (Perm V)) ∩ colorIsos x y = colorIsos (fun v => (orb J v, x v)) fun v => (orb J (g⁻¹ v), y v) := by
  ext σ
  rw [Set.mem_inter_iff, mem_smul_iff, SetLike.mem_coe, young.mem_iff]
  exact ⟨fun h v => Prod.ext (orb_eq (h.1 v)) (h.2 v),
    fun h => ⟨fun v => (Prod.mk.inj (h v)).1 ▸ mem_orb_self, fun v => (Prod.mk.inj (h v)).2⟩⟩

end PermGroups
