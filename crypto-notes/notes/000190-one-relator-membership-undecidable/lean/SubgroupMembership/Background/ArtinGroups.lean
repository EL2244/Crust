import SubgroupMembership.Definitions
import Shared.Algebra.Groups.FreeGroup

/-! # Right-angled Artin groups: the universal property, and induced subgraphs -/

namespace SubgroupMembership

open Function
open SimpleGraph (cycleGraph)
open scoped commutatorElement

/-- Adjacency in a cycle, without modular arithmetic. -/
theorem cycle_adj {n : ℕ} {i j : Fin n} : (cycleGraph n).Adj i j ↔ i.val ≠ j.val ∧
    (i.val + 1 = j.val ∨ j.val + 1 = i.val ∨ i.val + 1 = n ∧ j.val = 0 ∨ j.val + 1 = n ∧ i.val = 0) := by
  have forwards := Fin.intCast_val_sub_eq_sub_add_ite i j
  have backwards := Fin.intCast_val_sub_eq_sub_add_ite j i
  rw [SimpleGraph.cycleGraph_adj']
  split_ifs at forwards backwards <;> omega

namespace ArtinGroup

open PresentedGroup (of)

variable {G V W : Type} [Group G] {Γ : SimpleGraph V} {Δ : SimpleGraph W} {u v : V}

theorem commute (h : Γ.Adj u v) : Commute (of u : ArtinGroup Γ) (of v) :=
  commutatorElement_eq_one_iff_commute.1 (PresentedGroup.one_of_mem (x := ⁅FreeGroup.of u, FreeGroup.of v⁆) ⟨u, v, h, rfl⟩)

/-- The homomorphism given by images of the vertices that commute along the edges. -/
def lift (f : V → G) (h : ∀ u v, Γ.Adj u v → Commute (f u) (f v)) : ArtinGroup Γ →* G :=
  PresentedGroup.toGroup (f := f) <| by
    rintro _ ⟨u, v, adj, rfl⟩
    simpa [map_commutatorElement] using (h u v adj).commutator_eq

@[simp] theorem lift_of (f : V → G) (h) (v : V) : lift (Γ := Γ) f h (of v) = f v := PresentedGroup.toGroup.of _

/-- The group of an induced subgraph is a retract, and so a subgroup. -/
theorem exists_injective_of_induced (f : Δ ↪g Γ) : ∃ ι : ArtinGroup Δ →* ArtinGroup Γ, Injective ι := by
  let ι : ArtinGroup Δ →* ArtinGroup Γ := lift (fun i => of (f i)) fun i j h => commute (f.map_adj_iff.2 h)
  let retraction : ArtinGroup Γ →* ArtinGroup Δ := lift (extend f of 1) fun u v h => by
    by_cases hu : ∃ i, f i = u
    · by_cases hv : ∃ j, f j = v
      · obtain ⟨⟨i, rfl⟩, ⟨j, rfl⟩⟩ := And.intro hu hv
        simpa only [f.injective.extend_apply] using commute (f.map_adj_iff.1 h)
      · simp [extend_apply' _ _ _ hv]
    · simp [extend_apply' _ _ _ hu]
  have : retraction.comp ι = .id _ := PresentedGroup.ext fun i => by simp [ι, retraction, f.injective.extend_apply]
  exact ⟨ι, LeftInverse.injective (g := retraction) (DFunLike.congr_fun this)⟩

end ArtinGroup

end SubgroupMembership
