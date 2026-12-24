import Shared.Algebra.Groups.PermCounting
import Shared.Probability.Basic
import Shared.Probability.Part
/-!
# A random function is an injection with a few surprises

Take a random function on `C × A`, and call two inputs with the same first part a collision if they have
the same value. The pattern of the collisions is independent of the values. So one may draw a function
without collisions first, and the pattern afterwards.
-/
noncomputable section
namespace ShannonKEM.KEM.Simulation
open Classical Function
variable {C A Z : Type} {ρ : C × A → Z} {ξ : C × A}

def Collides (ρ : C × A → Z) (ξ : C × A) : Prop := ∃ a, a ≠ ξ.2 ∧ ρ (ξ.1, a) = ρ ξ

def CollisionFree (ρ : C × A → Z) : Prop := ∀ ξ ξ', ξ.1 = ξ'.1 → ρ ξ = ρ ξ' → ξ = ξ'

theorem pr_collides [Finite C] [Fintype A] [Fintype Z] [Nonempty Z] (ξ : C × A) :
    (unif (C × A → Z)).pr (Collides · ξ) ≤ Fintype.card A * (1 / Fintype.card Z) :=
  Law.pr_exists_le_card_mul_const _ fun a => (isPart_update (K := fun _ => Z) ξ).pr_le fun ρ =>
    (Law.pr_mono _ (E' := (· = ρ (ξ.1, a))) fun z h => by
      rw [update_self, update_of_ne fun same => h.1 (congrArg Prod.snd same)] at h
      exact h.2.symm).trans ((mass_unif _).trans (by simp)).le

variable [Nonempty A]

/-- One input chosen from each set of colliding inputs. -/
def representative (ρ : C × A → Z) (ξ : C × A) : C × A := (ξ.1, invFun (fun a => ρ (ξ.1, a)) (ρ ξ))

theorem apply_representative : ρ (representative ρ ξ) = ρ ξ :=
  invFun_eq (f := fun a => ρ (ξ.1, a)) ⟨ξ.2, rfl⟩

theorem collides_of_ne (h : representative ρ ξ ≠ ξ) : Collides ρ ξ ∧ Collides ρ (representative ρ ξ) :=
  ⟨⟨(representative ρ ξ).2, fun same => h (Prod.ext rfl same), apply_representative⟩,
    ξ.2, fun same => h (Prod.ext rfl same.symm), apply_representative.symm⟩

/-- **Values first, collisions afterwards.** -/
theorem exists_collisionFree [Finite C] [Fintype A] [Fintype Z] [Nonempty Z]
    (room : Fintype.card A ≤ Fintype.card Z) : ∃ μ : Law {r : C × A → Z // CollisionFree r},
      ∀ F : (C × A → Z) → ℝ, (unif _).ex F =
        μ.ex fun r => (unif (C × A → Z)).ex fun ρ => F fun ξ => r.1 (representative ρ ξ) := by
  obtain ⟨ι⟩ := Embedding.nonempty_of_card_le room
  refine ⟨(unif (C → Equiv.Perm Z)).map fun π => ⟨fun ξ => π ξ.1 (ι ξ.2), fun ξ ξ' first same =>
    Prod.ext first (ι.injective ((π ξ.1).injective (by simpa only [first] using same)))⟩, fun F => ?_⟩
  -- Permuting the values at random changes nothing, ...
  have permuted (π : C → Equiv.Perm Z) :
      ((unif (C × A → Z)).ex fun ρ => F fun ξ => π ξ.1 (ρ ξ)) = (unif _).ex F :=
    ex_unif_comp (law_bijective (Finite.injective_iff_bijective.1 fun _ _ h =>
      funext fun ξ => (π ξ.1).injective (congrFun h ξ))) F
  rw [← Law.ex_const (unif (C → Equiv.Perm Z)) ((unif _).ex F), ← Law.ex_congr _ permuted, Law.ex_map,
    Law.ex_comm, Law.ex_comm (unif (C → Equiv.Perm Z))]
  refine Law.ex_congr _ fun ρ => ?_
  -- ... and two functions with the same pattern differ by a permutation.
  have pattern (c : C) := Equiv.Perm.exists_extending_pair (α := {z // ∃ a, ρ (c, a) = z})
    (fun z => ι (invFun (fun a => ρ (c, a)) z.1)) Subtype.val
    (fun z z' h => Subtype.ext (by rw [← invFun_eq z.2, ι.injective h, invFun_eq z'.2]))
    Subtype.val_injective
  choose σ hσ using pattern
  refine Eq.trans ?_ (ex_unif_equiv (Equiv.mulRight σ) _)
  exact Law.ex_congr _ fun π => congrArg F (funext fun ξ => congrArg (π ξ.1) (hσ ξ.1 ⟨ρ ξ, ξ.2, rfl⟩).symm)

end ShannonKEM.KEM.Simulation
