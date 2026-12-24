import Shared.Algebra.Groups.Index
import Shared.Complexity.PermGroups.Cosets

/-! The permutation that a group element induces on an invariant finite set. -/

noncomputable section

namespace PermGroups

open Equiv

variable {A X : Type} [Group A] [MulAction A X] {G : Subgroup A} {S : Finset X} {g h : A} {σ : Perm {p // p ∈ S}}

open Classical in
/-- The permutation of `S` that `g` induces, or the identity if `g` does not preserve `S`. -/
def restrictTo (S : Finset X) (g : A) : Perm {p // p ∈ S} :=
  if h : ∀ p ∈ S, g • p ∈ S then
    .ofBijective (fun p => ⟨g • p.1, h _ p.2⟩)
      (Finite.injective_iff_bijective.1 fun _ _ eq => Subtype.ext (MulAction.injective g (congrArg Subtype.val eq)))
  else 1

theorem restrictTo_apply (h : ∀ p ∈ S, g • p ∈ S) (p : {p // p ∈ S}) : (restrictTo S g p).1 = g • p.1 := by
  rw [restrictTo, dite_eq_left h]
  rfl

theorem Invariant.restrictTo_eq_iff (inv : Invariant G S) (hg : g ∈ G) :
    restrictTo S g = σ ↔ ∀ p, (σ p).1 = g • p.1 :=
  Equiv.ext_iff.trans (forall_congr' fun p => by rw [Subtype.ext_iff, restrictTo_apply (inv g hg), eq_comm])

theorem Invariant.restrictTo_mul (inv : Invariant G S) (hg : g ∈ G) (hh : h ∈ G) :
    restrictTo S (g * h) = restrictTo S g * restrictTo S h :=
  (inv.restrictTo_eq_iff (G.mul_mem hg hh)).2 fun p => by
    rw [Perm.mul_apply, restrictTo_apply (inv g hg), restrictTo_apply (inv h hh), mul_smul]

/-- The action on an invariant set, as a homomorphism. -/
def Invariant.toPermHom (inv : Invariant G S) : G →* Perm {p // p ∈ S} :=
  .mk' (fun g => restrictTo S g.1) fun g h => inv.restrictTo_mul g.2 h.2

theorem Invariant.restrictTo_inv (inv : Invariant G S) (hg : g ∈ G) : restrictTo S g⁻¹ = (restrictTo S g)⁻¹ :=
  map_inv inv.toPermHom ⟨g, hg⟩

theorem Invariant.isCosetHom {C : Set A} (inv : Invariant G S) (sub : C ⊆ G) : IsCosetHom C (restrictTo S) :=
  isCosetHom_of_map_mul sub fun _ hg _ hh => inv.restrictTo_mul hg hh

theorem Invariant.coe_induced (inv : Invariant G S) :
    (induced G S : Set (Perm {p // p ∈ S})) = restrictTo S '' (G : Set A) :=
  Set.ext fun _ => exists_congr fun _ => and_congr_right fun hg => (inv.restrictTo_eq_iff hg).symm

theorem Invariant.range_toPermHom (inv : Invariant G S) : inv.toPermHom.range = induced G S :=
  Subgroup.ext fun _ => MonoidHom.mem_range.trans
    ⟨fun ⟨g, eq⟩ => ⟨g.1, g.2, (inv.restrictTo_eq_iff g.2).1 eq⟩,
      fun ⟨g, hg, eq⟩ => ⟨⟨g, hg⟩, (inv.restrictTo_eq_iff hg).2 eq⟩⟩

theorem Invariant.ker_toPermHom (inv : Invariant G S) : inv.toPermHom.ker = (fixing G S).subgroupOf G :=
  Subgroup.ext fun g => by
    rw [MonoidHom.mem_ker, Subgroup.mem_subgroupOf, mem_fixing]
    exact (inv.restrictTo_eq_iff g.2).trans ⟨fun h => ⟨g.2, fun p hp => (h ⟨p, hp⟩).symm⟩, fun h p => (h.2 _ p.2).symm⟩

theorem Invariant.relIndex_fixing (inv : Invariant G S) : (fixing G S).relIndex G = Nat.card (induced G S) := by
  rw [Subgroup.relIndex, ← inv.ker_toPermHom, Subgroup.index_ker, inv.range_toPermHom]

end PermGroups
