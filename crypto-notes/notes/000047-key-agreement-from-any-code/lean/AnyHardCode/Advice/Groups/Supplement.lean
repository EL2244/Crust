import Shared.Complexity.PermGroups.Orbits

/-! # A supplement to a normal subgroup

Let a normal subgroup move each of its orbits while the others stand still, and mark one point in each orbit. An element of the
whole group takes the marks to other places, again one in each orbit, and the normal subgroup can put them back. So together
with the stabilizer of the marks it generates the whole group. This is the last claim of Lemma 11.10. -/

namespace AnyHardCode.Advice
open Finset MulAction PermGroups
open Subgroup (normalizer)
open scoped Pointwise

variable {G Z : Type} [Group G] [MulAction G Z] [Fintype Z] {H N U : Subgroup G} {Δ θ : Finset Z} {g k : G} {p q : Z}

/-- An element that normalizes `N` permutes its orbits. -/
theorem smul_mem_orb_smul (normalizes : g ∈ normalizer N) : g • q ∈ orb N (g • p) ↔ q ∈ orb N p := by
  rw [mem_orb, mem_orb, (MulAut.conj g).surjective.exists]
  simp [← Subgroup.mem_normalizer_iff.1 normalizes, mul_smul]

/-- The kernels on two orbits are conjugate by any element that takes one to the other. -/
theorem conj_mem_fixing_orb (normalizes : g ∈ normalizer N) (fixes : k ∈ fixing N (orb N p)) :
    g * k * g⁻¹ ∈ fixing N (orb N (g • p)) :=
  mem_fixing.2 ⟨(normalizes k).1 (fixing_le fixes), (MulAction.surjective g).forall.2 fun q mem => by
    simp [mul_smul, (mem_fixing.1 fixes).2 q ((smul_mem_orb_smul normalizes).1 mem)]⟩

/-- `θ` has one point in each orbit of `N` on `Δ`. -/
structure OnePerOrbit (N : Subgroup G) (Δ θ : Finset Z) : Prop where
  subset : θ ⊆ Δ
  meets : ∀ p ∈ Δ, ∃ q ∈ θ, q ∈ orb N p
  once : ∀ p ∈ θ, ∀ q ∈ θ, q ∈ orb N p → q = p

variable [DecidableEq Z]

theorem onePerOrbit_image (invariant : Invariant N Δ) (choice : Finset Z → Z) (mem : ∀ p, choice (orb N p) ∈ orb N p) :
    OnePerOrbit N Δ (Δ.image fun p => choice (orb N p)) where
  subset := image_subset_iff.2 fun p inside => invariant.orb_subset inside (mem p)
  meets p inside := ⟨_, mem_image_of_mem _ inside, mem p⟩
  once := forall_mem_image.2 fun p _ => forall_mem_image.2 fun q _ same => by rw [← orb_eq (mem q), orb_eq same, orb_eq (mem p)]

/-- `U` can move a point of `Δ` anywhere in its orbit under `N`, while the other orbits stand still. -/
def MovesSeparately (U N : Subgroup G) (Δ : Finset Z) : Prop := ∀ p ∈ Δ, ∀ q ∈ orb N p, ∃ u ∈ fixing U (Δ \ orb N p), u • p = q

namespace OnePerOrbit

theorem fixing_le_stabilizer (marks : OnePerOrbit N Δ θ) : fixing N Δ ≤ stabilizer G θ := fun _ fixes =>
  mem_stabilizer_finset'.2 fun p marked => by rwa [(mem_fixing.1 fixes).2 p (marks.subset marked)]

/-- If `N` moves any point, then it moves a mark. -/
theorem le_fixing (marks : OnePerOrbit N Δ θ) (keeps : N ≤ stabilizer G θ) : N ≤ fixing N Δ := by
  refine fun n hn => mem_fixing.2 ⟨hn, fun p mem => ?_⟩
  obtain ⟨q, marked, same⟩ := marks.meets p mem
  have fixed (m) (hm : m ∈ N) : m • q = q :=
    marks.once q marked _ (mem_stabilizer_finset'.1 (keeps hm) marked) (smul_mem_orb hm)
  obtain ⟨m, hm, rfl⟩ := mem_orb.1 (mem_orb_symm same)
  rw [fixed m hm, fixed n hn]

/-- **The stabilizer of the marks is a supplement.** -/
theorem le_sup_stabilizer (marks : OnePerOrbit N Δ θ) (separately : MovesSeparately U N Δ) (le : U ≤ H)
    (normal : H ≤ normalizer N) (invariant : Invariant H Δ) : H ≤ U ⊔ H ⊓ stabilizer G θ := by
  intro h hh
  -- We put the marks back one at a time.
  obtain ⟨u, hu, back⟩ : ∃ u ∈ U, ∀ p ∈ θ, (u * h) • p ∈ θ := by
    refine θ.induction_on' (motive := fun done => ∃ u ∈ U, ∀ p ∈ done, (u * h) • p ∈ θ) ⟨1, U.one_mem, by simp⟩ ?_
    rintro p done marked subset new ⟨u, hu, back⟩
    have mem : u * h ∈ H := H.mul_mem (le hu) hh
    have inside := invariant _ mem p (marks.subset marked)
    obtain ⟨q, place, same⟩ := marks.meets _ inside
    obtain ⟨v, hv, rfl⟩ := separately _ inside q same
    refine ⟨v * u, U.mul_mem (fixing_le hv) hu, forall_mem_insert .. |>.2 ⟨by rwa [mul_assoc, mul_smul], fun r old => ?_⟩⟩
    have elsewhere : (u * h) • r ∉ orb N ((u * h) • p) := fun same =>
      new (marks.once p marked r (subset old) ((smul_mem_orb_smul (normal mem)).1 same) ▸ old)
    rw [mul_assoc, mul_smul, (mem_fixing.1 hv).2 _ (mem_sdiff.2 ⟨marks.subset (back r old), elsewhere⟩)]
    exact back r old
  simpa using Subgroup.mul_mem_sup (U.inv_mem hu) (Subgroup.mem_inf.2 ⟨H.mul_mem (le hu) hh, mem_stabilizer_finset'.2 back⟩)

end OnePerOrbit

end AnyHardCode.Advice
