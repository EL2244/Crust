import GraphIsomorphism.Strings.Instances

/-!
# Windows that grow by invariant sets

The window of a pattern is not invariant under the whole group. It is built up from pieces, each invariant under the
group that preserves the letters read before it. That is enough for the occurrences of the pattern to form cosets.
-/

noncomputable section

namespace GraphIsomorphism.Deduction

open Finset PermGroups

variable {A Ω L : Type} [Group A] [MulAction A Ω] [DecidableEq Ω] {G M : Subgroup A} {W U : Finset Ω} {x z : Ω → L}
  {g h : A}

/-- The windows that arise from the empty one by step (b) of Definition 7.5. -/
inductive Readable (G : Subgroup A) (x : Ω → L) : Finset Ω → Prop
  | empty : Readable G x ∅
  | step {W U : Finset Ω} : Readable G x W → Invariant (aut G W x) U → Readable G x (W ∪ U)

namespace Readable

/-- More points may be pinned at any time. -/
theorem mono (r : Readable G x W) (le : M ≤ G) : Readable M x W := by
  induction r with
  | empty => exact .empty
  | step _ inv ih => exact ih.step fun g hg => inv g ⟨le hg.1, hg.2⟩

/-- Two occurrences in one coset of `G` differ by an element that preserves the window. -/
theorem inv_mul_mem (r : Readable G x W) (mem : g⁻¹ * h ∈ G) (hg : ∀ p ∈ W, z (g • p) = x p)
    (hh : ∀ p ∈ W, z (h • p) = x p) : g⁻¹ * h ∈ aut G W x := by
  induction r with
  | empty => exact ⟨mem, by simp, by simp⟩
  | @step W U _ inv ih =>
    have before := ih (fun p hp => hg p (mem_union_left _ hp)) fun p hp => hh p (mem_union_left _ hp)
    have keeps (p) : (g⁻¹ * h) • p ∈ W ∪ U ↔ p ∈ W ∪ U := by simp only [mem_union, before.2.1, inv.smul_mem_iff before]
    exact ⟨mem, keeps, fun p hp => by rw [← hg _ ((keeps p).2 hp), mul_smul, smul_inv_smul, hh p hp]⟩

theorem mem_aut (r : Readable G x W) : g ∈ aut G W x ↔ g ∈ G ∧ ∀ p ∈ W, x (g • p) = x p :=
  ⟨fun h => ⟨h.1, h.2.2⟩, fun h => by
    simpa only [inv_one, one_mul] using r.inv_mul_mem (g := 1) (by simpa using h.1) (by simp) h.2⟩

theorem aut_union (r : Readable G x W) (inv : Invariant (aut G W x) U) : aut G (W ∪ U) x = aut (aut G W x) U x := by
  ext g
  rw [(r.step inv).mem_aut, forall_mem_union, ← and_assoc, ← r.mem_aut]
  exact ⟨fun h => ⟨h.1, fun _ => inv.smul_mem_iff h.1, h.2⟩, fun h => ⟨h.1, h.2.2⟩⟩

/-- A subgroup that preserves the letters on those of its orbits that lie inside the window has no orbit that lies
partly inside. -/
theorem le_aut (r : Readable G x W) (le : M ≤ G) (inside : ∀ p, (∀ m ∈ M, m • p ∈ W) → ∀ m ∈ M, x (m • p) = x p) :
    M ≤ aut G W x := by
  induction r with
  | empty => exact fun m hm => ⟨le hm, by simp, by simp⟩
  | step r inv ih =>
    have before := ih fun p hp => inside p fun m hm => mem_union_left _ (hp m hm)
    exact fun m hm => (r.step inv).mem_aut.2 ⟨le hm, forall_mem_union.2 ⟨(before hm).2.2, fun p hp =>
      inside p (fun k hk => mem_union_right _ (inv k (before hk) p hp)) m hm⟩⟩

end Readable

end GraphIsomorphism.Deduction
