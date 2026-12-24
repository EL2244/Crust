import AnyHardCode.Advice.Algorithms.Cosets
import Shared.Algebra.Groups.AlternatingSimple

/-! # Local subgroups and giants

A group can have exponentially many subgroups of small index. The solver makes do with the *local* ones, which contain the
stabilizer of two points, and lets one of them act on the cosets of another. An action is a *giant* if it has many points and
induces all their even permutations. -/

noncomputable section
namespace AnyHardCode.Advice
open Complexity Equiv Finset PermGroups
open scoped Pointwise

/-- A subgroup that contains the stabilizer of a point has index at most the number of its images. -/
theorem relIndex_le_card {G Z Ω : Type} [Group G] [Finite G] [MulAction G Z] [Fintype Ω] {L A : Subgroup G} (z : Ω → Z) {p : Z}
    (images : ∀ g ∈ L, ∃ b, z b = g • p) (above : L ⊓ MulAction.stabilizer G p ≤ A) : A.relIndex L ≤ Fintype.card Ω := by
  classical
  calc A.relIndex L ≤ (L ⊓ MulAction.stabilizer G p).relIndex L :=
        Subgroup.relIndex_le_of_le_left above Subgroup.index_ne_zero_of_finite
    _ = (MulAction.stabilizer G p).relIndex L := Subgroup.inf_relIndex_left ..
    _ ≤ #(univ.image z) := relIndex_stabilizer_le 1 (by simpa using images)
    _ ≤ Fintype.card Ω := card_image_le

variable {V : Type} [Fintype V] [DecidableEq V] {H L N A : Subgroup (Perm V)}

/-! ## Local subgroups -/

/-- The subgroup `A` of `H` contains the stabilizer of two points. -/
def IsLocal (H A : Subgroup (Perm V)) : Prop := ∃ p q : V, fixing H {p, q} ≤ A ∧ A ≤ H

omit [Fintype V] in
theorem IsLocal.le : IsLocal H A → A ≤ H := fun ⟨_, _, _, le⟩ => le

omit [Fintype V] in
theorem IsLocal.mono (h : IsLocal H A) (above : A ≤ L) (le : L ≤ H) : IsLocal H L :=
  let ⟨p, q, fixes, _⟩ := h
  ⟨p, q, fixes.trans above, le⟩

theorem IsLocal.relIndex_le (h : IsLocal H A) (s : Scale V) : A.relIndex H ≤ 2 ^ s.ω := by
  obtain ⟨p, q, above, -⟩ := h
  refine (relIndex_le_card id (p := (p, q)) (fun _ _ => ⟨_, rfl⟩) fun g fixes => above ?_).trans (by simpa [sq] using s.points)
  simpa [mem_fixing] using fixes

open Classical in
/-- The local subgroups of `H`. -/
def locals (H : Subgroup (Perm V)) : Finset (Subgroup (Perm V)) := univ.biUnion fun p : V × V => between (fixing H {p.1, p.2}) H

@[simp] theorem mem_locals : A ∈ locals H ↔ IsLocal H A := by simp [locals, IsLocal]

theorem ptime_locals {α : Type} {e : α → Tree} {V : α → Type} [∀ a, Coded (V a)] [∀ a, Fintype (V a)] [∀ a, DecidableEq (V a)]
    {s : ∀ a, Scale (V a)} {H : ∀ a, Subgroup (Perm (V a))} (hs : PTime e s) (hH : PTime e H) :
    PTime e fun a => locals (H a) := by
  have points := hH.coeSubgroup.points
  have above : PTime (ext e fun a => V a × V a) fun p => between (fixing (H p.1) {p.2.1, p.2.2}) (H p.1) :=
    ptime_between hs.weaken (by polytime) hH.weaken fun p =>
      (IsLocal.relIndex_le ⟨_, _, le_rfl, fixing_le⟩ (s p.1)).trans ((s p.1).bound_one ▸ (s p.1).bound_mono (by norm_num))
  unfold locals
  polytime

/-! ## Giants -/

open Classical in
/-- `L` induces all even permutations of the large set `S`. -/
structure IsGiant (s : Scale V) (L : Subgroup (Perm V)) (S : Finset (Set (Perm V))) : Prop where
  invariant : Invariant L S
  large : 2 * s.ω ^ 9 ≤ #S
  small : #S ≤ 2 ^ s.ω
  alternating : alternatingGroup {p // p ∈ S} ≤ induced L S

variable {s : Scale V} {S : Finset (Set (Perm V))}

omit [DecidableEq V] in
theorem Scale.seven_le (s : Scale V) : 7 ≤ 2 * s.ω ^ 9 := by linarith [s.large, Nat.le_self_pow (n := 9) (by norm_num) s.ω]

omit [DecidableEq V] in
theorem IsGiant.seven_le (giant : IsGiant s L S) : 7 ≤ Fintype.card S := by simpa using s.seven_le.trans giant.large

omit [DecidableEq V] in
/-- A normal subgroup of a giant is a giant, unless it fixes every point. -/
theorem IsGiant.of_normal (giant : IsGiant s L S) (le : N ≤ L) (normal : L ≤ Subgroup.normalizer (N : Set (Perm V)))
    (moves : ¬N ≤ fixing L S) : IsGiant s N S := by
  classical
  refine { giant with invariant := giant.invariant.mono le, alternating := Perm.alternatingGroup_le_of_conj_mem ?_ ?_ ?_ }
  · rintro σ ⟨n, hn, acts⟩ τ even
    obtain ⟨g, hg, acts'⟩ := giant.alternating even
    exact ⟨g * n * g⁻¹, (normal hg n).1 hn, τ.surjective.forall.2 fun p => by simp [acts, acts', mul_smul]⟩
  · linarith [giant.seven_le]
  · intro trivial
    rw [← Subgroup.card_eq_one, ← (giant.invariant.mono le).relIndex_fixing, Subgroup.relIndex_eq_one] at trivial
    exact moves (trivial.trans (fixing_mono le subset_rfl))

/-- If `L` acts as a giant on the points `z b`, then also on the cosets of the stabilizer of one of them. -/
theorem isGiant_cosets {Z Ω : Type} [MulAction (Perm V) Z] [Fintype Ω] [DecidableEq Ω] {z : Ω → Z} {a : Ω}
    (injective : z.Injective) (images : ∀ g ∈ L, ∃ b, z b = g • z a) (stabilizes : ∀ g ∈ L, g ∈ A ↔ g • z a = z a)
    (alternating : ∀ σ ∈ alternatingGroup Ω, ∃ g ∈ L, ∀ b, z (σ b) = g • z b) (large : 2 * s.ω ^ 9 ≤ Fintype.card Ω)
    (small : #(cosets L A) ≤ 2 ^ s.ω) : IsGiant s L (cosets L A) := by
  classical
  have same {g h} (hg : g ∈ L) (hh : h ∈ L) : g • (A : Set (Perm V)) = h • (A : Set (Perm V)) ↔ g • z a = h • z a := by
    rw [leftCoset_eq_iff, stabilizes _ (mul_mem (inv_mem hg) hh), mul_smul, inv_smul_eq_iff, eq_comm]
  have reach (b : Ω) : ∃ g ∈ L, g • z a = z b := by
    obtain ⟨σ, even, sends⟩ := alternatingGroup.exists_eqOn (swap a b) (s := {a}) (by linarith [card_singleton a, s.seven_le])
    obtain ⟨g, hg, acts⟩ := alternating σ even
    exact ⟨g, hg, by simp [← acts, sends]⟩
  choose t mem reaches using reach
  -- The point `z b` corresponds to the coset of the elements that take `z a` to it.
  let e : Ω ≃ cosets L A := .ofBijective (fun b => ⟨_, smul_mem_cosets (mem b)⟩) <| by
    refine ⟨fun b c eq => injective (by simpa [same, mem, reaches] using eq), fun ⟨C, coset⟩ => ?_⟩
    obtain ⟨g, hg, rfl⟩ := mem_cosets.1 coset
    simpa [same, mem, reaches, hg] using images g hg
  refine ⟨invariant_cosets, by simpa [Fintype.card_congr e] using large, small, fun σ even => ?_⟩
  obtain ⟨τ, rfl⟩ := e.permCongr.surjective σ
  obtain ⟨g, hg, acts⟩ := alternating τ (by simpa using even)
  refine ⟨g, hg, e.surjective.forall.2 fun b => ?_⟩
  rw [permCongr_apply, symm_apply_apply]
  exact ((same (mem _) (mul_mem hg (mem b))).2 (by rw [mul_smul, reaches, reaches, acts])).trans (mul_smul ..)

end AnyHardCode.Advice
