import AnyHardCode.Advice.Derivation.Giant.Stages
import AnyHardCode.Advice.Groups.Giants

/-! # Fixing the points of a giant

This is Step 1 of the paper. A group that is `t`-fold transitive, for a polylogarithmic `t`, contains the alternating group. The
folder `Giant` has a short derivation of as much of this as we need.

1. `Moves`: claims that prescribe the images of a few points.
2. `Free`: in a set of `t + i` points, the symmetries can permute all but `c i` at will.
3. `Exchange` and `Exceptions`: the number of exceptions would have to grow geometrically with `i`, so it is zero for `i = 3`.
4. `Stages`: hence the symmetries stay `t`-fold transitive while one point after another is fixed.

Here we apply it to a group that permutes a set of cosets. -/

noncomputable section
namespace AnyHardCode.Advice
open Complexity Equiv Finset PermGroups
open scoped Pointwise Classical

variable {V X : Type} [Fintype V] [DecidableEq V] [Coded V] [MulAction (Perm V) X] [Finite X] [Coded X]

namespace IsGiant
variable {s : Scale V} {L : Subgroup (Perm V)} {S : Finset (Set (Perm V))} (giant : IsGiant s L S) (x : X)

/-- The group `L` acting on the points `S`, as a setting for the derivation. -/
def setting : Giant where
  V := V
  X := X
  Ω := S
  scale := s
  card_le := (Fintype.card_coe S).trans_le giant.small
  x := x
  graph := (L.subtype.prod giant.invariant.toPermHom).range

theorem mem_agreeing {g : Perm S} {W : Finset S} {l : Perm V} :
    l ∈ (giant.setting x).agreeing g W ↔ l ∈ L ∧ ∀ p ∈ W, l • p.1 = (g p).1 := by
  have acts (l : L) (p : S) : (giant.invariant.toPermHom l p).1 = l.1 • p.1 := restrictTo_apply (giant.invariant _ l.2) p
  refine ⟨?_, fun ⟨mem, agrees⟩ => ⟨_, ⟨⟨l, mem⟩, rfl⟩, fun p hp => Subtype.ext ((acts _ p).trans (agrees p hp))⟩⟩
  rintro ⟨σ, ⟨l, ⟨⟩⟩, agrees⟩
  exact ⟨l.2, fun p mem => (acts l p).symm.trans congr($(agrees p mem).1)⟩

efficient setting by
  have agreeing : PTime (ext e fun a => Perm (S a) × Finset (S a)) fun p => transporter (L p.1 : Set (Perm (V p.1)))
      (p.2.2.image Subtype.val) fun q => if mem : q ∈ S p.1 then (p.2.1 ⟨q, mem⟩).1 else q :=
    .transporter_of_bound (Γ := fun p : Σ _, _ => S p.1) .cosets (by by_parts) (by by_parts) (by by_parts)
      (fun _ => isCoset_coe _) (PTime.pbound (by by_parts))
      fun p l mem => forall_mem_image.2 fun q _ => (giant p.1).invariant l mem q.1 q.2
  refine ⟨hV, hX, .coeFinset hS, actionX, hs, hx, agreeing.congr fun p => Set.ext fun l => ?_⟩
  refine ((giant p.1).mem_agreeing (x p.1) (g := p.2.1) (W := p.2.2)).trans ?_
  simp only [mem_transporter, forall_mem_image, coe_mem, dite_eq_left, SetLike.mem_coe]

theorem agreeing_one (W : Finset S) : (giant.setting x).agreeing 1 W = (fixing L (W.image Subtype.val) : Set (Perm V)) := by
  refine Set.ext (α := Perm V) fun l => (giant.mem_agreeing x (g := 1)).trans ?_
  simp only [SetLike.mem_coe, PermGroups.mem_fixing, forall_mem_image, Perm.one_apply]

/-- In a giant, some mask agrees with any injection of a few points. So the premises are cosets of stabilizers. -/
theorem exists_agreeing_eq (g : Perm S) (W : Finset S) (few : #W ≤ s.ω ^ 8) :
    ∃ l ∈ L, (giant.setting x).agreeing g W = l • (fixing L (W.image Subtype.val) : Set (Perm V)) := by
  have room : 2 * s.ω ^ 8 ≤ s.ω ^ 9 := (giant.setting x).two_mul_degree_le
  obtain ⟨σ, even, agrees⟩ := alternatingGroup.exists_eqOn g (s := W)
    (by linarith [Fintype.card_coe S, giant.large, pow_pos s.ω_pos 8])
  obtain ⟨l, mem, induces⟩ := giant.alternating even
  have lift := (giant.mem_agreeing x (g := g) (W := W)).2 ⟨mem, fun p hp => by rw [← induces, agrees p hp]⟩
  exact ⟨l, mem, (Giant.agreeing_eq_smul lift).trans (congrArg _ (giant.agreeing_one x W))⟩

end IsGiant

/-- If the symmetries in a giant are `ω ^ 8`-fold transitive, then they can fix all but `ω ^ 9` of its points. -/
@[efficient] def fixPoints (s : Scale V) (x : X) (𝓔 : Finset (Set (Perm V))) (L : Subgroup (Perm V)) (S : Finset (Set (Perm V)))
    (giant : IsGiant s L S) (premises : ∀ B ⊆ S, #B ≤ s.ω ^ 8 → ∀ g ∈ L, g • (fixing L B : Set (Perm V)) ∈ 𝓔) (y : Perm V)
    (F : Finset (Set (Perm V))) (subset : F ⊆ S) (room : #F + s.ω ^ 9 ≤ #S) :
    claims x 𝓔 ⋏ claim x (y • (L : Set (Perm V))) ⊢ claim x (y • (fixing L F : Set (Perm V))) :=
  let fixed : Finset S := {p | p.1 ∈ F}
  have same : fixed.image Subtype.val = F := by ext; simpa [fixed] using @subset _
  have large : #fixed + s.ω ^ 9 ≤ Fintype.card S := by
    rwa [← card_image_of_injective _ Subtype.val_injective, same, Fintype.card_coe]
  have given (g : Perm S) (W : Finset S) (few : #W ≤ s.ω ^ 8) : ((giant.setting x).agreeing g W : Set (Perm V)) ∈ 𝓔 := by
    obtain ⟨l, mem, eq⟩ := giant.exists_agreeing_eq x g W few
    exact eq ▸ premises _ (by grind) (card_image_le.trans few) l mem
  have carried (W : Finset S) (K : Subgroup (Perm V)) (eq : fixing L (W.image Subtype.val) = K) :
      (giant.setting x).carried y W = claim x (y • (K : Set (Perm V))) :=
    eq ▸ congrArg (fun E : Set (Perm V) => claim x (y • E)) (giant.agreeing_one x W)
  ((giant.setting x).fixAll 𝓔 y fixed large given).cast (congrArg (claims x 𝓔 ⋏ ·) (carried ∅ L (by simp [fixing])))
    (carried fixed _ (congrArg _ same))

end AnyHardCode.Advice
