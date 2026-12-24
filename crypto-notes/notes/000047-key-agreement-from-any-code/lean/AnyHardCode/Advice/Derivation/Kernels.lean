import AnyHardCode.Advice.Derivation.Covers
import AnyHardCode.Advice.Derivation.Premises
import AnyHardCode.Advice.Derivation.Transitivity

/-! # The kernel of each action covers the labels

For a small action this is among the premises. The kernel of a giant has a huge index, and the premises only fix few of its
points. But `fixPoints` lets us fix either half of the points, and the stabilizers of the two halves normalize each other. -/

noncomputable section
namespace AnyHardCode.Advice
open Complexity Equiv Finset PermGroups
open scoped Pointwise

variable {V X : Type} [Fintype V] [DecidableEq V] [Coded V] [MulAction (Perm V) X] [Finite X] [Coded X]
  {s : Scale V} {H R M : Subgroup (Perm V)} {Λ : Finset (Perm V)}

namespace LocalAction

/-- The first half of the points, or the rest. -/
@[efficient] def half (action : LocalAction s M) (first : Bool) : Finset (Set (Perm V)) :=
  let front := Derivation.firstOf action.points (#action.points / 2)
  if first then front else action.points \ front

variable (action : LocalAction s M) (first : Bool)

theorem half_subset : action.half first ⊆ action.points := by
  cases first
  exacts [sdiff_subset, fun p mem => mem_sorted.1 (List.mem_of_mem_take (List.mem_toFinset.1 mem))]

theorem card_half : #(action.half first) ≤ (#action.points + 1) / 2 := by
  have front : #(action.half true) = #action.points / 2 := by
    simp [half, Derivation.firstOf, List.toFinset_card_of_nodup (nodup_sorted _).take, Nat.div_le_self]
  have rest : #(action.half false) = #action.points - #(action.half true) := card_sdiff_of_subset (action.half_subset true)
  cases first <;> omega

theorem half_not : action.half (!first) = action.points \ action.half first := by
  cases first
  exacts [(Finset.sdiff_sdiff_eq_self (action.half_subset true)).symm, rfl]

theorem isMeet_halves :
    IsMeet M (fixing action.group (action.half true)) (fixing action.group (action.half false)) action.kernel := by
  have normal (first : Bool) :
      fixing action.group (action.half first) ≤ .normalizer (fixing action.group (action.half !first)) :=
    le_normalizer_fixing fixing_le <| action.half_not first ▸
      (action.invariant.mono fixing_le).sdiff fun g fixes p mem => by rwa [(mem_fixing.1 fixes).2 p mem]
  refine ⟨fixing_le.trans action.isLocal.le, fixing_le.trans action.isLocal.le, normal true, normal false, ?_⟩
  rw [← fixing_union]
  exact congrArg _ (union_sdiff_of_subset (action.half_subset true))

end LocalAction

namespace Covers

/-- The kernel of a giant, from its two halves. -/
def ofGiant (x : X) (labels : AreLabels s H R M Λ) (action : LocalAction s M) (giant : IsGiant s action.group action.points) :
    claims x (premises s H M) ⊢ covers x R Λ action.kernel :=
  let ofHalf (first : Bool) := ofCosets x R (fixing action.group (action.half first)) fun t : Λ =>
    both (.refl _) (Claim.ofMem x _ (t.1 • (action.group : Set (Perm V))) <| by
      simpa using giant_mem_premises giant (empty_subset _) (Nat.zero_le _) (labels.mem t t.2)) ≫
    fixPoints s x (premises s H M) action.group action.points giant
      (fun _ subset few _ mem => giant_mem_premises giant subset few (labels.le (action.isLocal.le mem)))
      t.1 (action.half first) (action.half_subset first) (by grind [action.card_half first, giant.large])
  both (ofHalf true) (ofHalf false) ≫ intersect x labels _ _ _ action.isMeet_halves

efficient ofGiant by
  have := ptime_premises hs hH hM labels
  have : PTime (ext e fun _ => Bool) fun p => fixing (action p.1).group ((action p.1).half p.2) :=
    .fixing_of_subset (Γ := fun p => (action p.1).points) .cosets (by by_parts) (by by_parts) (by by_parts)
      (fun p => (action p.1).invariant) fun p => (action p.1).half_subset p.2
  by_parts

open Classical in
/-- The kernel of any action. -/
def ofAction (x : X) (labels : AreLabels s H R M Λ) (action : LocalAction s M) :
    claims x (premises s H M) ⊢ covers x R Λ action.kernel :=
  if giant : IsGiant s action.group action.points then ofGiant x labels action giant
  else ofCosets x R action.kernel fun t => Claim.ofMem x _ _ (kernel_mem_premises giant (labels.mem t t.2))

efficient ofAction by
  have := ptime_premises hs hH hM labels
  by_parts

end Covers

end AnyHardCode.Advice
