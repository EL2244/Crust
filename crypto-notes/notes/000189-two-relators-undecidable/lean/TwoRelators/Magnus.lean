import Shared.Complexity.Computability.Partrec
import TwoRelators.Magnus.Roots
import TwoRelators.Magnus.ZeroExponent

/-!
# Magnus's theorem: one relator is not enough

A group with at most one relator has a solvable word problem (Magnus, 1932). The paper cites this result. We prove it,
so that "the minimum is two" needs no hypothesis.

The proof is the induction on the length of the relator that is found in Lyndon and Schupp, *Combinatorial Group Theory*,
Section IV.5. It shows that words can be rewritten into every subgroup that omits a letter of the relator (`IsSolved`).
-/

namespace TwoRelators

open Complexity

namespace Magnus

variable {X : Type} [Coded X] [DecidableEq X]

/-- **The Freiheitssatz, and the membership problem for Magnus subgroups.** -/
theorem isSolved (r : FreeGroup X) : IsSolved r := by
  induction hn : r.norm using Nat.strong_induction_on generalizing X with | _ n ih
  -- Marking the levels of a letter `a` of `r` gives a shorter relator, even if powers of `a` are inserted first.
  have step {a : X} (ha : a ∈ support r) (θ : FreeGroup X →* FreeGroup X) (hθ : ∀ x, mark a (θ (.of x)) = mark a (.of x))
      (zero : height a (θ r) = 0) : IsSolved (θ r) :=
    isSolved_of_height_zero zero fun _ => ih _ ((norm_move_le _ _).trans_lt (hn ▸ norm_mark_lt a θ hθ ha)) _ rfl
  intro z hz
  by_cases hm : height z r = 0
  · exact step hz (.id _) (fun _ => rfl) hm z hz
  by_cases one : support r ⊆ {z}
  · exact rewrites_of_one_letter one
  obtain ⟨a, ha, ne⟩ := Set.not_subset.1 one
  exact .of_balance ne hm (step ha (balance a z r) mark_balance_of (height_balance_self ne) z (mem_support_balance ne hm))

/-- The word problem for one relator, on any set of generators that an algorithm can read. -/
theorem isDecidable_residue_eq_one (r : FreeGroup X) : IsDecidable {g | residue r g = 1} := by
  obtain empty | ⟨z, hz⟩ := (support r).eq_empty_or_nonempty
  · obtain ⟨u, hu, e⟩ := support_subset_iff.1 empty.subset
    have : r = 1 := map_eq_one_of_isConj (.id _) e (by simpa [span] using hu)
    exact .congr (A := {g | g = 1}) (by computable) fun g =>
      ⟨map_eq_of_residue_eq (h := 1) (.id _) this, fun (e : g = 1) => e ▸ map_one (residue r)⟩
  · obtain ⟨f, hf, sound, complete⟩ := isSolved r z hz
    exact .congr (A := {g | f g = 1}) (by computable) fun g =>
      ⟨complete g 1 (one_mem _), fun (e : f g = 1) => (sound g).symm.trans (e ▸ map_one _)⟩

end Magnus

open Magnus in
/-- **Magnus's theorem.** A finite presentation with at most one relator has a solvable word problem. -/
theorem magnus {k : ℕ} (R : List (Word k)) (h : R.length ≤ 1) : ComputablePred (· ∈ wordProblem R) := by
  obtain ⟨r, hr⟩ : ∃ r, Subgroup.normalClosure (FreeGroup.mk '' {w | w ∈ R}) = Subgroup.normalClosure {r} := by
    obtain _ | ⟨w, _ | _⟩ := R
    · exact ⟨1, le_antisymm (Subgroup.normalClosure_le_normal (by simp)) (Subgroup.normalClosure_le_normal (by simp))⟩
    · exact ⟨.mk w, by simp⟩
    · simp at h
  rw [computablePred_iff_isDecidable]
  refine (isDecidable_residue_eq_one r).of_reduces ⟨FreeGroup.mk, by computable, fun w => ?_⟩
  exact PresentedGroup.mk_eq_one_iff.trans (hr ▸ PresentedGroup.mk_eq_one_iff.symm)

end TwoRelators
