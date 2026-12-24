import Foundations.Bits.Renaming
import Foundations.Bits.Strings
import Foundations.Prob.Indist
import Foundations.Prob.Triangular
import Foundations.Extra

/-! Let each of finitely many subspaces over F2 be assigned to at most one target, and for each target fix a vector
in the sum of its subspaces. Then one member of each subspace can be chosen so that the members assigned to each
target add up to its vector (`exists_sum_eq`). -/

open scoped Classical

noncomputable section

namespace Pke.BiasedNoise.Shift

open Finset

/-- Suppose each index has at most one target. Given, for each target, a member of the sum of the spaces with
that target, these members all arise as sums from a single family of members of the spaces. -/
theorem exists_sum_eq {I T W : Type} [AddCommGroup W] [Module F2 W] (s : Finset I) (V : I → Submodule F2 W)
    (P : T → I → Prop) [∀ t, DecidablePred (P t)] (unique : ∀ i t t', P t i → P t' i → t = t') (y : T → W)
    (hy : ∀ t, y t ∈ ⨆ (i ∈ s) (_ : P t i), V i) :
    ∃ v : I → W, (∀ i, v i ∈ V i) ∧ ∀ t, ∑ i ∈ s with P t i, v i = y t := by
  classical
  have split (t) : ∃ v : ∀ i, V i, ∑ i ∈ s with P t i, (v i : W) = y t := by
    refine Submodule.iSup_induction (motive := fun w => ∃ v : ∀ i, V i, ∑ i ∈ s with P t i, (v i : W) = w) _ (hy t)
      (fun i w hw => ?_) ⟨0, by simp⟩ ?_
    · by_cases hi : i ∈ s ∧ P t i
      · refine ⟨Pi.single i ⟨w, by simpa [hi] using hw⟩, ?_⟩
        exact (sum_eq_single_of_mem i (by simpa using hi) fun j _ hj => by simp [hj]).trans (by simp)
      · exact ⟨0, by simpa [iSup_and', hi, eq_comm] using hw⟩
    · rintro _ _ ⟨v, rfl⟩ ⟨v', rfl⟩
      exact ⟨v + v', by simp [sum_add_distrib]⟩
  choose v hv using split
  refine ⟨fun i => if h : ∃ t, P t i then v h.choose i else 0, fun i => ?_, fun t => Eq.trans ?_ (hv t)⟩
  · beta_reduce
    split_ifs
    exacts [(v _ i).2, zero_mem _]
  · refine sum_congr rfl fun i hi => ?_
    have h : ∃ t, P t i := ⟨t, (mem_filter.1 hi).2⟩
    exact (dite_eq_left h).trans (by rw [unique i _ t h.choose_spec (mem_filter.1 hi).2])

end Pke.BiasedNoise.Shift
