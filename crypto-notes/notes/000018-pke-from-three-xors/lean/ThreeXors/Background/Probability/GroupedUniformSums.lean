import Mathlib
import ThreeXors.Background.Arithmetic.GroupedSumsOfSubspaces

/-! Independent uniform elements of subspaces are added up in disjoint groups, and each total is shifted by a fixed
element of the sum of its group's subspaces. The totals are independent and uniform in these sums (`law_sums`), and
are also independent of the elements that belong to no group (`law_free_sums`). -/

open scoped Classical

noncomputable section

namespace Pke.IndependentFactors.Shift

open Finset

variable {I T W : Type} [Fintype I] [Finite T] [DecidableEq T] [AddCommGroup W] [Module F2 W] [Finite W]
  (V : I → Submodule F2 W) (target : I → Option T) {S : T → Submodule F2 W}
  (hS : ∀ t, S t = ⨆ (i) (_ : target i = some t), V i)
include hS

/-- Independent uniform elements of the spaces `V i` are added up in groups, where `target i` is the group of i, if it
has one, and `S t` is the sum of the spaces in the group t. Even after fixed shifts within the `S t`, the totals are
uniform, and independent of each other and of the elements that have no group. -/
theorem law_free_sums {c : T → W} (hc : ∀ t, c t ∈ S t) :
    (law fun x : ∀ i, V i => (fun i : {i // target i = none} => (x i : W),
      fun t => ∑ i with target i = some t, (x i : W) + c t)) =
    law fun p : (∀ i : {i // target i = none}, V i) × ∀ t, S t => (fun i => (p.1 i : W), fun t => (p.2 t : W)) := by
  classical
  -- Without the shifts, both sides are additive maps of uniform elements, and they have the same image.
  have sums : (law fun x : ∀ i, V i => (fun i : {i // target i = none} => (x i : W),
      fun t => ∑ i with target i = some t, (x i : W))) =
      law fun p : (∀ i : {i // target i = none}, V i) × ∀ t, S t => (fun i => (p.1 i : W), fun t => (p.2 t : W)) := by
    refine law_eq_of_range_eq (.mk' _ fun x x' => Prod.ext rfl (funext fun t => sum_add_distrib))
      (.mk' _ fun _ _ => rfl) (AddSubgroup.ext fun y => ⟨?_, ?_⟩)
    · rintro ⟨x, rfl⟩
      refine ⟨(fun i => x i, fun t => ⟨_, sum_mem fun i hi => ?_⟩), rfl⟩
      exact hS t ▸ (le_iSup₂ (f := fun i (_ : target i = some t) => V i) i (mem_filter.1 hi).2) (x i).2
    · rintro ⟨⟨u, y⟩, rfl⟩
      obtain ⟨v, mem, hv⟩ := BiasedNoise.Shift.exists_sum_eq univ V (fun t i => target i = some t)
        (fun i t t' h h' => Option.some.inj (h.symm.trans h')) (fun t => y t) fun t => by simp [← hS]
      refine ⟨fun i => if h : target i = none then u ⟨i, h⟩ else ⟨v i, mem i⟩,
        Prod.ext (funext fun i => by simp [i.2]) (funext fun t => (sum_congr rfl fun i hi => ?_).trans (hv t))⟩
      simp [(mem_filter.1 hi).2]
  -- The uniform totals absorb the shifts.
  refine (law_comp_congr sums fun y => (y.1, fun t => y.2 t + c t)).trans ?_
  exact law_comp_snd (fun _ => law_add_right fun t => (⟨c t, hc t⟩ : S t))
    fun p : (∀ i : {i // target i = none}, V i) × ∀ t, S t => (fun i => (p.1 i : W), fun t => (p.2 t : W))

/-- The shifted totals of the groups are independent and uniform in the spaces `S t`. -/
theorem law_sums {c : T → W} (hc : ∀ t, c t ∈ S t) :
    (law fun (x : ∀ i, V i) t => ∑ i with target i = some t, (x i : W) + c t) =
      law fun (y : ∀ t, S t) t => (y t : W) :=
  (law_comp_congr (law_free_sums V target hS hc) Prod.snd).trans (law_snd fun (y : ∀ t, S t) t => (y t : W))

end Pke.IndependentFactors.Shift
