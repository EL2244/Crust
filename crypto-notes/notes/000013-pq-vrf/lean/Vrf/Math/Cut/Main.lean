import Vrf.Math.Cut.Proof.Restrict
import Vrf.Math.Chains.Main
import Mathlib.Order.Extension.Linear
/-! # The lemma on cuts, and its forms for slots in any order, in order and in a partial order

Slot i has a node `v i`, a root `r i` in R, and a set `S i` that opens the root down to `v i`. -/
namespace Vrf.Math.Cut
open Finset
variable {V ι : Type} [DecidableEq V] [Fintype ι] {inp : V → Finset V} {k T : ℕ}

/-- If sets that contain no `v j` open one root down to each of n distinct nodes `v i`, then n ≤ 2 ^ (k - 1). -/
theorem cut (r : V) (v : ι → V) (hv : Function.Injective v) (S : ι → Finset V)
    (h : ∀ i, Opens inp k r (v i) (S i)) (hno : ∀ i j, v j ∉ S i) : Fintype.card ι ≤ 2 ^ (k - 1) :=
  cut_any r v hv S h hno

variable (R : Finset V) (r v : ι → V) (hr : ∀ i, r i ∈ R) (hv : Function.Injective v) (S : ι → Finset V)
  (h : ∀ i, Opens inp k (r i) (v i) (S i))
include hr hv h

theorem any_order (hno : ∀ i j, v j ∉ S i) : Fintype.card ι ≤ R.card * 2 ^ (k - 1) :=
  by_class univ R r (fun i _ => hr i) r v hv S h fun i _ j _ e => ⟨e, hno i j⟩

/-- `S i` has at most T nodes and contains no later `v j`, and no `v j` is a root. -/
theorem in_order [LinearOrder ι] (hR : ∀ j, v j ∉ R) (later : ∀ i j, i < j → v j ∉ S i) (hT : ∀ i, (S i).card ≤ T) :
    Fintype.card ι ≤ R.card * T * 2 ^ (k - 1) := by
  have own : ∀ i, v i ∉ S i := fun i => (mem_sdiff.1 (h i).among).2
  obtain ⟨c, hc⟩ := Chains.greedy (T := T) (fun i => univ.filter (v · ∈ S i))
    (fun i j hj => lt_of_not_ge fun le => le.lt_or_eq.elim (fun l => later i j l (mem_filter.1 hj).2)
      fun e => own j (e ▸ (mem_filter.1 hj).2))
    fun i => by
      rw [← card_image_of_injective _ hv]
      refine lt_of_lt_of_le (card_lt_card ⟨fun x hx => ?_, fun s => ?_⟩) (hT i)
      · obtain ⟨j, hj, rfl⟩ := mem_image.1 hx
        exact (mem_filter.1 hj).2
      · obtain ⟨j, -, e⟩ := mem_image.1 (s (h i).root)
        exact hR j (e ▸ hr i)
  have := by_class univ (R ×ˢ univ) (fun i => (r i, c i)) (fun i _ => by simp [hr i]) r v hv S h fun i _ j _ e =>
    ⟨(Prod.mk.inj e).1, fun hj => hc i j (mem_filter.2 ⟨mem_univ j, hj⟩) (Prod.mk.inj e).2.symm⟩
  simpa using this

/-- `S i` may contain `v j` only if j ≤ i. Then, with N slots and P roots, both the width and N / T are at most P · 2 ^ (k - 1). -/
theorem partial_order [PartialOrder ι] (hR : ∀ j, v j ∉ R) (below : ∀ i j, v j ∈ S i → j ≤ i)
    (hT : ∀ i, (S i).card ≤ T) :
    Chains.WidthLe ι (R.card * 2 ^ (k - 1)) ∧ Fintype.card ι ≤ R.card * T * 2 ^ (k - 1) := by
  refine ⟨fun A hA => by_class A R r (fun i _ => hr i) r v hv S h fun i hi j hj e => ⟨e, fun hm => ?_⟩, ?_⟩
  · by_cases n : j = i
    · exact (mem_sdiff.1 (h i).among).2 (n ▸ hm)
    · exact hA hj hi n (below i j hm)
  · letI : Fintype (LinearExtension ι) := ‹Fintype ι›
    exact in_order (ι := LinearExtension ι) R r v hr hv S h hR
      (fun i j l hm => absurd (toLinearExtension.monotone (below i j hm)) (not_le.2 l)) hT
end Vrf.Math.Cut
