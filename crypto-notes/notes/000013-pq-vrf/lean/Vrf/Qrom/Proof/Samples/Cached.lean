import Vrf.Qrom.Proof.Samples.Counts
/-! # Samples: the cache keeps its size -/
namespace Vrf.Qrom.Samples
open Classical Finset Sum
theorem cached_holds : Cached := by
  intro X _ n m r cells
  refine ⟨fun κ h => ?_, fun full x => ⟨?_, fun t i => by rw [full_trade]⟩⟩
  · have e := (mem_filter.1 h).2.1
    refine (congrArg card (?_ : _ = univ.map Function.Embedding.inr)).trans (by simp)
    ext c
    rcases c with c | c <;> simp [Option.isSome_iff_ne_none, e]
  · unfold flip
    cases h : ends full x with
    | none => rfl
    | some e =>
      obtain ⟨c, -, -, -, -, he⟩ := ends_some h
      have k (a b : X ⊕ Fin n) : cells (full ∘ Equiv.swap (inl a) (inl b)) = cells full :=
        card_equiv (Equiv.swap a b) fun c => by simp [inl_injective.map_swap]
      rcases he with rfl | rfl <;> exact k _ _
end Vrf.Qrom.Samples
