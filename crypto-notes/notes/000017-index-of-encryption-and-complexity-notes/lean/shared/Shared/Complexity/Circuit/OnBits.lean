import Shared.Complexity.Circuit.Boolean

/-! Proves that a function between bit-encoded types with a circuit of size s is implemented on encodings by a
function on bit vectors with a circuit of the same size. -/

noncomputable section

namespace Complexity

theorem HasCirc.exists_on_bits {α β : Type} [Bits α] [Bits β] {f : α → β} {s : ℕ} (h : HasCirc f s) :
    ∃ F : (Idx α → F2) → Idx β → F2, HasCirc F s ∧ ∀ x, F (bits x) = bits (f x) := by
  obtain ⟨n, hn, S, hS, hf⟩ := h
  have key : ∃ T, AddGates (inputs (Idx α → F2)) n T ∧ ∀ u ∈ S, ∃ v ∈ T, ∀ x, u x = v (bits x) := by
    clear hf hn
    induction hS with
    | start =>
      refine ⟨_, .start, ?_⟩
      rintro _ (⟨i, rfl⟩ | ⟨c, rfl⟩)
      exacts [⟨_, bit_mem_inputs (α := Idx α → F2) (Sigma.mk i ()), fun _ => rfl⟩,
        ⟨_, const_mem_inputs c, fun _ => rfl⟩]
    | gate op _ ha hb ih =>
      obtain ⟨T, hT, h⟩ := ih
      obtain ⟨a, ha, ea⟩ := h _ ha
      obtain ⟨b, hb, eb⟩ := h _ hb
      refine ⟨_, hT.gate op ha hb, ?_⟩
      rintro u (rfl | hu)
      · exact ⟨_, Set.mem_insert _ _, fun x => congrArg₂ op (ea x) (eb x)⟩
      · exact (h u hu).imp fun _ => .imp_left (Set.mem_insert_of_mem _)
  obtain ⟨T, hT, h⟩ := key
  choose v hv e using fun j => h _ (hf j)
  exact ⟨fun y j => v j y, ⟨n, hn, T, hT, fun j => hv j.1⟩, fun x => funext fun j => (e j x).symm⟩

end Complexity
