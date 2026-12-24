import CommitFirst.WireDecoder
/-! The decoder of the proof's bytes refuses when a count runs out, and an answer does not change at a larger count. -/
namespace CommitFirst.StepBounds
open ByteVerifier
theorem clip_more (h) : ∀ n m p r, (clip n p).run h = some r → n ≤ m → (clip m p).run h = some r
  | n, m, .ret _, _, e, _ => by cases n <;> cases m <;> exact e
  | 0, _, .ask .., _, e, _ => by cases e
  | n + 1, m + 1, .ask z k, r, e, l => by
    simp only [clip] at e ⊢; split at e
    · rw [if_pos ‹_›]; exact clip_more h n m _ r e (by omega)
    · cases e
theorem seek_more (h z g k) : ∀ n m i r, (seek z g n i k).run h = some r → n ≤ m → (seek z g m i k).run h = some r
  | 0, _, _, _, e, _ => by cases e
  | n + 1, m + 1, i, r, e, l => by
    simp only [seek, OP.run] at e ⊢; split at e
    · rwa [if_pos ‹_›]
    · rw [if_neg ‹_›]; exact seek_more h z g k n m _ r e (by omega)
end CommitFirst.StepBounds
