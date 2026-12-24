import SpnFromLpn.Decoder.Products

/-!
# The first clean segment undoes the damage (Figure 2 and Step 6)

There are `T` segments of `Λ` intervals. The intervals in `s` are damaged, and `Θ I` is the effect of the interval `I` on the
cards. The aim is to make the product of all the effects equal to `g`.
-/

noncomputable section
namespace SpnFromLpn.Decoder
open Finset

variable {Γ : Type} [Group Γ] {T Λ : ℕ} {s : Finset (Fin (T * Λ))} {Θ Θ' : Fin (T * Λ) → Γ} {g g' : Γ} {k : Fin T}

theorem exists_missed {α : Type} {s : Finset α} (few : #s < T) (f : α → Fin T) : ∃ k, ∀ a ∈ s, f a ≠ k := by
  obtain ⟨k, -, h⟩ := exists_mem_notMem_of_card_lt_card (s := s.image f) (t := univ)
    (card_image_le.trans_lt (by simpa using few))
  exact ⟨k, by simpa using h⟩

/-- No interval of the segment `k` is damaged. -/
def Clean (s : Finset (Fin (T * Λ))) (k : Fin T) : Prop := ∀ I ∈ s, block I ≠ k

/-- The product of the damaged intervals in some of the segments. -/
def damage (s : Finset (Fin (T * Λ))) (Θ : Fin (T * Λ) → Γ) (P : Fin T → Prop) : Γ :=
  total fun I => onlyIf (I ∈ s) (onlyIf (P (block I)) (Θ I))

/-- What the decoder of the segment `k` has to compute. Only the first clean segment does anything. -/
def correction (s : Finset (Fin (T * Λ))) (Θ : Fin (T * Λ) → Γ) (g : Γ) (k : Fin T) : Γ :=
  onlyIf (Minimal (Clean s) k) ((damage s Θ (· < k))⁻¹ * g * (damage s Θ (k < ·))⁻¹)

/-- The damage and the correction determine the target. -/
theorem eq_of_correction_eq (first : Minimal (Clean s) k) (same : ∀ I ∈ s, Θ I = Θ' I)
    (h : correction s Θ g k = correction s Θ' g' k) : g = g' := by
  have (P : Fin T → Prop) : damage s Θ P = damage s Θ' P := total_congr fun I => onlyIf_congr fun hI => by rw [same I hI]
  rw [correction, correction, onlyIf_pos first, onlyIf_pos first, this, this] at h
  exact mul_left_cancel (mul_right_cancel h)

/-- The intervals without errors behave as planned. -/
structure Repaired (s : Finset (Fin (T * Λ))) (Θ : Fin (T * Λ) → Γ) (g : Γ) : Prop where
  /-- A segment with an error switches itself off, except in its damaged intervals. -/
  off : ∀ I ∉ s, ¬Clean s (block I) → Θ I = 1
  /-- A clean segment runs its decoder. -/
  runs : ∀ k, Clean s k → (total fun i => Θ (place k i)) = correction s Θ g k

theorem Repaired.idle (h : Repaired s Θ g) (first : Minimal (Clean s) k) {k' : Fin T} (clean : Clean s k') (ne : k' ≠ k) :
    (total fun i => Θ (place k' i)) = 1 :=
  (h.runs k' clean).trans (onlyIf_neg fun first' => ne ((first'.le first.prop).antisymm (first.le first'.prop)))

/-- The deck ends where it should. -/
theorem Repaired.total_eq (h : Repaired s Θ g) (first : Minimal (Clean s) k) : total Θ = g := by
  have side (P : Fin T → Prop) (hk : ¬P k) : damage s Θ P = total fun k => onlyIf (P k) (total fun i => Θ (place k i)) := by
    refine (total_blocks _).trans (total_congr fun k' => ?_)
    by_cases hP : P k'
    · simp only [block_place, onlyIf_pos hP]
      by_cases clean : Clean s k'
      · rw [h.idle first clean fun e => hk (e ▸ hP)]
        exact total_eq_one fun i => onlyIf_neg fun hi => clean _ hi (block_place k' i)
      · refine total_congr fun i => ?_
        by_cases hi : place k' i ∈ s
        · exact onlyIf_pos hi
        · rw [onlyIf_neg hi, h.off _ hi (by rwa [block_place])]
    · simp only [block_place, onlyIf_neg hP, onlyIf_one, total_one]
  rw [total_blocks, total_split _ k, ← side (· < k) (lt_irrefl k), ← side (k < ·) (lt_irrefl k), h.runs k first.prop,
    correction, onlyIf_pos first]
  group

/-- A damaged interval is displaced only by the correction and by the damaged intervals before it. -/
theorem Repaired.before_eq (h : Repaired s Θ g) (h' : Repaired s Θ' g') (first : Minimal (Clean s) k)
    (corrections : correction s Θ g k = correction s Θ' g' k) {I : Fin (T * Λ)} (hI : I ∈ s)
    (same : ∀ J < I, J ∈ s → Θ J = Θ' J) : before Θ I = before Θ' I := by
  have dirty (J : Fin (T * Λ)) (lt : J < I) (hit : ¬Clean s (block J)) : Θ J = Θ' J := by
    by_cases hJ : J ∈ s
    · exact same J lt hJ
    · rw [h.off J hJ hit, h'.off J hJ hit]
  obtain ⟨a, i, rfl⟩ := exists_place I
  rw [before_place, before_place]
  refine congrArg₂ _ (before_congr fun b lt => ?_) (before_congr fun j lt => ?_)
  · by_cases clean : Clean s b
    · by_cases e : b = k
      · rw [h.runs b clean, h'.runs b clean, e, corrections]
      · rw [h.idle first clean e, h'.idle first clean e]
    · exact total_congr fun j => dirty _ (place_lt_place lt j i) (by rwa [block_place])
  · exact dirty _ (place_lt_place_iff.2 lt) fun clean => clean _ hI (by simp)

end SpnFromLpn.Decoder
