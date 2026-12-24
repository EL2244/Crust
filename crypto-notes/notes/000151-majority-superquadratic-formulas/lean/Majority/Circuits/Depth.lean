import Majority.Circuits.Rounds

/-!
# Rounds by depth

Lemma 17.6. A node is determined by 2^r nodes that are r levels lower. We use this twice in each round. The NOT gates of
the next r levels are determined by few nodes that are already monotone, so they have few stages. And few nodes of those
levels determine the NOT gates of r more.
-/

namespace Majority.Circuits
open Complexity Finset

variable {ι κ : Type} [LinearOrder ι] {C : Circuit ι κ} (basis : C.Over andOrNot) {level : Fin C.size → ℕ}
  (graded : ∀ j a i, C.arg j a = .gate i → level i < level j)
include basis graded

theorem exists_determining (d r : ℕ) (Z : Finset (Node C)) (low : ∀ j, .gate j ∈ Z → level j < d + r) :
    ∃ W : Finset (Node C), #W ≤ #Z * 2 ^ r ∧ (∀ j, .gate j ∈ W → level j < d) ∧
      ∀ S T, (∀ u ∈ W, val C u S = val C u T) → ∀ w ∈ Z, val C w S = val C w T := by
  classical
  induction r generalizing Z with
  | zero => exact ⟨Z, by simp, low, fun _ _ => id⟩
  | succ r ih =>
    let reads : Node C → Finset (Node C) := fun | .gate j => univ.image (C.arg j) | w => {w}
    have two (w) : #(reads w) ≤ 2 := by
      cases w with
      | gate j => exact card_image_le.trans (by simpa [GateSet.binary] using binary_of_andOrNot (basis j))
      | _ => simp [reads]
    obtain ⟨W, small, lower, determines⟩ := ih (Z.biUnion reads) fun i hi => by
      obtain ⟨w, hw, hi⟩ := mem_biUnion.1 hi
      cases w with
      | gate j => obtain ⟨a, -, e⟩ := mem_image.1 hi; have := graded j a i e; have := low j hw; omega
      | _ => simp [reads] at hi
    refine ⟨W, small.trans ?_, lower, fun S T same w hw => ?_⟩
    · rw [pow_succ', ← mul_assoc]
      exact Nat.mul_le_mul_right _ (card_biUnion_le_card_mul _ _ _ fun w _ => two w)
    · have h (u) (hu : u ∈ reads w) := determines S T same u (mem_biUnion.2 ⟨w, hw, hu⟩)
      cases w with
      | gate j => exact val_gate_congr C fun a => h _ (mem_image_of_mem _ (mem_univ a))
      | _ => exact h _ (mem_singleton_self _)

theorem exists_determining_notGates (d r : ℕ) :
    ∃ W : Finset (Node C), #W ≤ negations C * 2 ^ r ∧ (∀ w ∈ W, Within {j | level j < d} w) ∧
      ∀ S T, (∀ u ∈ W, val C u S = val C u T) → ∀ w ∈ notNodes C (level · < d + r), val C w S = val C w T := by
  classical
  obtain ⟨W, small, lower, determines⟩ :=
    exists_determining basis graded d r ({j ∈ notGates C | level j < d + r}.image .gate) (by simp)
  refine ⟨W, small.trans (Nat.mul_le_mul_right _ (card_image_le.trans ((card_filter_le _ _).trans card_notGates.le))),
    fun w hw j e => mem_filter.2 ⟨mem_univ j, lower j (e ▸ hw)⟩, ?_⟩
  rintro S T same _ ⟨j, rfl, neg, low⟩
  exact determines S T same _ (mem_image_of_mem _ (mem_filter.2 ⟨mem_notGates.2 neg, low⟩))

/-- **The rounds of Lemma 17.6.** Each takes the NOT gates of the next 2r levels. The bound is `InRounds.no_room`. -/
theorem inRounds_of_depth {r μ : ℕ} (hμ : 0 < μ) (few : negations C * 2 ^ r ≤ μ) (t : ℕ) :
    InRounds C μ t (notNodes C (level · < 2 * t * r)) := by
  have closed (d) : IsSubcircuit C {j | level j < d} := fun j hj a i e =>
    mem_filter.2 ⟨mem_univ i, (graded j a i e).trans (mem_filter.1 hj).2⟩
  induction t with
  | zero => exact .zero fun w ⟨j, _, _, h⟩ => by simp at h
  | succ t ih =>
    rw [show 2 * (t + 1) * r = 2 * t * r + r + r by ring]
    generalize 2 * t * r = d at *
    obtain ⟨W₀, small₀, within₀, determines₀⟩ := exists_determining_notGates basis graded d r
    obtain ⟨W, small, within, determines⟩ := exists_determining_notGates basis graded (d + r) r
    refine ih.succ basis hμ (closed (d + r)) within (small.trans few) (fun lo hi old => ?_) fun lo hi _ new w hw =>
      ⟨val C w lo, fun S lower upper => determines S lo (fun u hu => ((new u hu).eq subset_rfl lower upper).symm) w hw⟩
    -- The stage is the number of ones among the nodes of W₀.
    refine ⟨fun S => #{u ∈ W₀ | val C u S}, fun S => (card_filter_le _ _).trans (small₀.trans few), fun S T lower sub upper => ?_⟩
    have rises : {u ∈ W₀ | val C u S} ⊆ {u ∈ W₀ | val C u T} := fun u hu => by
      rw [mem_filter] at hu ⊢
      exact ⟨hu.1, Bool.le_iff_imp.1 (val_le_of_frozen basis (closed d) sub
        (fun j hj neg => (old _ ⟨j, rfl, neg, (mem_filter.1 hj).2⟩).eq lower sub upper) (within₀ u hu.1)) hu.2⟩
    refine ⟨card_le_card rises, fun same j hj neg => determines₀ S T (fun u hu => ?_) _ ⟨j, rfl, neg, (mem_filter.1 hj).2⟩⟩
    simpa [hu] using Finset.ext_iff.1 (eq_of_subset_of_card_le rises same.ge) u

end Majority.Circuits
