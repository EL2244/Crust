import BraidConjugacy.Tubes.Solve
import BraidConjugacy.Tubes.Recursion
import BraidConjugacy.Braids.Time
import BraidConjugacy.Counting.Compare

/-!
# One call of the algorithm takes polynomial time

The algorithm checks everything that the outer algorithm tells it. All these tests come down to the word problem.
-/

noncomputable section

namespace BraidConjugacy

open FreeGroup Finset Complexity

namespace Frame

variable {n : ℕ} {T : Frame} {w : Word}

/-- Whether a braid acts only inside the tubes: nothing is left when its interior braids are undone. -/
def isInside (T : Frame) (w : Word) : Bool := sameBraid (T.hollow w) []

theorem Valid.isInside_iff (hT : T.Valid n) : T.isInside w ↔ braid w ∈ T.inside n := by
  have := hT.inv_mul_hollow w
  rw [isInside, sameBraid_iff, braid_nil]
  exact ⟨fun e => by simpa [e] using this,
    fun h => hT.eq_one_of_delete (by simpa using mul_mem h this) fun _ => hT.delete_hollow w⟩

@[polytime] theorem polyTime_isInside : PolyTime fun x : Frame × Word => x.1.isInside x.2 := by
  unfold isInside; polytime

/-- A braid permutes the tubes if conjugation by it, and by its inverse, keeps each crossing within a tube inside the
tubes. -/
theorem Valid.mem_preserving_iff (hT : T.Valid n) (hw : braid w ∈ Br 0 n) : braid w ∈ T.preserving n ↔
    ∀ u ∈ [w, invRev w], ∀ i < n, i + 1 ∉ T.2 → T.isInside (u ++ (T.1 ++ [(i, true)] ++ invRev T.1) ++ invRev u) := by
  have (β : Braid) : (∀ p ∈ T.inside n, β * p * β⁻¹ ∈ T.inside n) ↔
      ∀ i < n, i + 1 ∉ T.2 → β * (braid T.1 * σ i * (braid T.1)⁻¹) * β⁻¹ ∈ T.inside n :=
    hT.inside_le_iff (H := (T.inside n).comap (MulAut.conj β).toMonoidHom)
  have inv := this (braid w)⁻¹
  rw [inv_inv] at inv
  rw [mem_preserving, mapsTubes_iff, this, inv]
  simp [hw, hT.isInside_iff, braid_cons, mul_assoc]

@[polytime] theorem polyDecidable_preserving :
    PolyDecidable {x : ℕ × Frame × Word | x.2.1.Valid x.1 ∧ braid x.2.2 ∈ x.2.1.preserving x.1} := by
  have (n : ℕ) (T : Frame) (w : Word) : T.Valid n ∧ braid w ∈ T.preserving n ↔
      T.Valid n ∧ sameBraid (deleteWord (range n) w) w ∧ ∀ u ∈ [w, invRev w], ∀ i < n, i + 1 ∉ T.2 →
        T.isInside (u ++ (T.1 ++ [(i, true)] ++ invRev T.1) ++ invRev u) := by
    rw [sameBraid_iff, braid_deleteWord]
    exact and_congr_right fun hT => ⟨fun h => ⟨delete_range h.mem, (hT.mem_preserving_iff h.mem).1 h⟩,
      fun ⟨e, h⟩ => (hT.mem_preserving_iff (by simpa [e] using delete_mem (range n) (braid w))).2 h⟩
  simp only [this]
  polytime

end Frame

namespace Problem

@[polytime] theorem polyTime_transversal : PolyTime fun x : Problem × Finset ℕ => x.1.transversal x.2 := by
  have bound : PBound enc fun x : Problem × Finset ℕ => x.1.1 + 1 := by polytime
  have small := smallIf_image (SmallIf.list bound (.mem (l := fun x => x.1.2) (by polytime)))
    (g := fun fs : List (Word × Word) => (fs.flatMap (·.1), fs.flatMap (·.2))) (by polytime)
  refine PTime.polyTime <| .iterate_of_invariant (.list bound small) (fun x i le => ?_) (by unfold explore; polytime)
    (by polytime) (.const _)
  have h := explored x.1 x.2 i
  have short := h.length_le.trans (Nat.succ_le_succ le)
  exact ⟨short, fun v hv => (h.product v hv).imp fun _ h => ⟨⟨h.1.1.le.trans short, h.1.2⟩, h.2⟩⟩

@[polytime] theorem polyTime_orbit : PolyTime fun x : Problem × Finset ℕ => x.1.orbit x.2 := by unfold orbit; polytime

@[polytime] theorem polyTime_path : PolyTime fun x : Problem × Finset ℕ × Finset ℕ => x.1.path x.2.1 x.2.2 := by
  unfold path; polytime

@[polytime] theorem polyTime_representative : PolyTime fun x : Problem × Finset ℕ => x.1.representative x.2 := by
  unfold representative; polytime

@[polytime] theorem polyTime_contents : PolyTime fun x : Problem × Finset ℕ × Finset ℕ => x.1.contents x.2.1 x.2.2 := by
  unfold contents roundTrip; polytime

@[polytime] theorem polyTime_period : PolyTime fun x : ℕ × Word × Finset ℕ => period x.1 x.2.1 x.2.2 := by
  unfold period; polytime

@[polytime] theorem polyTime_steps : PolyTime fun x : ℕ × Choice × Finset ℕ => x.2.1.steps x.1 x.2.2 := by
  unfold Choice.steps
  exact (PTime.modBinary (n := fun x : ℕ × Choice × Finset ℕ => period x.1 x.2.1.2.1 x.2.2) (by polytime) (by polytime)
    fun _ => Nat.succ_pos _).polyTime

@[polytime] theorem polyTime_comparedFor :
    PolyTime fun x : Problem × Choice × Finset ℕ => x.1.comparedFor x.2.1 x.2.2 := by
  unfold comparedFor Choice.target; polytime

@[polytime] theorem polyTime_wrapping :
    PolyTime fun x : Problem × Frame × Choice × ℕ × ℕ => x.1.wrapping x.2.1 x.2.2.1 x.2.2.2 := by
  simp only [wrapping]; polytime

@[polytime] theorem polyTime_exponent :
    PolyTime fun x : ℕ × Frame × TubePairs × Word × Word => exponent x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2 := by
  unfold exponent cycleCondition; polytime

@[polytime] theorem polyTime_follow :
    PolyTime fun x : Problem × (Finset ℕ × Finset ℕ) × Finset ℕ => x.1.follow x.2.1 x.2.2 := by unfold follow; polytime

@[polytime] theorem polyTime_partner : PolyTime fun x : Problem × Frame × Frame × TubePairs × Finset ℕ =>
    x.1.partner x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2 := by
  have : PolyDecidable {x : Problem × Frame × Frame × Finset ℕ × Finset ℕ | x.1.MayMatch x.2.1 x.2.2.1 x.2.2.2} := by
    have (I : Problem) (T T' : Frame) (k : Finset ℕ × Finset ℕ) : I.MayMatch T T' k ↔
        k.1 ∈ T.tubes ∧ I.representative k.1 = k.1 ∧ #k.2 = #k.1 ∧ I.follow k k.1 = k.2 ∧
          (∀ B ∈ I.orbit k.1, I.follow k B ∈ T'.tubes) ∧
          (∀ f ∈ I.2, ∀ B ∈ I.orbit k.1, I.follow k (braid f.1 • B) = braid f.2 • I.follow k B) ∧
          ∀ B ∈ I.orbit k.1, ∀ C ∈ I.orbit k.1, I.follow k B = I.follow k C → B = C :=
      ⟨fun ⟨a, b, c, d, e, f, g⟩ => ⟨a, b, c, d, e, f, g⟩, fun ⟨a, b, c, d, e, f, g⟩ => ⟨a, b, c, d, e, f, g⟩⟩
    simp only [this]
    polytime
  have := Auction.polyTime_matching (α := Finset ℕ) (β := Finset (Finset ℕ))
  unfold partner pairFor matchedPairs edges edge
  polytime

end Problem

namespace OuterAlgorithm

variable (O : OuterAlgorithm)

theorem polyDecidable_splits : PolyDecidable {I | O.Splits I} := by
  have (I : Problem) (T : Frame) : I.Permutes T ↔ T.Valid I.1 ∧ ∀ f ∈ I.2, T.Valid I.1 ∧ braid f.1 ∈ T.preserving I.1 :=
    ⟨fun h => ⟨h.valid, fun f hf => ⟨h.valid, h.preserved f hf⟩⟩, fun h => ⟨h.1, fun f hf => (h.2 f hf).2⟩⟩
  simp only [Splits, this]
  polytime [O.frame_polyTime, O.frame'_polyTime]

theorem polyTime_comparisons : PolyTime O.comparisons := by
  unfold comparisons; polytime [O.frame_polyTime, O.frame'_polyTime, O.polyDecidable_splits]

theorem polyDecidable_works : PolyDecidable {x : Problem × TubePairs × Choice | O.Works x.1 x.2.1 x.2.2} := by
  have (I : Problem) (R : TubePairs) (c : Choice) : O.Works I R c ↔ O.Splits I ∧
      (OnStrands 0 I.1 c.1 ∧ OnStrands 0 I.1 c.2.1 ∧
        ((O.frame I).Valid I.1 ∧ braid c.2.1 ∈ (O.frame I).preserving I.1) ∧
        (∀ f ∈ I.2, (O.frame I).isInside (invRev (f.2 ++ c.1) ++ (c.1 ++ f.1))) ∧
        ∀ f ∈ I.2, (O.frame I).isInside (invRev (f.1 ++ c.2.1) ++ (c.2.1 ++ f.1))) ∧
      ∀ B ∈ (O.frame I).tubes, I.comparedFor c B ∈ R := and_congr_right fun h => and_congr_left' <| by
    simp only [h.1.valid.isInside_iff, braid_append, braid_invRev]
    exact ⟨fun ⟨a, b, c, d, e⟩ => ⟨a, c, ⟨h.1.valid, d⟩, b, e⟩, fun ⟨a, c, ⟨_, d⟩, b, e⟩ => ⟨a, b, c, d, e⟩⟩
  simp only [this]
  polytime [O.frame_polyTime, O.polyDecidable_splits]

/-- **The braid outside the tubes is chosen in polynomial time.** -/
theorem polyTime_choose : PolyTime fun x : Option ℕ × Problem × TubePairs => O.choose x.1 x.2.1 x.2.2 := by
  unfold choose choices exponents
  polytime [O.frame_polyTime, O.frame'_polyTime, O.candidates_polyTime, O.realize_polyTime, O.polyDecidable_works]

end OuterAlgorithm

end BraidConjugacy
