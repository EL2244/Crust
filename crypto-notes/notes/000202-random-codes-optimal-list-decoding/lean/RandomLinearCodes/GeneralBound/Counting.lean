import RandomLinearCodes.Potential

/-!
# Up to translation there are few partitions (the count in Lemma 4.2)

The potential does not change when a partition is translated, so we may take `p₀ = 0`. A partition of dimension `r` is then
described by the `r` messages that span its flag, together with `r` field elements for each other message.
-/

noncomputable section

open Finset

namespace RandomLinearCodes

variable {F : Type} [Field F] [DecidableEq F] {k r L : ℕ}

omit [DecidableEq F] in
/-- Affine spans commute with translation. -/
theorem sub_mem_affineSpan_iff {ι : Type} (p : ι → Fin k → F) (s : Set ι) (x v : Fin k → F) :
    x - v ∈ affineSpan F ((p · - v) '' s) ↔ x ∈ affineSpan F (p '' s) := by
  let shift := (AffineEquiv.vaddConst F v).symm
  rw [← AffineSubspace.mem_map_iff_mem_of_injective (f := shift.toAffineMap) (x := x) shift.injective,
    AffineSubspace.map_span, Set.image_image]
  rfl

namespace FlagPartition

variable (P : FlagPartition F k)

/-- The translate of `P` that has `p₀ = 0`. -/
abbrev centered : FlagPartition F k where
  points := P.points.image (· - P.frame 0)
  dim := P.dim
  frame j := P.frame j - P.frame 0
  dim_pos := P.dim_pos
  frame_mem j := mem_image_of_mem _ (P.frame_mem j)
  independent := (AffineEquiv.vaddConst F (P.frame 0)).symm.affineIndependent_iff.2 P.independent
  spanning := by simpa only [forall_mem_image, ← Set.image_univ, sub_mem_affineSpan_iff] using P.spanning

theorem part_centered (j : Fin (P.dim + 1)) : P.centered.part j = (P.part j).image (· - P.frame 0) := by
  have flats (x) (i) : x - P.frame 0 ∈ P.centered.flat i ↔ x ∈ P.flat i := sub_mem_affineSpan_iff P.frame _ x _
  ext y
  obtain ⟨x, rfl⟩ : ∃ x, x - P.frame 0 = y := ⟨_, add_sub_cancel_right y _⟩
  simp only [mem_part, mem_image, sub_left_inj, exists_eq_right, flats]

theorem guess_centered : P.centered.guess = P.guess.map fun x j => x j - P.frame 0 := by
  refine Eq.trans (congrArg Law.pi (funext fun j => Law.ext' fun φ => ?_)) (Law.pi_map _ fun _ x => x - P.frame 0)
  rw [Law.ex_map, ex_unifOn, ex_unifOn, part_centered, sum_image sub_left_injective.injOn,
    card_image_of_injective _ sub_left_injective]

theorem potential_centered : P.centered.potential = P.potential := by
  funext gain g
  have shift (x : Fin (P.dim + 1) → Fin k → F) (M) : SameSymbol (fun j => x j - P.frame 0) M g ↔ SameSymbol x M g := by
    simp only [SameSymbol, sub_dotProduct, sub_eq_iff_eq_add]
    exact ⟨fun ⟨_, h⟩ => ⟨_, h⟩, fun ⟨z, h⟩ => ⟨z - P.frame 0 ⬝ᵥ g, by simpa using h⟩⟩
  simp only [potential, guess_centered, Law.pr_map, shift]

end FlagPartition

/-- The set that consists of `0`, the points `p i`, and the points with coordinates `c t` in the basis `p`. -/
def described {N : ℕ} (p : Fin r → Fin k → F) (c : Fin N → Fin r → F) : Finset (Fin k → F) :=
  univ.image (Fin.cons 0 p) ∪ univ.image fun t => ∑ i, c t i • p i

/-- List the coordinates of the at most `L - r` other points, and pad the list with copies of `0`. -/
theorem FlagPartition.exists_described (P : FlagPartition F k) {p : Fin P.dim → Fin k → F} (hp : P.frame = Fin.cons 0 p)
    (hL : #P.points ≤ L + 1) : ∃ c : Fin (L - P.dim) → Fin P.dim → F, P.points = described p c := by
  simp only [described, ← hp]
  let frame := univ.image P.frame
  have frame_subset : frame ⊆ P.points := image_subset_iff.2 fun j _ => P.frame_mem j
  have card_frame : #frame = P.dim + 1 := by rw [card_image_of_injective _ P.independent.injective, card_fin]
  obtain ⟨slot⟩ : Nonempty (↥(P.points \ frame) ↪ Fin (L - P.dim)) := Function.Embedding.nonempty_of_card_le (by
    rw [Fintype.card_coe, Fintype.card_fin, card_sdiff_of_subset frame_subset]; omega)
  have spanned (x : ↥(P.points \ frame)) : ∃ c : Fin P.dim → F, ∑ i, c i • p i = x :=
    (Submodule.mem_span_range_iff_exists_fun F).1 <| by
      simpa [hp] using affineSpan_subset_span (P.spanning x (mem_sdiff.1 x.2).1)
  choose coords hcoords using spanned
  refine ⟨Function.extend slot coords 0, Subset.antisymm (fun x hx => ?_) (union_subset frame_subset ?_)⟩
  · refine mem_union.2 (or_iff_not_imp_left.2 fun h => mem_image.2 ⟨slot ⟨x, mem_sdiff.2 ⟨hx, h⟩⟩, mem_univ _, ?_⟩)
    rw [slot.injective.extend_apply, hcoords]
  · refine image_subset_iff.2 fun t _ => ?_
    obtain ⟨x, rfl⟩ | unused := em (∃ x, slot x = t)
    · rw [slot.injective.extend_apply, hcoords]
      exact (mem_sdiff.1 x.2).1
    · simpa [Function.extend_apply' _ _ _ unused, hp] using P.frame_mem 0

/-- The flag partitions with `p₀ = 0` that have dimension `r` and at most `L + 1` points. -/
abbrev Centered (F : Type) [Field F] (k r L : ℕ) := {P : FlagPartition F k // P.frame 0 = 0 ∧ P.dim = r ∧ #P.points ≤ L + 1}

/-- Such a partition is determined by its description. -/
theorem exists_description : Nonempty (Centered F k r L ↪ (Fin r → Fin k → F) × (Fin (L - r) → Fin r → F)) := by
  have (P : Centered F k r L) : ∃ d : (Fin r → Fin k → F) × (Fin (L - r) → Fin r → F),
      P.1.frame ≍ (Fin.cons 0 d.1 : Fin (r + 1) → Fin k → F) ∧ P.1.points = described d.1 d.2 := by
    obtain ⟨P, h0, rfl, hL⟩ := P
    have frame : P.frame = Fin.cons 0 (Fin.tail P.frame) := h0 ▸ (Fin.cons_self_tail P.frame).symm
    obtain ⟨c, hc⟩ := P.exists_described frame hL
    exact ⟨(Fin.tail P.frame, c), frame.heq, hc⟩
  choose d frame points using this
  refine ⟨d, fun P Q h => Subtype.ext (FlagPartition.ext ?_ (P.2.2.1.trans Q.2.2.1.symm) ?_)⟩
  · rw [points P, points Q, h]
  · exact (frame P).trans (h ▸ (frame Q).symm)

variable [Fintype F]

instance : Fintype (Centered F k r L) := Fintype.ofInjective _ exists_description.some.injective

theorem card_centered_le (hr : 1 ≤ r) : Fintype.card (Centered F k r L) ≤ (Fintype.card F ^ (k + (L - 1))) ^ r :=
  calc _ ≤ _ := Fintype.card_le_of_injective _ exists_description.some.injective
    _ = (Fintype.card F ^ (k + (L - r))) ^ r := by
        simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
        ring
    _ ≤ _ := Nat.pow_le_pow_left (Nat.pow_le_pow_right Fintype.card_pos (by omega)) r

end RandomLinearCodes
