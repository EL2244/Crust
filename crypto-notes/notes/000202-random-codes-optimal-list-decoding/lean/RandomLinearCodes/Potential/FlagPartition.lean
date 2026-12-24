import RandomLinearCodes.Potential.AffineIndependence

/-!
# A list splits into independent parts (Definition 3.1 and Lemma 3.2)

A flag is a point `V₀`, a line `V₁` through it, a plane `V₂` containing the line, and so on, each spanned by messages
of the list. The list splits into parts according to the first `Vⱼ` that contains each message. Any choice of one
representative from each part is affinely independent.
-/

noncomputable section

open Finset

namespace RandomLinearCodes

/-- **Definition 3.1.** A set of messages, with affinely independent members `p₀, …, p_r` that span it, `r ≥ 1`. -/
@[ext] structure FlagPartition (F : Type) [Field F] (k : ℕ) where
  /-- The set that is partitioned. -/
  points : Finset (Fin k → F)
  /-- The dimension `r` of its affine span. -/
  dim : ℕ
  /-- The points `p₀, …, p_r`. -/
  frame : Fin (dim + 1) → Fin k → F
  dim_pos : 0 < dim
  frame_mem : ∀ j, frame j ∈ points
  independent : AffineIndependent F frame
  spanning : ∀ x ∈ points, x ∈ affineSpan F (Set.range frame)

variable {F : Type} [Field F] {k : ℕ}

/-- Every set of two or more messages has a flag partition. -/
theorem exists_flagPartition {S : Finset (Fin k → F)} (hS : 2 ≤ #S) : ∃ P : FlagPartition F k, P.points = S := by
  obtain ⟨B, subset, spans, independent⟩ := exists_affineIndependent F (Fin k → F) (S : Set (Fin k → F))
  lift B to Finset (Fin k → F) using S.finite_toSet.subset subset
  have spanning (x) (hx : x ∈ S) : x ∈ affineSpan F (B : Set (Fin k → F)) := spans ▸ mem_affineSpan F (mem_coe.2 hx)
  have two : 1 < #B := by
    by_contra! small
    obtain ⟨p, hp⟩ := card_le_one_iff_subset_singleton.1 small
    have : S ⊆ {p} := fun x hx => by simpa using affineSpan_mono F (coe_subset.2 hp) (spanning x hx)
    simpa using hS.trans (card_le_card this)
  let e : Fin (#B - 1 + 1) ≃ B := (B.equivFinOfCardEq (by omega)).symm
  exact ⟨⟨S, #B - 1, Subtype.val ∘ e, by omega, fun j => subset (e j).2, independent.comp_embedding e.toEmbedding,
    by simpa [e.surjective.range_comp] using spanning⟩, rfl⟩

/-- Points are affinely independent if none lies in the affine span of the earlier ones. -/
theorem affineIndependent_of_notMem_affineSpan_Iio {r : ℕ} {x : Fin r → Fin k → F}
    (h : ∀ j, x j ∉ affineSpan F (x '' Set.Iio j)) : AffineIndependent F x := by
  induction r with
  | zero => exact affineIndependent_of_subsingleton F x
  | succ r ih =>
    have earlier := ih (x := x ∘ Fin.castSucc) fun j => by rw [Set.image_comp, Fin.image_castSucc_Iio]; exact h _
    refine .affineIndependent_of_notMem_span (i := .last r) ((affineIndependent_equiv (finSuccAboveEquiv _)).1 ?_) ?_
    · simpa [Function.comp_def, finSuccAboveEquiv_apply] using earlier
    · simpa only [Set.Iio, Fin.lt_last_iff_ne_last] using h (.last r)

namespace FlagPartition

variable (P : FlagPartition F k) {x : Fin k → F}

/-- `Vⱼ`, the affine span of `p₀, …, pⱼ`. -/
def flat (j : Fin (P.dim + 1)) : AffineSubspace F (Fin k → F) := affineSpan F (P.frame '' Set.Iic j)

open Classical in
/-- `Sⱼ`, the messages that lie in `Vⱼ` and in no earlier member of the flag. -/
def part (j : Fin (P.dim + 1)) : Finset (Fin k → F) := {x ∈ P.points | IsLeast {i | x ∈ P.flat i} j}

theorem flat_mono : Monotone P.flat := fun _ _ h => affineSpan_mono F (Set.image_mono (Set.Iic_subset_Iic.2 h))

theorem mem_part {j : Fin (P.dim + 1)} : x ∈ P.part j ↔ x ∈ P.points ∧ IsLeast {i | x ∈ P.flat i} j := by
  simp only [part, mem_filter]

/-! ## The parts are nonempty and disjoint, and their union is the set -/

theorem part_subset (j : Fin (P.dim + 1)) : P.part j ⊆ P.points := fun _ hx => (P.mem_part.1 hx).1

theorem part_nonempty (j : Fin (P.dim + 1)) : (P.part j).Nonempty := by
  refine ⟨P.frame j, P.mem_part.2 ⟨P.frame_mem j, ?_⟩⟩
  simp only [flat, P.independent.mem_affineSpan_iff]
  exact isLeast_Ici

theorem eq_of_mem_part {i j : Fin (P.dim + 1)} (hi : x ∈ P.part i) (hj : x ∈ P.part j) : i = j :=
  (P.mem_part.1 hi).2.unique (P.mem_part.1 hj).2

theorem exists_mem_part (hx : x ∈ P.points) : ∃ j, x ∈ P.part j := by
  obtain ⟨j, first⟩ := exists_minimal_of_wellFoundedLT (x ∈ P.flat ·) ⟨⊤, by simpa [flat] using P.spanning x hx⟩
  exact ⟨j, P.mem_part.2 ⟨hx, minimal_iff_isLeast.1 first⟩⟩

theorem sum_part (f : (Fin k → F) → ℕ) : ∑ j, ∑ x ∈ P.part j, f x = ∑ x ∈ P.points, f x := by
  classical
  rw [← sum_biUnion fun i _ j _ hij => disjoint_left.2 fun x hi hj => hij (P.eq_of_mem_part hi hj)]
  refine sum_congr (Finset.ext fun x => ?_) fun _ _ => rfl
  simp only [mem_biUnion, mem_univ, true_and]
  exact ⟨fun ⟨j, hj⟩ => P.part_subset j hj, P.exists_mem_part⟩

theorem sum_card_part : ∑ j, #(P.part j) = #P.points := by
  simpa only [card_eq_sum_ones] using P.sum_part fun _ => 1

/-- There are at least two parts, so each is a proper subset. -/
theorem card_part_lt (j : Fin (P.dim + 1)) : #(P.part j) < #P.points := by
  obtain ⟨i, hij⟩ := Fintype.exists_ne_of_one_lt_card (by simpa using P.dim_pos) j
  obtain ⟨x, hx⟩ := P.part_nonempty i
  exact card_lt_card ⟨P.part_subset j, fun h => hij (P.eq_of_mem_part hx (h (P.part_subset i hx)))⟩

theorem dim_lt_card : P.dim < #P.points :=
  calc P.dim < ∑ _j : Fin (P.dim + 1), 1 := by simp
    _ ≤ ∑ j, #(P.part j) := sum_le_sum fun j _ => card_pos.2 (P.part_nonempty j)
    _ = #P.points := P.sum_card_part

/-! ## Representatives -/

/-- **Lemma 3.2.** Whichever message is taken from each part, they are affinely independent. -/
theorem affineIndependent {x : Fin (P.dim + 1) → Fin k → F} (hx : ∀ j, x j ∈ P.part j) : AffineIndependent F x := by
  have first (j) := (P.mem_part.1 (hx j)).2
  refine affineIndependent_of_notMem_affineSpan_Iio fun j h => ?_
  cases j using Fin.cases with
  | zero => simp [Set.Iio, AffineSubspace.notMem_bot] at h
  | succ j =>
    -- `Vⱼ` contains the representatives up to `xⱼ`, and not the next one.
    have earlier : affineSpan F (x '' Set.Iio j.succ) ≤ P.flat j.castSucc :=
      affineSpan_le.2 (Set.image_subset_iff.2 fun i hi => P.flat_mono (Fin.le_castSucc_iff.2 hi) (first i).1)
    exact j.castSucc_lt_succ.not_ge ((first j.succ).2 (earlier h))

/-- Guess one representative of each part, uniformly and independently. -/
def guess : Law (Fin (P.dim + 1) → Fin k → F) := Law.pi fun j => unifOn (P.part j) (P.part_nonempty j)

theorem affineIndependent_guess {x : Fin (P.dim + 1) → Fin k → F} (hx : x ∈ P.guess.support) : AffineIndependent F x :=
  P.affineIndependent (by simpa only [guess, Law.mem_support_pi, support_unifOn] using hx)

end FlagPartition

end RandomLinearCodes
