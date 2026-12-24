import AffineExtractors.Pattern.Cover
import AffineExtractors.Pattern.Rotations

/-!
# Step 3: a good slice in every subspace

Rado's theorem picks three alternatives in each inner product of each survivor, so that all those picked are independent
of each other and of the arc. Independent linear forms can be prescribed at will. The picked alternatives, their
switches and the main switches of the survivors become the coordinates of the slice, and the rest of the arc is set to
zero.
-/

noncomputable section

namespace AffineExtractors

open Finset Module MvPolynomial

variable {n T R g s : ℕ}

/-- If every set has a `1/T` part of its size as rank, then three independent elements can be picked from each of `W`
runs of `3T` elements. This is Rado's theorem, with each run taken three times. -/
theorem exists_three_of_each {r : Finset ℕ → ℕ} {c W : ℕ} (pos : 0 < T) (hr : IsSubmodular r)
    (upper : ∀ K, r K ≤ c + #K) (lower : ∀ K : Finset ℕ, (∀ q ∈ K, q < 3 * T * W) → T * c + #K ≤ T * r K) :
    ∃ K : Finset ℕ, (∀ q ∈ K, q < 3 * T * W) ∧ c + #K ≤ r K ∧
      ∀ w < W, 3 ≤ #{q ∈ Ico (3 * T * w) (3 * T * (w + 1)) | q ∈ K} := by
  let run (i : Fin W × Fin 3) := Ico (3 * T * i.1) (3 * T * (i.1 + 1))
  have bounded {i q} (h : q ∈ run i) : q < 3 * T * W := (mem_Ico.1 h).2.trans_le (Nat.mul_le_mul_left _ i.1.2)
  have condition : RadoCondition r c run := fun I => by
    have size : #(I ×ˢ (univ : Finset (Fin T))) ≤ #(I.biUnion run) := by
      refine card_le_card_of_injOn (fun x => (finProdFinEquiv (finProdFinEquiv x.1, x.2)).val) (fun x hx => ?_)
        fun x _ y _ same => Prod.ext_iff.2 (by simpa using Fin.val_injective same)
      refine mem_biUnion.2 ⟨x.1, (mem_product.1 hx).1, mem_Ico.2 (?_ : _ ≤ x.2 + T * (x.1.2 + 3 * x.1.1) ∧
        x.2 + T * (x.1.2 + 3 * x.1.1) < _)⟩
      have := Nat.mul_le_mul_left T (Nat.le_of_lt_succ x.1.2.2)
      constructor <;> linarith [x.2.2, x.2.val.zero_le, (T * x.1.2).zero_le]
    rw [card_product, card_univ, Fintype.card_fin] at size
    have := lower (I.biUnion run) fun q hq => (mem_biUnion.1 hq).elim fun _ h => bounded h.2
    exact Nat.le_of_mul_le_mul_left (by linarith) pos
  obtain ⟨pick, mem, rank⟩ := condition.exists_transversal hr (upper ∅)
  have card : #(univ.image pick) = Fintype.card (Fin W × Fin 3) :=
    le_antisymm card_image_le (Nat.le_of_add_le_add_left (rank.trans (upper _)))
  refine ⟨univ.image pick, forall_mem_image.2 fun i _ => bounded (mem i), card ▸ rank, fun w hw => ?_⟩
  exact card_le_card_of_injOn (s := univ) (fun a : Fin 3 => pick (⟨w, hw⟩, a))
    (fun a _ => mem_filter.2 ⟨mem (⟨w, hw⟩, a), mem_image_of_mem _ (mem_univ _)⟩)
    fun a _ b _ same => congrArg Prod.snd (card_image_iff.1 card (mem_univ _) (mem_univ _) same)

/-- The position of the alternative that the switch at position `4g + q` turns on. -/
def partner (T R g q : ℕ) : ℕ := (5 + classOf R (q / (3 * T) % leaves R)) * g + q

theorem partner_outside (pos : 0 < R) {q : ℕ} (lt : q < g) :
    5 * g ≤ partner T R g q ∧ partner T R g q < (R + 5) * g := by
  have := Nat.mul_le_mul_right g (Nat.add_one_le_of_lt (classOf_lt pos (q / (3 * T) % leaves R)))
  simp only [partner, add_mul] at this ⊢
  omega

/-- A coordinate of the slice has a kind and an offset within its block. Kind 0 is for the main switches, kind 1 for the
other switches, and kind 2 for the alternatives. -/
abbrev Coordinate (g : ℕ) : Type := Fin 3 × Fin g

/-- The coordinate of a given kind and offset, as a linear form. -/
def fresh {𝕃 : Type} [Field 𝕃] (kind : Fin 3) (q : ℕ) : MvPolynomial (Coordinate g) 𝕃 :=
  if h : q < g then X (kind, ⟨q, h⟩) else 0

/-- What the conjugates `y` are on a good slice. The main switches of each survivor are on at the offsets in `main`, and
the other switches are on at the offsets in `K`. -/
structure IsGoodSlice {𝕃 : Type} [Field 𝕃] (n T R g s : ℕ) (main K : Finset ℕ) (y : ℕ → MvPolynomial (Coordinate g) 𝕃) :
    Prop extends Layout n T R g s where
  periodic : ∀ l, y (n + l) = y l
  main_switch : ∀ l < 4 * g, y l = if ∃ u < s, ∃ a ∈ main, l = spacing T R * u + a then fresh 0 l else 0
  switch : ∀ q < g, y (4 * g + q) = if q ∈ K then fresh 1 q else 0
  alternative : ∀ q ∈ K, y (partner T R g q) = fresh 2 q
  gap : ∀ l, (R + 5) * g ≤ l → l < n → y l = 0
  three_on : ∀ w < leaves R * s, 3 ≤ #{q ∈ Ico (3 * T * w) (3 * T * (w + 1)) | q ∈ K}

namespace Layout

variable (h : Layout n T R g s) (𝕃 : BinaryField n) {U : Submodule 𝔽₂ (BitString n)} (dim : 3 * n ≤ T * finrank 𝔽₂ U)
include h dim

/-- The matching argument: three alternatives in each inner product are independent, together with the arc. -/
theorem exists_independent_alternatives : ∃ K : Finset ℕ, (∀ q ∈ K, q < g) ∧
    LinearIndepOn 𝕃 (𝕃.conjugateOn U) (arc n R g ∪ K.image (partner T R g) : Finset ℕ) ∧
    ∀ w < leaves R * s, 3 ≤ #{q ∈ Ico (3 * T * w) (3 * T * (w + 1)) | q ∈ K} := by
  have fit : 3 * T * (leaves R * s) ≤ g := (mul_assoc ..).ge.trans h.fit
  have size (K : Finset ℕ) : #(arc n R g ∪ K.image (partner T R g)) ≤ #(arc n R g) + #K :=
    (card_union_le _ _).trans (Nat.add_le_add_left card_image_le _)
  obtain ⟨K, lt, rank, three⟩ := exists_three_of_each (T := T) (W := leaves R * s) (by have := h.three_le; omega)
    ((isSubmodular_rk 𝕃 (𝕃.conjugateOn U)).given (arc n R g) (partner T R g))
    (fun K => (rk_le_card ..).trans (size K)) fun K lt => by
      have distinct : Set.InjOn (partner T R g) K := fun q hq q' hq' same => by
        simpa only [partner, Nat.mul_add_mod', Nat.mod_eq_of_lt ((lt q hq).trans_le fit),
          Nat.mod_eq_of_lt ((lt q' hq').trans_le fit)] using congrArg (· % g) same
      exact card_image_of_injOn distinct ▸ h.rank_inequality 𝕃 U dim
        (forall_mem_image.2 fun q hq => partner_outside h.degree_pos ((lt q hq).trans_le fit))
  exact ⟨K, fun q hq => (lt q hq).trans_le fit,
    (linearIndepOn_iff_rk ..).2 (le_antisymm ((size K).trans rank) (rk_le_card ..)), three⟩

/-- **Every subspace of dimension `3n/T` has a good slice.** -/
theorem exists_goodSlice (main : Finset ℕ) :
    ∃ (E : Slice U 𝕃 (Coordinate g)) (K : Finset ℕ), IsGoodSlice n T R g s main K (𝕃.sliced E) := by
  obtain ⟨K, lt, independent, three⟩ := h.exists_independent_alternatives 𝕃 dim
  obtain ⟨E, hE⟩ := Slice.exists_of_independent (τ := Coordinate g) independent
    (fun l =>
      if l < 4 * g then if ∃ u < s, ∃ a ∈ main, l = spacing T R * u + a then fresh 0 l else 0
      else if l < 5 * g then if l - 4 * g ∈ K then fresh 1 (l - 4 * g) else 0
      else if l < (R + 5) * g then fresh 2 (l % g) else 0)
    fun l => by unfold fresh; split_ifs <;> simp only [isHomogeneous_X, isHomogeneous_zero]
  have gap := h.gap_ge
  have blocks : 5 * g ≤ (R + 5) * g := Nat.mul_le_mul_right g (Nat.le_add_left 5 R)
  have on_arc (l) (lt : l < n) (side : l < 5 * g ∨ (R + 5) * g ≤ l) :=
    hE l (mem_union_left _ (mem_filter.2 ⟨mem_range.2 lt, side⟩))
  refine ⟨E, K, h, fun l => ?periodic, fun l hl => ?main, fun q hq => ?switch, fun q hq => ?alternative,
    fun l le hl => ?gap, three⟩
  case periodic => exact congrArg E.restrict (𝕃.conjugateOn_congr U (by simp))
  case main => exact (on_arc l (by omega) (by omega)).trans (ite_eq_left hl)
  case switch =>
    rw [BinaryField.sliced, on_arc _ (by omega) (by omega), ite_eq_right (by omega), ite_eq_left (by omega),
      Nat.add_sub_cancel_left]
  case alternative =>
    have := partner_outside (T := T) h.degree_pos (lt q hq)
    rw [BinaryField.sliced, hE _ (mem_union_right _ (mem_image_of_mem _ hq)), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_left this.2, partner, Nat.mul_add_mod', Nat.mod_eq_of_lt (lt q hq)]
  case gap => rw [BinaryField.sliced, on_arc l hl (.inr le), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right le.not_gt]

end Layout

end AffineExtractors
