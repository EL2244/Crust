import Majority.Background.FormulaSize

/-!
# Parities of disjoint blocks

The paper's map π takes a point to the values a(x), b(x), … of some parities of disjoint sets of variables. We describe
such a map by what a flip does to it. It is affine over 𝔽₂, so its fibres are large.

Points of the cube are added over 𝔽₂, so x + y + z is the fourth point of the plane through x, y and z.
-/

namespace Majority
open Finset

variable {ι κ τ : Type} [DecidableEq ι] [DecidableEq κ] [DecidableEq τ] {π : (ι → Bool) → κ → Bool}

/-- The variable `i` is in the block `j`: flipping it always flips the coordinate `j` of `π`, and no other. -/
abbrev InBlock (π : (ι → Bool) → κ → Bool) (i : ι) (j : κ) : Prop := ∀ x, π (flipAt i x) = flipAt j (π x)

/-- Every variable is ignored or is in a block. So the coordinates of `π` are parities, or negated parities, of disjoint
sets of variables. The coordinate of an empty block is a constant. -/
def IsBlockMap (π : (ι → Bool) → κ → Bool) : Prop := ∀ i, (∀ x, π (flipAt i x) = π x) ∨ ∃ j, InBlock π i j

theorem Slack.add_flipAt (i : ι) (x y : ι → Bool) : x + flipAt i y = flipAt i (x + y) := by
  funext j; by_cases h : j = i <;> simp [Bool.add_eq_xor, h]

omit [DecidableEq ι] in
/-- On the cube, adding a point twice does nothing. -/
@[simp] theorem Slack.add_add_self (x y : ι → Bool) : x + y + y = x := add_sub_cancel_right x y

open Slack

namespace IsBlockMap

theorem comp {σ : (κ → Bool) → τ → Bool} (hσ : IsBlockMap σ) (hπ : IsBlockMap π) : IsBlockMap fun x => σ (π x) := by
  intro i
  obtain h | ⟨j, h⟩ := hπ i
  · exact .inl fun x => congrArg σ (h x)
  obtain h' | ⟨l, h'⟩ := hσ j
  · exact .inl fun x => (congrArg σ (h x)).trans (h' _)
  · exact .inr ⟨l, fun x => (congrArg σ (h x)).trans (h' _)⟩

theorem congr_flipAt (hπ : IsBlockMap π) {x y : ι → Bool} (e : π x = π y) (i : ι) : π (flipAt i x) = π (flipAt i y) := by
  obtain h | ⟨j, h⟩ := hπ i <;> rw [h, h, e]

/-- A variable that is sensitive for a function of the blocks lies in a pivotal block. -/
theorem exists_pivotal (hπ : IsBlockMap π) (φ : BoolFn κ) {i : ι} {x : ι → Bool} (h : φ (π (flipAt i x)) ≠ φ (π x)) :
    ∃ j, InBlock π i j ∧ φ (flipAt j (π x)) ≠ φ (π x) := by
  obtain e | ⟨j, e⟩ := hπ i
  · exact (h (congrArg φ (e x))).elim
  · exact ⟨j, e, e x ▸ h⟩

theorem inBlock_of_ne (hπ : IsBlockMap π) {i : ι} {j : κ} {x : ι → Bool} (h : π (flipAt i x) j ≠ π x j) : InBlock π i j := by
  obtain ⟨l, hl, ne⟩ := hπ.exists_pivotal (fun v => v j) h
  obtain rfl : j = l := by_contra fun e => ne (flipAt_of_ne e _)
  exact hl

variable [Fintype ι]

theorem exists_inBlock (hπ : IsBlockMap π) {j : κ} (h : ¬IsConstant fun x => π x j) : ∃ i, InBlock π i j :=
  (relevant_nonempty h).imp fun _ hi => (mem_relevant.1 hi).elim fun _ => hπ.inBlock_of_ne

/-- Every coordinate is a parity or a negated parity. -/
theorem exists_parity (hπ : IsBlockMap π) (j : κ) : ∃ S b, ∀ x, π x j = (parity S x == b) := by
  refine ⟨relevant fun x => π x j, !π (fun _ => false) j, fun x => ?_⟩
  refine flip_induction (x := fun _ => false) (y := x) (P := fun x => π x j = (parity _ x == _))
    (by simp [parity_eq_decide]) fun z i _ ih => ?_
  have flip : π (flipAt i z) j = (π z j ^^ decide (i ∈ relevant fun x => π x j)) := by
    by_cases h : i ∈ relevant fun x => π x j
    · obtain ⟨y, hy⟩ := mem_relevant.1 h
      simp [hπ.inBlock_of_ne hy z, h]
    · simpa [h] using flipAt_irrelevant h z
  rw [flip, ih, parity_flipAt]
  exact (by decide : ∀ a b c, ((a == b) ^^ c) = ((a ^^ c) == b)) _ _ _

/-- The map is affine. -/
theorem map_add_add (hπ : IsBlockMap π) (x y z : ι → Bool) : π (x + y + z) = π x + π y + π z := by
  refine flip_induction (x := y) (y := z) (P := fun z => π (x + y + z) = π x + π y + π z) (by simp) fun z i _ ih => ?_
  obtain h | ⟨j, h⟩ := hπ i
  · rw [add_flipAt, h, h, ih]
  · rw [add_flipAt, h, h, ih, add_flipAt]

end IsBlockMap

/-- If no block is empty, then the parities take all values. -/
theorem Slack.surjective_of_inBlock [Fintype κ] (h : ∀ j, ∃ i, InBlock π i j) : Function.Surjective π := fun v =>
  flip_induction (P := fun v => ∃ x, π x = v) (y := v) ⟨fun _ => false, rfl⟩ fun _ j _ ⟨x, e⟩ =>
    (h j).elim fun i hi => ⟨flipAt i x, e ▸ hi x⟩

omit [DecidableEq κ] in
/-- An event that contains a nonempty fibre of an affine map to k bits has probability at least 2⁻ᵏ. -/
theorem Slack.fibre_is_dense [Fintype ι] [Fintype κ] (π : (ι → Bool) → κ → Bool)
    (affine : ∀ x y z, π (x + y + z) = π x + π y + π z) (z : ι → Bool) {E : (ι → Bool) → Prop}
    (hE : ∀ x, π x = π z → E x) : 1 ≤ 2 ^ Fintype.card κ * (unif (ι → Bool)).pr E := by
  classical
  have each (v : κ → Bool) : ((unif (ι → Bool)).pr fun x => π x = v) ≤ (unif (ι → Bool)).pr E := by
    by_cases h : ∃ y, π y = v
    · obtain ⟨y, rfl⟩ := h
      rw [← pr_unif_equiv (.addLeft (z + y)) E]
      exact Law.pr_mono _ fun x e => hE (z + y + x) (by rw [affine, e, add_add_self])
    · exact (Law.pr_eq_zero _ (not_exists.1 h)).trans_le (Law.pr_nonneg _ _)
  simpa using (unif (ι → Bool)).pr_exists_le_card_mul_const each

end Majority
