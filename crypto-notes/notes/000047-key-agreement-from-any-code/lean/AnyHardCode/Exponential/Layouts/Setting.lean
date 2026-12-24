import AnyHardCode.Exponential.Layouts.Masks

/-! # A layout as a setting for the derivation of a 3-cycle -/

noncomputable section
namespace AnyHardCode
open Complexity Equiv

/-- The number of each anchor. -/
def Anchor.index : Anchor ≃ Fin 13 := (List.Nodup.getEquivOfForallMemList list (by decide) mem_list).symm

/-- What the derivation needs besides a layout and a code: a numbering of the cells, and a field for counting points. -/
structure Frame (F : Type) [Field F] [Fintype F] [DecidableEq F] [Coded F] (c n y cap : ℕ) : Type 1 where
  (h logH : ℕ)
  h_eq : h = 2 ^ logH
  few_points : Fintype.card (Point F n) < h * h
  number : Cell h logH ≃ Fin y
  holes : Holes F2 (Point F n)
  small_field : holes.E.dim ≤ (logH + 2) ^ c
  small_cells : cap ≤ (logH + 2) ^ c
  small_objects : width (Code F n) ≤ (logH + 2) ^ c * 2 ^ (4 * logH)

namespace Layout

section
variable {F : Type} [Field F] [Fintype F] [DecidableEq F] [Coded F] {c n y cap : ℕ} (L : Layout F n y) (valid : L.Valid cap)
  (R : Frame F c n y cap)

/-- Column `i` is this anchor, or an option of this cell. -/
def HasRole (i : Fin n) (r : Anchor ⊕ Cell R.h R.logH) : Prop :=
  (∃ a, r = .inl a ∧ L.anchor (Anchor.index a) = i) ∨ ∃ C, r = .inr C ∧ i ∈ L.cell (R.number C)

include valid in
theorem exists_role (w : L.named) : ∃ r, ∀ r', L.HasRole R w.1 r' ↔ r' = r := by
  obtain ⟨r, has⟩ : ∃ r, L.HasRole R w.1 r := (L.mem_named.1 w.2).elim
    (fun ⟨k, h⟩ => ⟨_, .inl ⟨Anchor.index.symm k, rfl, by simpa⟩⟩) fun ⟨j, h⟩ => ⟨_, .inr ⟨R.number.symm j, rfl, by simpa⟩⟩
  refine ⟨r, fun r' => ⟨fun has' => ?_, fun h => h ▸ has⟩⟩
  rcases has with ⟨a, rfl, h⟩ | ⟨C, rfl, h⟩ <;> rcases has' with ⟨a', rfl, h'⟩ | ⟨C', rfl, h'⟩
  · rw [Anchor.index.injective (valid.anchor_injective (h'.trans h.symm))]
  · exact (valid.anchor_notMem_cell _ _ (h ▸ h')).elim
  · exact (valid.anchor_notMem_cell _ _ (h' ▸ h)).elim
  · rw [R.number.injective (by_contra fun ne => Finset.disjoint_left.1 (valid.cell_disjoint _ _ ne) h' h)]

/-- The role of a named column. -/
def role (w : L.named) : Anchor ⊕ Cell R.h R.logH := (L.exists_role valid R w).choose

theorem hasRole_iff (w : L.named) (r) : L.HasRole R w.1 r ↔ r = L.role valid R w := (L.exists_role valid R w).choose_spec r

/-- The names are the named columns, and the objects are the codes. -/
def setting (x : Code F n) : Setting c where
  G := L.Masks
  X := Code F n
  W := L.named
  P := Point F n
  onObjects := MulAction.compHom _ (L.toMask valid)
  onNames := L.onNames
  onPoints := L.onPoints
  x := x
  move := L.move
  mover := L.isMover
  h := R.h
  logH := R.logH
  h_eq := R.h_eq
  some_points := Fintype.card_pos_iff.2 ⟨L.anchor 0, 1⟩
  few_points := R.few_points
  role := L.role valid R
  anchor a := ⟨L.anchor (Anchor.index a), L.mem_named.2 (.inl ⟨_, rfl⟩)⟩
  role_anchor a := ((L.hasRole_iff valid R _ _).1 (.inl ⟨a, rfl, rfl⟩)).symm
  holes := R.holes
  small_field := R.small_field
  small_cells C := by
    refine le_trans ?_ ((valid.card_cell (R.number C)).trans R.small_cells)
    refine Finset.card_le_card_of_injOn (fun w => w.1.1) (fun w _ => ?_) fun _ _ _ _ h => Subtype.ext (Subtype.ext h)
    rcases (L.hasRole_iff valid R w.1 _).2 w.2.symm with ⟨_, ⟨⟩, _⟩ | ⟨_, ⟨⟩, h⟩
    exact h
  small_objects := R.small_objects

end

set_option synthInstance.maxSize 1024 in
theorem efficient_setting {α F : Type} {e : α → Tree} [Field F] [Fintype F] [DecidableEq F] [Coded F] {c : ℕ} {n y cap : α → ℕ}
    {L : ∀ a, Layout F (n a) (y a)} (valid : ∀ a, (L a).Valid (cap a)) {R : ∀ a, Frame F c (n a) (y a) (cap a)}
    {x : ∀ a, Code F (n a)} (hn : PTime e n) (hL : PTime e L) (hx : PTime e x) (hh : PTime e fun a => (R a).h)
    (hlog : PTime e fun a => (R a).logH) (number : PTime e fun a => (R a).number)
    (holes : Holes.Efficient e fun a => (R a).holes) : Setting.Efficient e fun a => (L a).setting (valid a) (R a) (x a) := by
  have field : PRing e fun _ => F := .const F
  have names : Listed e fun a => (L a).named := .coeFinset (ptime_named hL)
  have parts : PGroup e fun a => Mask.on (F := F) (L a).rest × Mask.on (F := F) (L a).free :=
    ((Mask.pgroup field hn).subgroup _).prod ((Mask.pgroup field hn).subgroup _)
  have group : PGroup e fun a => (L a).Masks := (PGroup.perm names).prod parts
  have := group.one
  have := parts.one
  have := ((Mask.pgroup field hn).subgroup fun a => Mask.on (L a).free).one
  have index : PTime e fun _ => Anchor.index := .const _
  refine ⟨group, (Cryptography.PUniform.perm_of_listed names).prod
      ((Mask.puniform_on field hn (ptime_rest hL)).prod (Mask.puniform_on field hn (ptime_free hL))),
    bounded_subspace field (.fin hn), names, .prod (.fin hn) (.const Fˣ), ⟨?_⟩, ⟨?_⟩, ⟨?_⟩, hx, ?_, hh, hlog, ?_, ?_, holes⟩
  · show PTime (ext e fun a => (L a).Masks × Code F (n a)) fun p =>
      ((L p.1).lift (Perm.ofSubtype p.2.1.1) * (p.2.1.2.1.1 * p.2.1.2.2.1)) • p.2.2
    polytime
  · show PTime (ext e fun a => (L a).Masks × (L a).named) fun p => p.2.1.1 p.2.2
    polytime
  · show PTime (ext e fun a => (L a).Masks × Point F (n a)) fun p => p.2.1.2.1.1 • p.2.2
    polytime
  · show PTime e fun a o o' => (L a).move o o'
    by_parts
  · refine PTime.lam (f := fun a => (L a).role (valid a) (R a)) names
      (.of_unique (p := fun p r => (L p.1).HasRole (R p.1) p.2.1 r) ?_ ?_ fun p => hasRole_iff _ _ _ _) <;> polytime
  · show PTime e fun a k => (⟨(L a).anchor (Anchor.index k), (L a).mem_named.2 (.inl ⟨_, rfl⟩)⟩ : (L a).named)
    polytime

end Layout

end AnyHardCode
