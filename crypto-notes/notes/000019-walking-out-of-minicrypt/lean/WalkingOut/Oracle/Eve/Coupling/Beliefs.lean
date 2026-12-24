import WalkingOut.Oracle.Eve.Coupling.Apart

/-!
# What a party believes about heights (Section 10.5, step 4)

Let one configuration `x` hold the entries of both parties. A party has heights from three sources: the restriction, the
public table and its own notes. Each source gives a label its true height or none at all. In the paper's words, `λ(v)`
is `ht(v)` or dead.

For the restriction this is proved here. For the table and the notes it is part of an invariant, which also says why a
label may be missing.
-/

namespace WalkingOut.Oracle.Ideal
open Finset Forest
variable {W : Forest} {b : Table W} {x y y' : W.Config} {D D' : Notes W} {c d : W.Cell} {h : W.Label}
  {F F' : W.Label → ℕ → Prop} {R : W.Cell → Prop} {θ a a' γ s t : ℕ}

/-! ## Exact bounds -/

/-- Wherever `F` has a bound on a height, it has the true height. -/
structure Exact (x : W.Config) (F : W.Label → ℕ → Prop) : Prop where
  sound : ∀ {h t}, F h t → HeightLe x h t
  complete : ∀ {h t t'}, F h t → HeightLe x h t' → ∃ s ≤ t', F h s

theorem Exact.empty : Exact x fun _ _ => False := ⟨False.elim, False.elim⟩

theorem Exact.or (left : Exact x F) (right : Exact x F') : Exact x fun h t => F h t ∨ F' h t where
  sound bound := bound.elim left.sound right.sound
  complete
    | .inl bound, path => (left.complete bound path).imp fun _ => And.imp_right .inl
    | .inr bound, path => (right.complete bound path).imp fun _ => And.imp_right .inr

/-- The true answer to a Height query is exact. -/
theorem exact_answer (x : W.Config) (h : W.Label) (θ : ℕ) : Exact x fun h' t => h' = h ∧ t ≤ θ ∧ HeightLe x h t where
  sound := fun ⟨same, _, path⟩ => same ▸ path
  complete := by
    rintro _ t t' ⟨rfl, visible, path⟩ path'
    obtain lower | higher := le_total t' t
    exacts [⟨t', le_rfl, rfl, lower.trans visible, path'⟩, ⟨t, higher, rfl, visible, path⟩]

/-! ## Labels that come from above a cut-off -/

/-- The label *comes from above* `a`: it is dead, or it has fallen to its height from above `a`, along the truncated
entries `R`. -/
def FromAbove (x : W.Config) (R : W.Cell → Prop) (a : ℕ) (h : W.Label) : Prop :=
  ∀ t, HeightLe x h t → FallsFrom (a + 1) R x h t

theorem FromAbove.mono (high : FromAbove x R a h) (le : a' ≤ a) : FromAbove x R a' h := fun t path =>
  (high t path).congr (fun _ _ start => .base rfl (by omega)) fun _ _ truncated _ _ correct => ⟨truncated, rfl, correct⟩

theorem fromAbove_of_not_heightLe (high : ¬HeightLe x h a) : FromAbove x R a h :=
  fun _ path => .base rfl (not_le.1 fun low => high (path.mono low))

/-- Such a label can be low only through a drop. -/
theorem FromAbove.drop (high : FromAbove x R (θ + γ) h) (low : HeightLe x h θ) : FallsFrom (γ + 1) R x h 0 := by
  -- Lower the whole path by `θ`.
  have lowered {h s} (path : FallsFrom (θ + γ + 1) R x h s) (t) (le : s ≤ θ + t) : FallsFrom (γ + 1) R x h t := by
    induction path generalizing t with
    | base => exact .base rfl (by omega)
    | step truncated _ correct ih => exact .step truncated (ih _ (by omega)) correct
  exact lowered (high θ low) 0 le_rfl

/-! ## The invariant -/

/-- The notes have the true height of each entry, unless the entry comes from above `a`. -/
structure NotesAreTrue (x : W.Config) (R : W.Cell → Prop) (a : ℕ) (D : Notes W) : Prop where
  exact : Exact x D.heights
  entries : ∀ c ∈ D.entries, (∃ t, D.heights (child x c) t) ∨ FromAbove x R a (child x c)

theorem NotesAreTrue.mono (notes : NotesAreTrue x R a D) (le : a' ≤ a) : NotesAreTrue x R a' D :=
  ⟨notes.exact, fun c entry => (notes.entries c entry).imp_right (·.mono le)⟩

/-- The table is true of the configuration `x`. -/
structure TableIsTrue (b : Table W) (x : W.Config) (θ a : ℕ) (D' : Notes W) : Prop where
  fix : ∀ j : W.Cell × Bool, Fixed b.U j.1 → x j = b.x₀ j
  cells : ∀ c h, b.cells c = some h → h = child x c
  exact : Exact x b.heights
  /-- A published label without a height is above the present cut-off `θ`. -/
  now : ∀ h, b.listed h → (∃ t, b.heights h t) ∨ ¬HeightLe x h θ
  /-- If it is an entry of the other party, it was published earlier, and is above the earlier cut-off `a`. -/
  old : ∀ c ∈ D'.entries, b.listed (child x c) → (∃ t, b.heights (child x c) t) ∨ ¬HeightLe x (child x c) a

/-- The configuration `x` holds the table and the entries of both parties. Eve's cut-off is `θ`, and it was `θ + γ`
before this turn. -/
structure Coupled (b : Table W) (x : W.Config) (R : W.Cell → Prop) (θ γ : ℕ) (y y' : W.Config) (D D' : Notes W) :
    Prop where
  table : TableIsTrue b x θ (θ + γ) D'
  apart : Apart b y y' D D'
  merges : Merges b.U b.Z x R γ y y' D D'

/-! ## The entries do not interfere with the restriction -/

/-- The label belongs to the restriction or to a small table. -/
def Table.Covers (b : Table W) (h : W.Label) : Prop := h ∈ b.Z ∨ ¬W.Unfixed h

theorem Table.covers_parent (fixed : Fixed b.U c) : b.Covers (W.parent c) :=
  fixed.imp_left fun mem => mem_union_left _ (mem_image_of_mem _ mem)

theorem Table.covers_child (fixed : Fixed b.U c) : b.Covers (child b.x₀ c) :=
  fixed.imp (fun mem => mem_union_right _ (mem_image_of_mem _ mem)) (unfixed_child _ c).not.2

theorem WellFormed.not_covers (notes : WellFormed b y D) (entry : c ∈ D.entries) : ¬b.Covers (child y c) :=
  not_or.2 ⟨notes.outside c entry, fun small => notes.free c entry (.inr ((unfixed_child y c).not.1 small))⟩

namespace Coupled
variable (coupled : Coupled b x R θ γ y y' D D')
include coupled

/-- Only a fixed cell leads to a covered label. -/
theorem fixed_of_covers (node : Reach ∅ x (W.parent c)) (covered : b.Covers (child x c)) : Fixed b.U c := by
  obtain ⟨-, apart, merges⟩ := coupled
  by_contra free
  have mem : child x c ∈ b.Z := covered.resolve_right fun small => free (.inr ((unfixed_child x c).not.1 small))
  obtain own | other := merges.closed c free node (by simp [mem])
  · exact apart.own.not_covers own (merges.own.child_eq own ▸ covered)
  · exact apart.other.not_covers other (merges.other.child_eq other ▸ covered)

/-- So a path that ends in a fixed cell lies wholly in the restriction. -/
theorem height_from_restriction (path : HeightLe x h t)
    (last : ∀ c, Reach ∅ x (W.parent c) → child x c = h → Fixed b.U c) : HeightVia W.root (Fixed b.U) b.x₀ h t := by
  induction path with
  | base root low => exact .base root low
  | @step c t _ path correct ih =>
    have fixed := last c (HeightLe.reach path) rfl
    exact .step' fixed (child_congr (coupled.table.fix (c, false) fixed)).symm
      (ih fun d node leads => coupled.fixed_of_covers node (leads ▸ b.covers_parent fixed))
      ((isCorrect_congr (coupled.table.fix (c, true) fixed)).1 correct)

/-- The heights that the restriction gives are exact. -/
theorem exact_restriction : Exact x (HeightVia W.root (Fixed b.U) b.x₀) where
  sound bound := bound.congr (fun _ _ root => .base root le_rfl) fun c _ fixed _ _ correct =>
    ⟨trivial, child_congr (coupled.table.fix (c, false) fixed),
      (isCorrect_congr (coupled.table.fix (c, true) fixed)).2 correct⟩
  complete bound path := by
    refine ⟨_, le_rfl, coupled.height_from_restriction path ?_⟩
    rintro c node rfl
    obtain ⟨_, root, -⟩ | ⟨d, fixed, leads, -⟩ := bound.inv
    · exact absurd root (not_root_child x c _)
    · exact coupled.fixed_of_covers node (leads ▸ b.covers_child fixed)

/-- **A party that believes a label to be alive knows its height.** -/
theorem believes_iff (notes : Exact x D.heights) (alive : Believes b D h s) : Believes b D h t ↔ HeightLe x h t :=
  have exact := coupled.exact_restriction.or (coupled.table.exact.or notes)
  let ⟨_, _, bound⟩ := alive
  ⟨fun ⟨_, le, bound⟩ => (exact.sound bound).mono le, exact.complete bound⟩

/-! ## The height of an entry -/

/-- An entry is the only node with its label. -/
theorem eq_entry (entry : c ∈ D.entries) (node : Reach ∅ x (W.parent d)) (same : child x d = child y c) : d = c := by
  obtain ⟨table, apart, merges⟩ := coupled
  have free : ¬Fixed b.U d := fun fixed => apart.own.not_covers entry <| by
    rw [← same, child_congr (table.fix (d, false) fixed)]
    exact b.covers_child fixed
  obtain own | other := merges.closed d free node (by simp [same, apart.own.seen c entry])
  · exact apart.own.distinct d own c entry (merges.own.child_eq own ▸ same)
  · exact absurd (merges.other.child_eq other ▸ same).symm (apart.labels c entry d other)

/-- So its height comes from its parent. -/
theorem height_entry_iff (entry : c ∈ D.entries) :
    HeightLe x (child x c) t ↔ IsCorrect x c ∧ HeightLe x (W.parent c) (t + W.drop c) :=
  heightLe_child_iff fun _ node same => coupled.eq_entry entry node (same.trans (coupled.merges.own.child_eq entry))

end Coupled
end WalkingOut.Oracle.Ideal
