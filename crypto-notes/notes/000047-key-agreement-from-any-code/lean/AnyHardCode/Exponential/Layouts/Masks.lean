import AnyHardCode.Exponential.ColumnsTime
import AnyHardCode.Exponential.Cycle.Setting
import AnyHardCode.Exponential.Layouts.Time

/-! # The masks of a layout

They permute the named columns, and act by arbitrary masks on the rest and on the free columns, separately. -/

noncomputable section
namespace AnyHardCode
open Complexity Equiv

namespace Layout
variable {F : Type} [Field F] {n y cap : ℕ} (L : Layout F n y)

/-- The masks of a layout, in three parts. -/
abbrev Masks : Type := Perm L.named × Mask.on (F := F) L.rest × Mask.on (F := F) L.free

theorem lift_mem_on (σ : Perm L.named) : L.lift (Perm.ofSubtype σ) ∈ Mask.on L.named :=
  Mask.mem_on_iff.2 fun i h => by simp [lift, Perm.ofSubtype_apply_of_not_mem σ h]

/-- The three parts as one mask. -/
def toMask (valid : L.Valid cap) : L.Masks →* Mask F n :=
  .mk' (fun g => L.lift (Perm.ofSubtype g.1) * (g.2.1.1 * g.2.2.1)) fun g h => by
    have named : ∀ i ∈ L.named, i ∉ L.free := fun i hi => (L.mem_named.1 hi).elim (fun ⟨k, h⟩ => h ▸ valid.anchor_notMem_free k)
      fun ⟨j, h⟩ => Finset.disjoint_left.1 (valid.cell_disjoint_free j) h
    have outer := (Mask.commute_of_on (L.lift_mem_on h.1) g.2.1.2 fun _ hi h => (L.mem_rest.1 h).1 hi).mul_right
      (Mask.commute_of_on (L.lift_mem_on h.1) g.2.2.2 named)
    have inner := Mask.commute_of_on h.2.1.2 g.2.2.2 fun _ h => (L.mem_rest.1 h).2
    rw [outer.symm.mul_mul_mul_comm, inner.symm.mul_mul_mul_comm, ← map_mul, ← map_mul]
    rfl

/-- The first part acts on the names. -/
abbrev onNames : MulAction L.Masks L.named where
  smul g w := g.1 w
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

/-- The second part acts on the points. Nothing is ever claimed about the third. -/
abbrev onPoints : MulAction L.Masks (Point F n) where
  smul g s := g.2.1.1 • s
  one_smul := one_smul (Mask F n)
  mul_smul g h := mul_smul g.2.1.1 h.2.1.1

/-- A transposition of two names or of two points. -/
def move (o o' : L.named ⊕ Point F n) : L.Masks :=
  o.elim (fun v => o'.elim (fun w => (swap v w, 1)) fun _ => 1) fun s => o'.elim (fun _ => 1) fun t =>
    if h : s.1 ∈ L.rest ∧ t.1 ∈ L.rest then
      (1, ⟨Mask.movePoint s t, Mask.mem_on.2 fun _ hu =>
        Mask.movePoint_smul (ne_of_mem_of_not_mem h.1 hu).symm (ne_of_mem_of_not_mem h.2 hu).symm⟩, 1)
    else 1

theorem isMover : letI := L.onNames; letI := L.onPoints; IsMover L.move := by
  let _ := L.onNames
  let _ := L.onPoints
  rintro g (v | s)
  · refine ⟨congrArg Sum.inl (swap_apply_left ..), ?_⟩
    rintro (w | t) fixed
    · have fixed : g.1 w = w := Sum.inl_injective fixed
      have : g.1 w = g.1 v → w = v := (g.1.injective ·)
      exact congrArg Sum.inl (show swap v (g.1 v) w = w by rw [swap_apply_def]; grind)
    · exact congrArg Sum.inr (one_smul (Mask F n) t)
  · by_cases inside : s.1 ∈ L.rest
    · rw [show L.move (.inr s) (g • .inr s) = _ from dite_eq_left ⟨inside, Mask.perm_inside g.2.1.2 inside⟩]
      refine ⟨congrArg Sum.inr Mask.movePoint_smul_left, ?_⟩
      rintro (w | t) fixed
      exacts [rfl, congrArg Sum.inr (Mask.movePoint_fixes (g := g.2.1.1) (Sum.inr_injective fixed))]
    · rw [show L.move (.inr s) (g • .inr s) = 1 from dite_eq_right fun h => inside h.1]
      exact ⟨(one_smul _ _).trans (congrArg Sum.inr (Mask.mem_on.1 g.2.1.2 s inside).symm), fun _ _ => one_smul _ _⟩

end Layout

/-! ## Polynomial time -/

variable {α : Type} {e : α → Tree} {G : α → Type} [∀ a, Coded (G a)]

theorem PGroup.subgroup [∀ a, Group (G a)] (h : PGroup e G) (H : ∀ a, Subgroup (G a)) : PGroup e fun a => H a :=
  ⟨h.bounded.imp fun _ h => ⟨h.1, fun a g => h.2 a g.1⟩, h.one,
    (h.mul.pull (fun p : Σ a, H a × H a => ⟨p.1, p.2.1, p.2.2⟩) PTree.self :),
    (h.inv.pull (fun p : Σ a, H a => ⟨p.1, p.2⟩) PTree.self :)⟩

end AnyHardCode
