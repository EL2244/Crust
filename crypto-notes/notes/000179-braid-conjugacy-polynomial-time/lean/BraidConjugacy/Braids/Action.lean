import Shared.Algebra.Groups.ReducedWords

/-!
# Braids act on loops

Put pegs at the positions `0, 1, 2, …` of a row. The loops that avoid them form the free group `F`, whose generator
`of i` goes around peg `i`. Throughout the proof a braid is the automorphism of `F` that it induces, where the paper has
a mapping class. The file `Presentation` shows that nothing is lost in this way. Using infinitely many pegs lets the
braid groups on all intervals of strands be subgroups of one group.
-/

noncomputable section

namespace BraidConjugacy

open FreeGroup

/-- The group of loops. -/
abbrev F : Type := FreeGroup ℕ

/-- A word in the generators of `F` or in the Artin generators. -/
abbrev Word : Type := List (ℕ × Bool)

/-- Artin's automorphism for the swap of the pegs `i` and `i + 1`. -/
def swapPegs (i : ℕ) : MulAut F :=
  let f : F →* F := lift fun j => if j = i then of i * of (i + 1) * (of i)⁻¹ else if j = i + 1 then of i else of j
  let g : F →* F :=
    lift fun j => if j = i then of (i + 1) else if j = i + 1 then (of (i + 1))⁻¹ * of i * of (i + 1) else of j
  have gf : g.comp f = .id F := ext_hom _ _ fun j => by
    by_cases h : j = i <;> by_cases h' : j = i + 1 <;> simp [f, g, h, h', mul_assoc]
  have fg : f.comp g = .id F := ext_hom _ _ fun j => by
    by_cases h : j = i <;> by_cases h' : j = i + 1 <;> simp [f, g, h, h', mul_assoc]
  f.toMulEquiv g gf fg

/-- Braids on any number of strands. -/
def Braid : Type := Subgroup.closure (Set.range swapPegs)

instance : Group Braid := inferInstanceAs (Group (Subgroup.closure (Set.range swapPegs)))

instance : MulDistribMulAction Braid F :=
  inferInstanceAs (MulDistribMulAction (Subgroup.closure (Set.range swapPegs)) F)

/-- The Artin generator that crosses the strands `i` and `i + 1`. -/
def σ (i : ℕ) : Braid := ⟨swapPegs i, Subgroup.subset_closure ⟨i, rfl⟩⟩

theorem σ_smul_of (i j : ℕ) :
    σ i • (of j : F) = if j = i then of i * of (i + 1) * (of i)⁻¹ else if j = i + 1 then of i else of j :=
  lift_apply_of

theorem σ_inv_smul_of (i j : ℕ) : (σ i)⁻¹ • (of j : F) =
    if j = i then of (i + 1) else if j = i + 1 then (of (i + 1))⁻¹ * of i * of (i + 1) else of j :=
  lift_apply_of

/-- A braid is determined by what it does to the generators. -/
theorem Braid.ext {β γ : Braid} (h : ∀ i, β • (of i : F) = γ • of i) : β = γ :=
  Subtype.ext <| MulEquiv.ext fun x =>
    (DFunLike.congr_fun (ext_hom (MulDistribMulAction.toMonoidHom F β) (MulDistribMulAction.toMonoidHom F γ) h) x :)

/-- The braid that a word stands for. -/
def braid (w : Word) : Braid := evalWord σ w

@[simp] theorem braid_nil : braid [] = 1 := rfl

theorem braid_cons (l : ℕ × Bool) (w : Word) : braid (l :: w) = cond l.2 (σ l.1) (σ l.1)⁻¹ * braid w := evalWord_cons l

@[simp] theorem braid_append (u v : Word) : braid (u ++ v) = braid u * braid v := evalWord_append

@[simp] theorem braid_invRev (w : Word) : braid (invRev w) = (braid w)⁻¹ := evalWord_invRev

theorem braid_surjective : Function.Surjective braid := fun β =>
  (mem_closure_range_iff.1 β.2).imp fun w h =>
    Subtype.ext ((map_evalWord (f := σ) (w := w) (Subgroup.closure (Set.range swapPegs)).subtype).trans h)

/-! ## Intervals of strands -/

/-- The braids on the strands `lo, …, hi - 1`. -/
def Br (lo hi : ℕ) : Subgroup Braid := Subgroup.closure (σ '' {i | lo ≤ i ∧ i + 1 < hi})

/-- The loops among the pegs `lo, …, hi - 1`. -/
def Fr (lo hi : ℕ) : Subgroup F := Subgroup.closure (of '' {i | lo ≤ i ∧ i < hi})

/-- The word in the Artin generators involves only the strands `lo, …, hi - 1`. -/
def OnStrands (lo hi : ℕ) (w : Word) : Prop := ∀ l ∈ w, lo ≤ l.1 ∧ l.1 + 1 < hi

/-- The word `x_lo ⋯ x_(hi-1)`. -/
def aroundWord (lo hi : ℕ) : Word := (List.range' lo (hi - lo)).map (·, true)

/-- The round loop around the pegs `lo, …, hi - 1`. On `n` strands, `around 0 n` is the boundary. -/
def around (lo hi : ℕ) : F := mk (aroundWord lo hi)

/-- The braids on `n` strands that fix every loop of `X`. -/
def fixing (n : ℕ) (X : Set F) : Subgroup Braid := Br 0 n ⊓ fixingSubgroup Braid X

theorem mem_fixing {n : ℕ} {X : Set F} {β : Braid} : β ∈ fixing n X ↔ β ∈ Br 0 n ∧ ∀ x ∈ X, β • x = x :=
  and_congr_right' (mem_fixingSubgroup_iff Braid)

end BraidConjugacy
