import Mathlib
import Shared.LinearAlgebra.Subspaces

/-!
# Flats and bases of a family of linear forms

Most of Section 5 makes no distinction between the variables and the rows, and works for any spanning family of nonzero
forms. A flat is the set of all the forms in the span of some of them. Equivalently, as in Section 3, it is the set of all
the forms that vanish on some subspace.
-/

noncomputable section

open Finset
open Submodule (span)

namespace List123

/-- A family of nonzero linear forms in the variables `σ`, indexed by `E`, that spans all the linear forms. -/
class Arrangement (K σ : outParam Type*) (E : Type*) [Field K] [Fintype σ] where
  /-- The coefficients of the form `e`. Its value at the point `v` is `f e ⬝ᵥ v`. -/
  f : E → σ → K
  f_ne_zero : ∀ e, f e ≠ 0
  spans : span K (Set.range f) = ⊤

export Arrangement (f)

variable {K σ E : Type*} [Field K] [Fintype σ] [Arrangement K σ E] {B C X : Finset E} {e x : E} {v : σ → K}

/-- All the forms of `C` vanish at `v`. -/
def Vanishes (C : Finset E) (v : σ → K) : Prop := ∀ e ∈ C, f e ⬝ᵥ v = 0

theorem Vanishes.subset (h : Vanishes B v) (hC : C ⊆ B) : Vanishes C v := fun e he => h e (hC he)

theorem vanishes_iff_mem_perp : Vanishes C v ↔ v ∈ (span K (f '' (C : Set E))).perp := by
  simp [Submodule.mem_perp_span, Vanishes]

/-- The forms of `B` are linearly independent. -/
abbrev Independent (B : Finset E) : Prop := LinearIndepOn K f (B : Set E)

/-! ## Flats -/

section
variable [Fintype E]

open Classical in
/-- The flat spanned by `C`. -/
def flat (C : Finset E) : Finset E := {e | f e ∈ span K (f '' (C : Set E))}

theorem mem_flat_iff_mem_span : e ∈ flat C ↔ f e ∈ span K (f '' (C : Set E)) := by simp [flat]

/-- It consists of the forms that vanish wherever those of `C` do. -/
theorem mem_flat : e ∈ flat C ↔ ∀ v, Vanishes C v → f e ⬝ᵥ v = 0 := by
  simp only [vanishes_iff_mem_perp, ← Submodule.mem_perp', Submodule.perp_perp, mem_flat_iff_mem_span]

theorem subset_flat : C ⊆ flat C := fun e he => mem_flat.2 fun _ h => h e he

theorem vanishes_flat : Vanishes (flat C) v ↔ Vanishes C v :=
  ⟨fun h => h.subset subset_flat, fun h _ he => mem_flat.1 he v h⟩

/-- `B` is a basis of the flat `X`. -/
structure IsBasisOf (X B : Finset E) : Prop where
  independent : Independent B
  flat_eq : flat B = X

/-- `B` is a basis of all the linear forms. -/
abbrev IsBasis (B : Finset E) : Prop := IsBasisOf univ B

theorem IsBasis.mem_flat (hB : IsBasis B) (e : E) : e ∈ flat B := hB.flat_eq ▸ mem_univ e

theorem IsBasis.span_eq_top (hB : IsBasis B) : span K (f '' (B : Set E)) = ⊤ := by
  rw [eq_top_iff, ← Arrangement.spans (E := E), Submodule.span_le, Set.range_subset_iff]
  exact fun e => mem_flat_iff_mem_span.1 (hB.mem_flat e)

theorem IsBasis.card_eq (hB : IsBasis B) : #B = Fintype.card σ := by
  have := finrank_span_eq_card hB.independent.linearIndependent
  rw [← Set.image_eq_range, hB.span_eq_top] at this
  simpa using this.symm

end

/-! ## Dual vectors -/

variable [DecidableEq E]

theorem vanishes_insert : Vanishes (insert e C) v ↔ f e ⬝ᵥ v = 0 ∧ Vanishes C v := by simp [Vanishes]

/-- Two zeros of `C` combine to a zero of one more form. -/
theorem Vanishes.eliminate {v' : σ → K} (h : Vanishes C v) (h' : Vanishes C v') (e : E) :
    Vanishes (insert e C) ((f e ⬝ᵥ v) • v' - (f e ⬝ᵥ v') • v) :=
  vanishes_insert.2 ⟨by simp [mul_comm], fun x hx => by simp [h x hx, h' x hx]⟩

protected theorem Independent.erase (hB : Independent B) (x : E) : Independent (B.erase x) :=
  hB.mono (coe_subset.2 (erase_subset x B))

/-- Each of some independent forms is `1` at a point where the others vanish. -/
theorem Independent.exists_dual (hB : Independent B) (hx : x ∈ B) : ∃ v, Vanishes (B.erase x) v ∧ f x ⬝ᵥ v = 1 := by
  simpa only [vanishes_iff_mem_perp, coe_erase] using Submodule.exists_mem_perp_dotProduct_eq_one (hB.notMem_span hx)

/-- Such a point. For a basis `B` these are the dual basis, and `dual B x` is the paper's `v_C` for `C = B - x`. -/
def dual (B : Finset E) (x : E) : σ → K := Classical.epsilon fun v => Vanishes (B.erase x) v ∧ f x ⬝ᵥ v = 1

theorem Independent.vanishes_dual (hB : Independent B) (hx : x ∈ B) : Vanishes (B.erase x) (dual B x) :=
  (Classical.epsilon_spec (hB.exists_dual hx)).1

theorem Independent.apply_dual (hB : Independent B) (he : e ∈ B) (hx : x ∈ B) :
    f e ⬝ᵥ dual B x = if e = x then 1 else 0 := by
  split_ifs with h
  · exact h ▸ (Classical.epsilon_spec (hB.exists_dual hx)).2
  · exact hB.vanishes_dual hx e (mem_erase.2 ⟨h, he⟩)

theorem Independent.vanishes_sub (hB : Independent B) (v : σ → K) : Vanishes B (v - ∑ x ∈ B, (f x ⬝ᵥ v) • dual B x) := by
  intro e he
  simp +contextual [dotProduct_sum, hB.apply_dual he, he]

variable [Fintype E]

/-- The dual vectors give the coefficients of a form of the flat spanned by `B`. -/
theorem Independent.expand (hB : Independent B) (he : e ∈ flat B) : f e = ∑ x ∈ B, (f e ⬝ᵥ dual B x) • f x := by
  classical
  ext i
  simpa [dotProduct_sum, sub_eq_zero, mul_comm] using mem_flat.1 he _ (hB.vanishes_sub (Pi.single i 1))

/-- The forms of a basis are coordinates. -/
theorem IsBasis.sum_dual (hB : IsBasis B) (v : σ → K) : ∑ x ∈ B, (f x ⬝ᵥ v) • dual B x = v := by
  symm
  simpa [vanishes_iff_mem_perp, hB.span_eq_top, sub_eq_zero] using hB.independent.vanishes_sub v

/-! ## Exchange -/

/-- A basis of the flat spanned by `B - x` is completed to one of the flat spanned by `B` by any form that lies in the second
flat and not in the first. -/
theorem IsBasisOf.complete (hC : IsBasisOf (flat (B.erase x)) C) (hx : x ∈ B) (he : e ∈ flat B)
    (he' : e ∉ flat (B.erase x)) : IsBasisOf (flat B) (insert e C) where
  independent := by
    rw [← hC.flat_eq, mem_flat_iff_mem_span] at he'
    simpa only [Independent, coe_insert] using hC.independent.insert he'
  flat_eq := by
    have exchange : x ∈ flat (insert e (B.erase x)) := by
      rw [← insert_erase hx] at he
      simp only [mem_flat_iff_mem_span, coe_insert, Set.image_insert_eq] at he he' ⊢
      exact mem_span_insert_exchange he he'
    suffices ∀ v, Vanishes (insert e C) v ↔ Vanishes B v by ext; simp only [mem_flat, this]
    intro v
    rw [vanishes_insert, ← vanishes_flat, hC.flat_eq, vanishes_flat]
    exact ⟨fun h => insert_erase hx ▸ vanishes_insert.2 ⟨mem_flat.1 exchange v (vanishes_insert.2 h), h.2⟩,
      fun h => ⟨mem_flat.1 he _ h, h.subset (erase_subset _ _)⟩⟩

theorem IsBasis.exchange (hB : IsBasis B) (hx : x ∈ B) (he : f e ⬝ᵥ dual B x ≠ 0) : IsBasis (insert e (B.erase x)) := by
  rw [IsBasis, ← hB.flat_eq]
  exact .complete ⟨hB.independent.erase x, rfl⟩ hx (hB.mem_flat e)
    fun h => he (List123.mem_flat.1 h _ (hB.independent.vanishes_dual hx))

end List123
