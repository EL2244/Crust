import FregeModP.Matchings.Board
import FregeModP.Matchings.Order
/-!
# Survivors on part of the board, and their products

The functional of Lemma 9.2 is a product over blocks. We say what is needed of it in a way that makes sense for any
set of vertices, and show that this passes to the product of two functionals on disjoint sets.
-/
noncomputable section
namespace FregeModP
open Finset
variable {p m n D : ℕ} {A A₁ A₂ : Set (Vertex m n)} {σ τ μ μ₁ μ₂ : Finset (Cell m n)} {v : Vertex m n}

/-- The rows and columns of the cells `σ`. -/
def coveredBy (σ : Finset (Cell m n)) : Set (Vertex m n) := {v | ∃ e ∈ σ, e ∈ cellsAt v}

theorem mem_coveredBy : v ∈ coveredBy σ ↔ ∃ e ∈ σ, e ∈ cellsAt v := Iff.rfl

theorem coveredBy_mono (sub : σ ⊆ τ) : coveredBy σ ⊆ coveredBy τ := fun _ ⟨e, he, hv⟩ => ⟨e, sub he, hv⟩

theorem coveredBy_union (σ τ : Finset (Cell m n)) : coveredBy (σ ∪ τ) = coveredBy σ ∪ coveredBy τ := by
  ext v
  simp only [mem_coveredBy, mem_union, Set.mem_union, or_and_right, exists_or]

theorem row_mem_coveredBy {e : Cell m n} (he : e ∈ σ) : .inl e.1 ∈ coveredBy σ := ⟨e, he, by simp⟩

theorem column_mem_coveredBy {e : Cell m n} (he : e ∈ σ) : .inr e.2 ∈ coveredBy σ := ⟨e, he, by simp⟩

theorem unmatched_eq_indicator : unmatched p v = indicator p fun ν => v ∉ coveredBy ν.1 := by
  rw [unmatched, sum_monomial subset_rfl, indicator_not]
  simp only [mem_coveredBy, and_comm]

/-- A linear functional on the functions of the board; in other words, a weighted list of matchings. -/
abbrev Functional (p m n : ℕ) := Module.Dual (ZMod p) (Matching m n → ZMod p)

/-- The matchings in the list `Λ` use only the vertices `A`. -/
def LivesOn (Λ : Functional p m n) (A : Set (Vertex m n)) : Prop :=
  ∀ f g, (∀ ν : Matching m n, coveredBy ν.1 ⊆ A → f ν = g ν) → Λ f = Λ g

/-- `Λ` is a fake solution on the vertices `A`. The first monomial on which it is not zero, by size and also by weight,
is that of its marks `μ`. It survives for `D` degrees beyond the size of `μ`. -/
structure IsSurvivor (Λ : Functional p m n) (A : Set (Vertex m n)) (μ : Finset (Cell m n)) (D : ℕ) : Prop where
  livesOn : LivesOn Λ A
  marks : Λ (monomial p μ) = 1
  smaller : ∀ σ, #σ < #μ → Λ (monomial p σ) = 0
  lighter : ∀ σ, Lighter σ μ → Λ (monomial p σ) = 0
  tests : ∀ σ, #σ < #μ + D → ∀ v ∈ A, Λ (monomial p σ * unmatched p v) = 0

/-- Some fake solution on the vertices `A` has the marks `μ` and survives for `D` degrees. -/
def Survives (p : ℕ) (A : Set (Vertex m n)) (μ : Finset (Cell m n)) (D : ℕ) : Prop :=
  ∃ Λ : Functional p m n, IsSurvivor Λ A μ D

variable {Λ Λ₁ Λ₂ : Functional p m n}

theorem IsSurvivor.vanishes (h : IsSurvivor Λ .univ μ D) : ∀ f ∈ (board p m n).I (#μ + D), Λ f = 0 := by
  refine (Submodule.span_le (p := LinearMap.ker Λ)).2 ?_
  rintro _ ⟨σ, v, size, rfl⟩
  exact h.tests σ size v trivial

theorem IsSurvivor.coveredBy_subset [Fact p.Prime] (h : IsSurvivor Λ A μ D) : coveredBy μ ⊆ A := by
  by_contra outside
  have zero := h.livesOn (monomial p μ) 0 fun ν inside =>
    (monomial_apply ν).trans (ite_eq_right fun sub => outside ((coveredBy_mono sub).trans inside))
  simp [h.marks] at zero

namespace Functional

/-- The union of two matchings, if that is a matching. -/
def glue (ν₁ ν₂ : Matching m n) : Matching m n :=
  open Classical in if h : IsMatching (ν₁.1 ∪ ν₂.1) then ⟨_, h⟩ else ν₁

theorem glue_eq (disjoint : Disjoint A₁ A₂) {ν₁ ν₂ : Matching m n} (h₁ : coveredBy ν₁.1 ⊆ A₁)
    (h₂ : coveredBy ν₂.1 ⊆ A₂) : (glue ν₁ ν₂).1 = ν₁.1 ∪ ν₂.1 := by
  have apart (e) (he : e ∈ ν₁.1) (x) (hx : x ∈ ν₂.1) : e.1 = x.1 ↔ e.2 = x.2 :=
    iff_of_false (fun eq => disjoint.notMem_of_mem_left (h₁ (row_mem_coveredBy he)) (eq ▸ h₂ (row_mem_coveredBy hx)))
      fun eq => disjoint.notMem_of_mem_left (h₁ (column_mem_coveredBy he)) (eq ▸ h₂ (column_mem_coveredBy hx))
  rw [glue, dite_eq_left]
  intro e he x hx
  rcases mem_union.1 he with he | he <;> rcases mem_union.1 hx with hx | hx
  exacts [ν₁.2 e he x hx, apart e he x hx, by simpa only [eq_comm] using apart x hx e he, ν₂.2 e he x hx]

/-- The list of all combinations of a matching from `Λ₁` with one from `Λ₂`. -/
def product (Λ₁ Λ₂ : Functional p m n) : Functional p m n :=
  Λ₁ ∘ₗ LinearMap.pi fun ν₁ => Λ₂ ∘ₗ LinearMap.funLeft (ZMod p) (ZMod p) (glue ν₁)

theorem product_apply (f : Matching m n → ZMod p) :
    product Λ₁ Λ₂ f = Λ₁ fun ν₁ => Λ₂ fun ν₂ => f (glue ν₁ ν₂) := rfl

open Classical in
/-- The cells of `σ` in the rows of `A`. -/
def part (A : Set (Vertex m n)) (σ : Finset (Cell m n)) : Finset (Cell m n) := {e ∈ σ | .inl e.1 ∈ A}

theorem mem_part {e : Cell m n} : e ∈ part A σ ↔ e ∈ σ ∧ .inl e.1 ∈ A := by simp [part]

theorem card_parts (A : Set (Vertex m n)) (σ : Finset (Cell m n)) : #(part A σ) + #(part Aᶜ σ) = #σ := by
  classical
  convert card_filter_add_card_filter_not (s := σ) (fun e => Sum.inl e.1 ∈ A) <;> ext <;> simp [mem_part]

theorem parts_union (disjoint : Disjoint A₁ A₂) (h₁ : coveredBy σ ⊆ A₁) (h₂ : coveredBy τ ⊆ A₂) :
    part A₁ (σ ∪ τ) = σ ∧ part A₁ᶜ (σ ∪ τ) = τ := by
  have inside (e) (he : e ∈ σ) : .inl e.1 ∈ A₁ := h₁ (row_mem_coveredBy he)
  have outside (e) (he : e ∈ τ) : .inl e.1 ∉ A₁ := disjoint.notMem_of_mem_right (h₂ (row_mem_coveredBy he))
  constructor <;> ext e <;> simp only [mem_part, mem_union, Set.mem_compl_iff]
  · exact ⟨fun h => h.1.resolve_right (outside e · h.2), fun h => ⟨.inl h, inside e h⟩⟩
  · exact ⟨fun h => h.1.resolve_left (h.2 <| inside e ·), fun h => ⟨.inr h, outside e h⟩⟩

theorem subset_iff_parts (A : Set (Vertex m n)) : σ ⊆ τ ↔ part A σ ⊆ part A τ ∧ part Aᶜ σ ⊆ part Aᶜ τ := by
  simp only [subset_iff, mem_part, Set.mem_compl_iff, ← forall_and]
  exact forall_congr' fun e => by tauto

/-- The first difference between two matchings lies in one of the two parts. -/
theorem lighter_parts (A : Set (Vertex m n)) (h : Lighter σ μ) :
    Lighter (part A σ) (part A μ) ∨ Lighter (part Aᶜ σ) (part Aᶜ μ) := by
  obtain ⟨e, mem, notMem, same⟩ := h
  have within (A : Set (Vertex m n)) (he : .inl e.1 ∈ A) : Lighter (part A σ) (part A μ) :=
    ⟨e, mem_part.2 ⟨mem, he⟩, fun h => notMem (mem_part.1 h).1, fun x hx => by simp only [mem_part, same x hx]⟩
  exact (em _).imp (within A) (within Aᶜ)

/-- **The product formula (9.1)**, for a function `f` that factors over the two sets of vertices. -/
theorem product_formula (disjoint : Disjoint A₁ A₂) (h₁ : LivesOn Λ₁ A₁) (h₂ : LivesOn Λ₂ A₂)
    (σ : Finset (Cell m n)) (f f₁ f₂ : Matching m n → ZMod p)
    (factors : ∀ ν₁ ν₂, coveredBy ν₁.1 ⊆ A₁ → coveredBy ν₂.1 ⊆ A₂ → f (glue ν₁ ν₂) = f₁ ν₁ * f₂ ν₂) :
    product Λ₁ Λ₂ (monomial p σ * f) = Λ₁ (monomial p (part A₁ σ) * f₁) * Λ₂ (monomial p (part A₁ᶜ σ) * f₂) := by
  rw [product_apply, mul_comm (Λ₁ _), ← smul_eq_mul (Λ₂ _), ← map_smul]
  refine h₁ _ _ fun ν₁ inside₁ => ?_
  rw [Pi.smul_apply, smul_eq_mul, mul_comm (Λ₂ _), ← smul_eq_mul _ (Λ₂ _), ← map_smul]
  refine h₂ _ _ fun ν₂ inside₂ => ?_
  simp only [Pi.smul_apply, smul_eq_mul, Pi.mul_apply, monomial_apply, subset_iff_parts (σ := σ) A₁,
    glue_eq disjoint inside₁ inside₂, parts_union disjoint inside₁ inside₂, factors ν₁ ν₂ inside₁ inside₂]
  simp only [boole_mul, ite_zero_mul_ite_zero]

end Functional

open Functional in
/-- **Survivors on disjoint sets of vertices combine.** A test for one set has to spend as many degrees on the other as
that has marks, or else it is passed anyway. -/
theorem Survives.union [Fact p.Prime] (first : Survives p A₁ μ₁ D) (second : Survives p A₂ μ₂ D)
    (disjoint : Disjoint A₁ A₂) : Survives p (A₁ ∪ A₂) (μ₁ ∪ μ₂) D := by
  classical
  obtain ⟨Λ₁, h₁⟩ := first
  obtain ⟨Λ₂, h₂⟩ := second
  have formula := product_formula disjoint h₁.livesOn h₂.livesOn
  have value (σ) : product Λ₁ Λ₂ (monomial p σ) = Λ₁ (monomial p (part A₁ σ)) * Λ₂ (monomial p (part A₁ᶜ σ)) := by
    simpa only [mul_one] using formula σ 1 1 1 (by simp)
  obtain ⟨part₁, part₂⟩ := parts_union disjoint h₁.coveredBy_subset h₂.coveredBy_subset
  have marks : #μ₁ + #μ₂ = #(μ₁ ∪ μ₂) := by rw [← card_parts A₁ (μ₁ ∪ μ₂), part₁, part₂]
  refine ⟨product Λ₁ Λ₂, fun f g agree => ?_, ?_, fun σ size => ?_, fun σ lighter => ?_, fun σ size v hv => ?_⟩
  · refine h₁.livesOn _ _ fun ν₁ inside₁ => h₂.livesOn _ _ fun ν₂ inside₂ => agree _ ?_
    rw [glue_eq disjoint inside₁ inside₂, coveredBy_union]
    exact Set.union_subset_union inside₁ inside₂
  · rw [value, part₁, part₂, h₁.marks, h₂.marks, mul_one]
  · rw [value, mul_eq_zero]
    exact Or.imp (h₁.smaller _) (h₂.smaller _) (by have := card_parts A₁ σ; omega)
  · rw [value, mul_eq_zero]
    exact Or.imp (h₁.lighter _) (h₂.lighter _) (by simpa only [part₁, part₂] using lighter_parts A₁ lighter)
  · have := card_parts A₁ σ
    rcases hv with hv | hv
    · rw [formula σ _ (unmatched p v) 1, mul_one, mul_eq_zero]
      · exact Or.imp (h₁.tests _ · v hv) (h₂.smaller _) (by omega)
      · intro ν₁ ν₂ inside₁ inside₂
        have : v ∉ coveredBy ν₂.1 := fun h => disjoint.notMem_of_mem_left hv (inside₂ h)
        simp [unmatched_eq_indicator, glue_eq disjoint inside₁ inside₂, coveredBy_union, this]
    · rw [formula σ _ 1 (unmatched p v), mul_one, mul_eq_zero]
      · exact Or.imp (h₁.smaller _) (h₂.tests _ · v hv) (by omega)
      · intro ν₁ ν₂ inside₁ inside₂
        have : v ∉ coveredBy ν₁.1 := fun h => disjoint.notMem_of_mem_right hv (inside₁ h)
        simp [unmatched_eq_indicator, glue_eq disjoint inside₁ inside₂, coveredBy_union, this]

end FregeModP
