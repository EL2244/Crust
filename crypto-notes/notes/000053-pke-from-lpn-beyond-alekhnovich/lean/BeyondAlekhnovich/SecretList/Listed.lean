import BeyondAlekhnovich.Conventions.Families
import BeyondAlekhnovich.Conventions.CosetRules
import BeyondAlekhnovich.Conventions.Tuples

/-!
# Random combinations of one secret list

The form of Proposition 15.1, and how it behaves under linear maps.
-/

noncomputable section
namespace BeyondAlekhnovich
open Complexity Cryptography Filter Shared

section
variable {I J R C : Type} [Fintype I] [Fintype J] [Fintype R] [Fintype C]

/-- A uniform element of `F + S` is `(A(Hᵢ) + Fᵢ)ᵢ` with fresh uniform `Hᵢ`. The families of the list `A` have widths of
at most `ρ` that add up to at most `total`, and all the `Fᵢ` lie in one border of width `ε`. -/
def Listed (ρ total ε : ℝ) (S : Submodule F2 (I → Fam J R C)) (F : I → Fam J R C) : Prop :=
  Thin ε (Function.uncurry F) ∧ ∃ 𝒜, ThinlySpanned ρ total 𝒜 ∧ S = tuplesIn I 𝒜

/-- Lemma 9.4(b) for double families. -/
theorem Thin.strips_each {K X : Type} [Fintype K] [Fintype X] {ε : ℝ} {F : I → Fam J R C}
    (h : Thin ε (Function.uncurry F)) (L : K × X → J → F2) :
    Thin ε (Function.uncurry fun i => BeyondAlekhnovich.strips L (F i)) := by
  classical
  exact (h.strips fun (s : (I × K) × X) k => if k.1 = s.1.1 then L (s.1.2, s.2) k.2 else 0).congr fun j r c => by
    simp [Function.uncurry, Fintype.sum_prod_type_right]

end

/-- Double families with the indices `I`, `J`, `R` and `C` can be random combinations of a secret list, plus thin
noise. -/
def HasList {h d p m : ℕ} (I : Index h) (J : Index d) (R : Index p) (C : Index m) (ρ total ε : ℕ → ℝ) : Prop :=
  CosetCanLookUniform (V := fun n => I n → Fam (J n) (R n) (C n)) fun n => Listed (ρ n) (total n) (ε n)

/-- The digits may be regrouped, and the bounds weakened. -/
theorem HasList.mono {h d p m p' m' : ℕ} {I : Index h} {J : Index d} {R : Index p} {C : Index m} {R' : Index p'} {C' : Index m'}
    {ρ total ε ρ' total' ε' : ℕ → ℝ} (list : HasList I J R C ρ total ε) (rows : p' = p) (columns : m' = m)
    (le : ∀ᶠ n in atTop, ρ n ≤ ρ' n ∧ total n ≤ total' n ∧ ε n ≤ ε' n) : HasList I J R' C' ρ' total' ε' := by
  refine CosetCanLookUniform.map list (le.mono fun n ⟨hρ, ht, hε⟩ => ?_)
  let r := R'.equiv R rows n
  let c := C'.equiv C columns n
  have onto := restrict_surjective (Function.injective_id (α := J n)) r.injective c.injective
  refine ⟨(restrict id r c).compLeft (I n), onto.comp_left, ?_⟩
  rintro _ F ⟨thin, 𝒜, spanned, rfl⟩
  have hr := (Fintype.card_congr r).symm
  have hc := (Fintype.card_congr c).symm
  exact ⟨(thin.restrict id r c hr hc).mono hε, _,
    (spanned.map _ fun _ _ _ h => h.restrict id r c hr hc).mono hρ ht, (tuplesIn_map _).symm⟩

end BeyondAlekhnovich
