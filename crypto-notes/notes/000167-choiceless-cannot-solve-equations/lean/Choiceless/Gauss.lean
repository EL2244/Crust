import Choiceless.Gauss.Tables
import Choiceless.Statements
/-!
# Solvability can be decided in polynomial time

A Turing machine first checks that its input is the structure of a linear system. It then reads off a square matrix,
with a row and a column for every element, and runs Gaussian elimination on it.
-/
namespace Choiceless
open Finset Matrix
open scoped Classical
noncomputable section

variable {p : ℕ}

/-! ## Checking the input -/

namespace FinStructure
variable (𝔄 : FinStructure (linear p))

def HasRhs (x : 𝔄.Elem) (γ : ZMod p) : Prop := 𝔄.rel (.rhs γ) ![x]
def HasCoeff (x y : 𝔄.Elem) (γ : {γ : ZMod p // γ ≠ 0}) : Prop := 𝔄.rel (.coeff γ) ![x, y]

/-- Right-hand sides and coefficients are unique, and a coefficient links an equation to an unknown. -/
def IsSystem : Prop :=
  (∀ x γ γ', 𝔄.HasRhs x γ → 𝔄.HasRhs x γ' → γ = γ') ∧
  (∀ x y γ γ', 𝔄.HasCoeff x y γ → 𝔄.HasCoeff x y γ' → γ = γ') ∧
  ∀ x y γ, 𝔄.HasCoeff x y γ → (∃ b, 𝔄.HasRhs x b) ∧ ¬∃ b, 𝔄.HasRhs y b

end FinStructure

section
variable {L : LinearSystem p} {𝔄 : FinStructure (linear p)} (g : Iso L.toStructure 𝔄)

theorem Iso.hasRhs (x γ) : 𝔄.HasRhs (g x) γ ↔ ∃ q, x = .inr q ∧ L.rhs q = γ := g.unary_iff (.rhs γ) x

theorem Iso.hasCoeff (x y γ) : 𝔄.HasCoeff (g x) (g y) γ ↔ ∃ q u, x = .inr q ∧ y = .inl u ∧ L.coeff q u = γ :=
  g.binary_iff (.coeff γ) x y

include g in
/-- The structure of a system passes the check. -/
theorem Iso.isSystem : 𝔄.IsSystem := by
  simp only [FinStructure.IsSystem, g.surjective.forall, g.hasRhs, g.hasCoeff]
  refine ⟨?_, ?_, ?_⟩
  · rintro x γ γ' ⟨q, rfl, rfl⟩ ⟨q', ⟨⟩, rfl⟩; rfl
  · rintro x y γ γ' ⟨q, u, rfl, rfl, h⟩ ⟨q', u', ⟨⟩, ⟨⟩, h'⟩; exact Subtype.ext (h.symm.trans h')
  · rintro x y γ ⟨q, u, rfl, rfl, -⟩; simp

end

/-! ## Reading off the matrix -/

variable [NeZero p]

namespace FinStructure
variable (𝔄 : FinStructure (linear p))

/-- The right-hand side of `x`, or 0 if it has none. -/
def rhs (x : 𝔄.Elem) : ZMod p := ∑ γ, if 𝔄.HasRhs x γ then γ else 0

/-- The coefficient of `y` in `x`, or 0 if it has none. -/
def matrix : Matrix 𝔄.Elem 𝔄.Elem (ZMod p) := .of fun x y => ∑ γ, if 𝔄.HasCoeff x y γ then γ.1 else 0

variable {𝔄}

theorem IsSystem.rhs_eq (h : 𝔄.IsSystem) {x γ} (has : 𝔄.HasRhs x γ) : 𝔄.rhs x = γ := by
  rw [rhs, Fintype.sum_eq_single γ fun γ' ne => ite_eq_right fun has' => ne (h.1 x _ _ has' has), ite_eq_left has]

theorem IsSystem.hasCoeff_iff (h : 𝔄.IsSystem) {x y γ} : 𝔄.HasCoeff x y γ ↔ 𝔄.matrix x y = γ := by
  have key (γ) (has : 𝔄.HasCoeff x y γ) : 𝔄.matrix x y = γ := by
    rw [matrix, of_apply, Fintype.sum_eq_single γ fun γ' ne => ite_eq_right fun has' => ne (h.2.1 x y _ _ has' has),
      ite_eq_left has]
  refine ⟨key γ, fun eq => by_contra fun no => γ.2 (eq.symm.trans (sum_eq_zero fun γ' _ => ite_eq_right fun has => ?_))⟩
  exact no (Subtype.ext ((key γ' has).symm.trans eq) ▸ has)

/-- A structure that passes the check is the structure of a system. -/
theorem IsSystem.exists_system (h : 𝔄.IsSystem) : ∃ L : LinearSystem p, Nonempty (Iso L.toStructure 𝔄) := by
  let IsEquation (x : 𝔄.Elem) := ∃ b, 𝔄.HasRhs x b
  let g : {x // ¬IsEquation x} ⊕ {x // IsEquation x} ≃ 𝔄.Elem := (Equiv.sumComm _ _).trans (Equiv.sumCompl IsEquation)
  refine ⟨{ Unknown := {x // ¬IsEquation x}, Equation := {x // IsEquation x}
            coeff := 𝔄.matrix.submatrix (↑) (↑), rhs := fun q => 𝔄.rhs q }, ⟨Iso.ofEquiv g ?_⟩⟩
  rintro _ (γ | γ) x <;> rw [← FinVec.map_eq]
  · show 𝔄.HasRhs (g (x 0)) γ ↔ ∃ q, x 0 = .inr q ∧ 𝔄.rhs q = γ
    generalize x 0 = x
    refine ⟨fun has => ?_, ?_⟩
    · obtain u | q := x
      exacts [(u.2 ⟨γ, has⟩).elim, ⟨q, rfl, h.rhs_eq has⟩]
    · rintro ⟨⟨q, b, has⟩, rfl, rfl⟩
      rwa [h.rhs_eq has]
  · show 𝔄.HasCoeff (g (x 0)) (g (x 1)) γ ↔ ∃ q u, x 0 = .inr q ∧ x 1 = .inl u ∧ 𝔄.matrix q u = γ
    generalize x 1 = y, x 0 = x
    refine ⟨fun has => ?_, ?_⟩
    · obtain ⟨hx, hy⟩ := h.2.2 _ _ _ has
      obtain u | q := x
      · exact (u.2 hx).elim
      obtain u | q' := y
      exacts [⟨q, u, rfl, rfl, h.hasCoeff_iff.1 has⟩, (hy q'.2).elim]
    · rintro ⟨q, u, rfl, rfl, coeff⟩
      exact h.hasCoeff_iff.2 coeff

end FinStructure

/-- The square matrix is that of the system, with extra rows and columns of zeros. -/
theorem Iso.solvable_iff {L : LinearSystem p} {𝔄 : FinStructure (linear p)} (g : Iso L.toStructure 𝔄) :
    L.Solvable ↔ ∃ X, 𝔄.matrix *ᵥ X = 𝔄.rhs := by
  have rhs (x) : 𝔄.rhs (g x) = Sum.elim (fun _ => 0) L.rhs x := by
    cases x <;> simp [FinStructure.rhs, g.hasRhs]
  have row (u y) : 𝔄.matrix (g (.inl u)) (g y) = 0 := by simp [FinStructure.matrix, g.hasCoeff]
  have column (x q) : 𝔄.matrix (g x) (g (.inr q)) = 0 := by simp [FinStructure.matrix, g.hasCoeff]
  have coeff (q u) : 𝔄.matrix (g (.inr q)) (g (.inl u)) = L.coeff q u := by
    by_cases zero : L.coeff q u = 0
    · refine zero ▸ sum_eq_zero fun γ _ => ite_eq_right ?_
      simpa [g.hasCoeff, zero] using γ.2.symm
    · exact g.isSystem.hasCoeff_iff.1 ((g.hasCoeff _ _ ⟨_, zero⟩).2 ⟨q, u, rfl, rfl, rfl⟩)
  have solves (X) : 𝔄.matrix *ᵥ X = 𝔄.rhs ↔ L.coeff *ᵥ (fun u => X (g (.inl u))) = L.rhs := by
    simp [funext_iff, g.surjective.forall, mulVec, dotProduct, ← g.bijective.sum_comp, rhs, row, column, coeff]
  simp only [solves]
  exact ⟨fun ⟨X, h⟩ => ⟨fun x => Sum.elim X 0 (g.symm x), by simpa using h⟩, fun ⟨X, h⟩ => ⟨_, h⟩⟩

/-- The structure of a system determines whether it is solvable. -/
theorem LinearSystem.mem_solvableSystems_iff (L : LinearSystem p) : L.toStructure ∈ solvableSystems p ↔ L.Solvable :=
  have refl : Iso L.toStructure L.toStructure := .refl ..
  ⟨fun ⟨_, h, ⟨g⟩⟩ => refl.solvable_iff.2 (g.solvable_iff.1 h), fun h => ⟨L, h, ⟨refl⟩⟩⟩

/-- The test that the machine carries out. -/
theorem FinStructure.mem_solvableSystems_iff (𝔄 : FinStructure (linear p)) :
    𝔄 ∈ solvableSystems p ↔ 𝔄.IsSystem ∧ ∃ X, 𝔄.matrix *ᵥ X = 𝔄.rhs := by
  refine ⟨fun ⟨L, h, ⟨g⟩⟩ => ⟨g.isSystem, g.solvable_iff.1 h⟩, fun ⟨system, h⟩ => ?_⟩
  obtain ⟨L, ⟨g⟩⟩ := system.exists_system
  exact ⟨L, g.solvable_iff.2 h, ⟨g⟩⟩

/-- **Solvability is a polynomial-time property.** -/
theorem solvability_in_polyTime : SolvabilityInPolyTime := fun p _ => by
  refine ⟨fun 𝔄 𝔅 g ⟨L, solvable, ⟨f⟩⟩ => ⟨L, solvable, ⟨g.comp f⟩⟩, ?_⟩
  simp only [FinStructure.mem_solvableSystems_iff]
  unfold FinStructure.IsSystem FinStructure.matrix FinStructure.rhs
  dsimp only [FinStructure.HasRhs, FinStructure.HasCoeff]
  polytime [polyTime_symbol (τ := linear p) .rhs, polyTime_symbol (τ := linear p) .coeff]

end
end Choiceless
