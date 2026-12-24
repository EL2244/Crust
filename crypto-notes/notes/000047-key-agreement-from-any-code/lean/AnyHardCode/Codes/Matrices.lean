import AnyHardCode.Codes.Masks
import Shared.Probability.Basic

/-! # Masks as monomial matrices

The statements speak of generator matrices and monomial matrices, and the proofs of subspaces and the group `Mask`. -/

noncomputable section
namespace AnyHardCode
open Matrix LinearCode

variable {F : Type} [Field F] {n : ℕ}

/-- The monomial matrix of a mask, which acts on row vectors. -/
def Mask.toMatrix (g : Mask F n) : Mat F n := .of fun i j => if j = g.perm i then g.scale i else 0

theorem Mask.vecMul_toMatrix (g : Mask F n) (v : Fin n → F) : v ᵥ* g.toMatrix = g.onWords v := by
  funext j
  obtain ⟨i, rfl⟩ := g.perm.surjective j
  simp [vecMul, dotProduct, Mask.toMatrix, mul_comm]

theorem ofGenerator_mul (x h : Mat F n) : ofGenerator (x * h) = (ofGenerator x).map h.vecMulLinear := by
  rw [ofGenerator, ofGenerator, Submodule.map_span, ← Set.range_comp]
  rfl

theorem ofGenerator_mul_toMatrix (x : Mat F n) (g : Mask F n) :
    ofGenerator (x * g.toMatrix) = g • (ofGenerator x : Code F n) := by
  rw [ofGenerator_mul, Mask.smul_eq_map, LinearMap.ext (f := g.toMatrix.vecMulLinear) g.vecMul_toMatrix]

theorem isMask_iff {h : Mat F n} : IsMask h ↔ ∃ g : Mask F n, g.toMatrix = h := by
  constructor
  · rintro ⟨σ, support⟩
    refine ⟨⟨σ, fun i => Units.mk0 (h i (σ i)) ((support i _).2 rfl)⟩, ?_⟩
    ext i j
    by_cases eq : j = σ i
    · simp [Mask.toMatrix, eq]
    · simpa [Mask.toMatrix, eq] using (not_not.1 (mt (support i j).1 eq)).symm
  · rintro ⟨g, rfl⟩
    exact ⟨g.perm, fun i j => by simp [Mask.toMatrix]⟩

theorem unmasks_toMatrix {x x' : Mat F n} {g : Mask F n} :
    Unmasks x x' g.toMatrix ↔ g • (ofGenerator x : Code F n) = ofGenerator x' := by
  rw [Unmasks, ofGenerator_mul_toMatrix, and_iff_right (isMask_iff.2 ⟨g, rfl⟩)]

theorem unmasks_iff {x x' h : Mat F n} :
    Unmasks x x' h ↔ ∃ g : Mask F n, g.toMatrix = h ∧ g • (ofGenerator x : Code F n) = ofGenerator x' := by
  refine ⟨fun unmasks => ?_, fun ⟨g, eq, maps⟩ => eq ▸ unmasks_toMatrix.2 maps⟩
  obtain ⟨g, rfl⟩ := isMask_iff.1 unmasks.1
  exact ⟨g, rfl, unmasks_toMatrix.1 unmasks⟩

theorem exists_unmasks_iff {x x' : Mat F n} :
    (∃ h, Unmasks x x' h) ↔ ∃ g : Mask F n, g • (ofGenerator x : Code F n) = ofGenerator x' :=
  ⟨fun ⟨_, h⟩ => (unmasks_iff.1 h).imp fun _ => And.right, fun ⟨_, h⟩ => ⟨_, unmasks_toMatrix.2 h⟩⟩

/-- Being a mask can be checked entry by entry. -/
theorem isMask_iff_entries {h : Mat F n} :
    IsMask h ↔ (∀ i, ∃ k, ∀ j, h i j ≠ 0 ↔ j = k) ∧ ∀ i i' j, h i j ≠ 0 → h i' j ≠ 0 → i = i' := by
  refine ⟨fun ⟨σ, support⟩ => ⟨fun i => ⟨_, support i⟩, fun i i' j hi hi' =>
    σ.injective (((support i j).1 hi).symm.trans ((support i' j).1 hi'))⟩, fun ⟨rows, columns⟩ => ?_⟩
  choose σ support using rows
  have injective : Function.Injective σ := fun i i' eq => columns i i' (σ i) ((support ..).2 rfl) ((support ..).2 eq)
  exact ⟨.ofBijective σ injective.bijective_of_finite, support⟩

end AnyHardCode
