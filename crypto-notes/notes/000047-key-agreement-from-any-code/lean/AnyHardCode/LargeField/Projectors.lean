import AnyHardCode.Basic.Subspaces.Definitions
import AnyHardCode.Codes.Matrices

/-! # A projector is a graph that determines the code

A projector onto a code is a matrix whose rows are codewords and that fixes every codeword. We read it as a graph on the
points, in which the weight of the pair `(α, β)` is the coefficient of `β` in the image of `α`. This is the paper's `P̂`.
Masks act on such graphs by permuting the vertices. -/

noncomputable section
namespace AnyHardCode.LargeField

/-- Ordered pairs of points. -/
abbrev Pair (F : Type) [Field F] (n : ℕ) : Type := Point F n × Point F n

variable {F : Type} [Field F] {n : ℕ} {x y : Code F n} {t : F} {P : Pair F n → F}

/-- The matrix of a graph: its weights on the pairs of unit vectors. -/
def entry (P : Pair F n → F) (i k : Fin n) : F := P ((i, 1), (k, 1))

/-- For `t = 1`, the graph `P` is a projector onto `x`. In general it multiplies the codewords by `t`, so that the
conditions are linear in `t` and `P` together. -/
structure IsProjector (x : Code F n) (t : F) (P : Pair F n → F) : Prop where
  scalars : ∀ γ : Pair F n, γ.2.2 * P γ = γ.1.2 * entry P γ.1.1 γ.2.1
  rows : ∀ i, entry P i ∈ x
  fixes : ∀ v ∈ x, ∀ k, ∑ i, v i * entry P i k = t * v k

/-- The projector that is given by the echelon form. -/
def projector (x : Code F n) (γ : Pair F n) : F := γ.1.2 * x.rows γ.1.1 γ.2.1 * (γ.2.2⁻¹ : Fˣ)

theorem isProjector_projector (x : Code F n) : IsProjector x 1 (projector x) := by
  have entries : entry (projector x) = x.rows := by
    funext i k
    simp [entry, projector]
  refine ⟨fun γ => ?_, entries ▸ x.rows_mem, fun v mem k => ?_⟩
  · rw [entries, projector, mul_comm, Units.inv_mul_cancel_right]
  · rw [entries, one_mul]
    exact congrFun (Submodule.project_of_mem mem) k

/-- A mask takes the projectors onto a code to the projectors onto its image. -/
theorem IsProjector.of_smul {g : Mask F n} (h : IsProjector (g • x) t P) : IsProjector x t fun γ => P (g • γ) := by
  have conjugate (i k) : g.scale k * entry (fun γ => P (g • γ)) i k = g.scale i * entry P (g.perm i) (g.perm k) := by
    have := h.scalars (g • (i, 1), g • (k, 1))
    simp only [Mask.smul_fst, Mask.smul_snd, mul_one] at this
    exact this
  refine ⟨fun γ => (g.scale γ.2.1).mul_right_inj.1 ?_, fun i => ?_, fun v mem k => (g.scale k).mul_right_inj.1 ?_⟩
  · have := h.scalars (g • γ.1, g • γ.2)
    simp only [Mask.smul_fst, Mask.smul_snd, Units.val_mul] at this
    show _ * (_ * P (g • γ.1, g • γ.2)) = _
    linear_combination this - γ.1.2 * conjugate γ.1.1 γ.2.1
  · have row : g.onWords (entry (fun γ => P (g • γ)) i) = (g.scale i : F) • entry P (g.perm i) := by
      funext j
      obtain ⟨k, rfl⟩ := g.perm.surjective j
      exact (g.onWords_perm _ k).trans (conjugate i k)
    exact Mask.onWords_mem_smul.1 (row ▸ Submodule.smul_mem _ _ (h.rows _))
  · have := h.fixes _ (Mask.onWords_mem_smul.2 mem) (g.perm k)
    rw [← Equiv.sum_comp g.perm, Mask.onWords_perm] at this
    rw [Finset.mul_sum, mul_left_comm _ t, ← this]
    exact Finset.sum_congr rfl fun i _ => by rw [Mask.onWords_perm]; linear_combination v i * conjugate i k

theorem isProjector_smul_iff {g : Mask F n} : IsProjector (g • x) t P ↔ IsProjector x t fun γ => P (g • γ) := by
  refine ⟨.of_smul, fun h => ?_⟩
  rw [← inv_smul_smul g x] at h
  simpa only [smul_inv_smul] using h.of_smul

/-- A projector determines its code. -/
theorem IsProjector.le (hx : IsProjector x 1 P) (hy : IsProjector y 1 P) : x ≤ y := fun v mem => by
  have : v = ∑ i, v i • entry P i := funext fun k => by simpa [Finset.sum_apply] using (hx.fixes v mem k).symm
  rw [this]
  exact y.sum_mem fun i _ => y.smul_mem _ (hy.rows i)

/-! ## The attack -/

variable {C : Type}

/-- Some projector onto `x` has equal weights at pairs of the same color. -/
def Fits (x : Code F n) (color : Pair F n → C) : Prop :=
  ∃ P, IsProjector x 1 P ∧ ∀ γ δ, color γ = color δ → P γ = P δ

/-- If a projector fits the colors, then a mask that preserves the colors preserves the code. -/
theorem Fits.smul_eq {color : Pair F n → C} (fits : Fits x color) {z : Mask F n} (preserves : ∀ γ, color (z • γ) = color γ) :
    z • x = x := by
  obtain ⟨P, onto_x, constant⟩ := fits
  have onto_image : IsProjector (z • x) 1 P := by
    rwa [isProjector_smul_iff, funext fun γ => constant _ _ (preserves γ)]
  exact le_antisymm (onto_image.le onto_x) (onto_x.le onto_image)

/-- The first color of a pair: the scalar that takes one point to the other, if they are in the same column. -/
def ratio (γ : Pair F n) : Option Fˣ := if γ.1.1 = γ.2.1 then some (γ.1.2⁻¹ * γ.2.2) else none

@[simp] theorem ratio_smul (g : Mask F n) (γ : Pair F n) : ratio (g • γ) = ratio γ := by
  show ratio (g • γ.1, g • γ.2) = _
  by_cases h : γ.1.1 = γ.2.1 <;> simp [ratio, h, mul_assoc]

/-- A map of the points that preserves the ratios comes from a mask. -/
theorem exists_mask {π : Point F n → Point F n} (h : ∀ α β, ratio (π α, π β) = ratio (α, β)) :
    ∃ g : Mask F n, ∀ α, g • α = π α := by
  have injective : Function.Injective fun i => (π (i, 1)).1 := fun i k (eq : (π (i, 1)).1 = (π (k, 1)).1) => by
    by_contra ne
    simpa [ratio, eq, ne] using h (i, 1) (k, 1)
  refine ⟨⟨.ofBijective _ (Finite.injective_iff_bijective.1 injective), fun i => (π (i, 1)).2⟩, fun α => ?_⟩
  have same : (π (α.1, 1)).1 = (π α).1 ∧ (π (α.1, 1)).2⁻¹ * (π α).2 = α.2 := by simpa [ratio] using h (α.1, 1) α
  exact Prod.ext same.1 (inv_mul_eq_iff_eq_mul.1 same.2).symm

/-- The matrix that sends the unit vectors where `π` sends them. -/
def matrixOf (π : Point F n → Point F n) : Mat F n := .of fun i j => if j = (π (i, 1)).1 then (π (i, 1)).2 else 0

theorem matrixOf_smul (g : Mask F n) : matrixOf (fun α : Point F n => g • α) = g.toMatrix := by
  ext i j
  simp [matrixOf, Mask.toMatrix]

end AnyHardCode.LargeField
