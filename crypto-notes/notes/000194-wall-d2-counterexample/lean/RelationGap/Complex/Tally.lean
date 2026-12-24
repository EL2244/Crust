import RelationGap.Background.Homology.Chains

/-!
# The tally of a square

The *tally* of a map from the square to a space E is its class in homology relative to a subspace A. It is additive when the
square is cut along a line that is mapped into A, and it changes sign under reflection.
-/

noncomputable section

open Set Finsupp
open Set.Icc (convexComb)

namespace RelationGap

variable {E : Type} [TopologicalSpace E] (A : Set E) (H : C(I × I, E))

/-- The square as a chain: the cone from the point `o` on its four sides. -/
def squareFrom (o : I × I) : Chain (I × I) 2 :=
  single (triangle (.id _) o (0, 0) (0, 1)) 1 + single (triangle (.id _) o (0, 1) (1, 1)) 1 +
  single (triangle (.id _) o (1, 1) (1, 0)) 1 + single (triangle (.id _) o (1, 0) (0, 0)) 1

/-- The image of the square, modulo boundaries and chains in A. -/
def tally : Chain E 2 ⧸ relBoundaries univ A 2 := (relBoundaries univ A 2).mkQ (Chain.map H (squareFrom (0, 0)))

/-- The affine map from the square onto the rectangle with opposite corners (t₀, s₀) and (t₁, s₁). -/
def rectangle (t₀ t₁ s₀ s₁ : I) : C(I × I, I × I) where toFun p := (convexComb t₀ t₁ p.1, convexComb s₀ s₁ p.2)

@[simp] theorem rectangle_apply (t₀ t₁ s₀ s₁ : I) (p : I × I) :
    rectangle t₀ t₁ s₀ s₁ p = (convexComb t₀ t₁ p.1, convexComb s₀ s₁ p.2) := rfl

theorem triangle_comp_rectangle (t₀ t₁ s₀ s₁ : I) (p q r : I × I) :
    triangle (H.comp (rectangle t₀ t₁ s₀ s₁)) p q r =
      triangle H (rectangle t₀ t₁ s₀ s₁ p) (rectangle t₀ t₁ s₀ s₁ q) (rectangle t₀ t₁ s₀ s₁ r) := by
  ext1 x
  have hx : x 0 = 1 - x 1 - x 2 := by linarith [Fin.sum_univ_three x, stdSimplex.sum_eq_one x]
  refine congrArg H ?_
  ext <;> simp [affine_prod, I.coe_affine, Fin.sum_univ_three, hx] <;> ring

/-- The tally of a rectangle whose sides lie on lines that are mapped into A is an alternating sum over its corners. -/
theorem exists_potential : ∃ φ : I → I → Chain E 2 ⧸ relBoundaries univ A 2, ∀ {t₀ t₁ s₀ s₁ : I},
    (∀ s, H (t₀, s) ∈ A) → (∀ s, H (t₁, s) ∈ A) → (∀ t, H (t, s₀) ∈ A) → (∀ t, H (t, s₁) ∈ A) →
      tally A (H.comp (rectangle t₀ t₁ s₀ s₁)) = φ t₀ s₁ - φ t₀ s₀ - φ t₁ s₁ + φ t₁ s₀ := by
  obtain ⟨T, hT⟩ : ∃ T : I × I → I × I → I × I → _,
      ∀ p q r, (relBoundaries univ A 2).mkQ (single (triangle H p q r) 1) = T p q r := ⟨_, fun _ _ _ => rfl⟩
  -- The four faces of a tetrahedron add up to zero, so the class of a triangle is a sum over its sides.
  obtain ⟨w, hw⟩ : ∃ w : I × I → I × I → _, ∀ p q r, T p q r = w p q + w q r - w p r := by
    refine ⟨T (0, 0), fun p q r => ?_⟩
    have hface (i : Fin 4) : (H.comp (affine ![(0, 0), p, q, r])).comp (face i) =
        ![triangle H p q r, triangle H (0, 0) q r, triangle H (0, 0) p r, triangle H (0, 0) p q] i := by
      rw [ContinuousMap.comp_assoc, affine_comp_face]
      fin_cases i <;> exact congrArg (fun v => H.comp (affine v)) (funext fun j => by fin_cases j <;> rfl)
    have h : (relBoundaries univ A 2).mkQ (boundary (single (H.comp (affine ![(0, 0), p, q, r])) 1)) = 0 :=
      (Submodule.Quotient.mk_eq_zero _).2 (boundary_mem_relBoundaries (by simp))
    rw [boundary_single, Fin.sum_univ_four] at h
    simp only [hface, map_add, map_smul] at h
    rw [← sub_eq_zero, ← h]
    simp [-Submodule.mkQ_apply, hT]
    abel
  -- A triangle in A counts for nothing, so w is additive along a line that is mapped into A.
  have flat {p q r} (h : ∀ x, triangle H p q r x ∈ A) : w q r = w p r - w p q := by
    have : T p q r = 0 := hT p q r ▸ (Submodule.Quotient.mk_eq_zero _).2
      (chainsIn_le_relBoundaries (single_mem_chainsIn h))
    rw [← sub_eq_zero, ← this, hw]; abel
  have const {t : I} {v : Fin 3 → I} (x : Δ 2) (h : ∀ i, v i = t) : affine v x = t := by rw [funext h, affine_const]
  have row {t} (h : ∀ s, H (t, s) ∈ A) (s s') := flat (p := (t, 0)) (q := (t, s)) (r := (t, s')) fun x => by
    rw [triangle, ContinuousMap.comp_apply, affine_prod, const (t := t) x fun i => by fin_cases i <;> rfl]
    exact h _
  have column {s} (h : ∀ t, H (t, s) ∈ A) (t t') := flat (p := (0, s)) (q := (t, s)) (r := (t', s)) fun x => by
    rw [triangle, ContinuousMap.comp_apply, affine_prod,
      const (t := s) (v := fun i => (![(0, s), (t, s), (t', s)] i).2) x fun i => by fin_cases i <;> rfl]
    exact h _
  refine ⟨fun t s => w (t, 0) (t, s) - w (0, s) (t, s), fun {t₀ t₁ s₀ s₁} h₀ h₁ k₀ k₁ => ?_⟩
  have hmap (H : C(I × I, E)) (p q r) : H.comp (triangle (.id _) p q r) = triangle H p q r := rfl
  simp only [tally, squareFrom, map_add, Chain.map_single, hmap, triangle_comp_rectangle, hT, hw, rectangle_apply,
    Icc.convexComb_zero, Icc.convexComb_one]
  rw [row h₀ s₀ s₁, column k₁ t₀ t₁, row h₁ s₁ s₀, column k₀ t₁ t₀]
  abel

@[simp] theorem rectangle_whole : rectangle 0 1 0 1 = .id _ := by ext1; simp

/-- The four sides of the square are mapped into A. -/
structure Framed : Prop where
  bottom (s : I) : H (0, s) ∈ A
  top (s : I) : H (1, s) ∈ A
  left (t : I) : H (t, 0) ∈ A
  right (t : I) : H (t, 1) ∈ A

namespace Framed

variable {A H} (h : Framed A H)
include h

theorem tally_cut_row (hm : ∀ s, H (I.half, s) ∈ A) :
    tally A H = tally A (H.comp (rectangle 0 I.half 0 1)) + tally A (H.comp (rectangle I.half 1 0 1)) := by
  obtain ⟨φ, hφ⟩ := exists_potential A H
  have whole := hφ h.bottom h.top h.left h.right
  rw [rectangle_whole, H.comp_id] at whole
  rw [whole, hφ h.bottom hm h.left h.right, hφ hm h.top h.left h.right]; abel

theorem tally_cut_column (hm : ∀ t, H (t, I.half) ∈ A) :
    tally A H = tally A (H.comp (rectangle 0 1 0 I.half)) + tally A (H.comp (rectangle 0 1 I.half 1)) := by
  obtain ⟨φ, hφ⟩ := exists_potential A H
  have whole := hφ h.bottom h.top h.left h.right
  rw [rectangle_whole, H.comp_id] at whole
  rw [whole, hφ h.bottom h.top h.left hm, hφ h.bottom h.top hm h.right]; abel

theorem tally_reflect : tally A H = -tally A (H.comp (rectangle 0 1 1 0)) := by
  obtain ⟨φ, hφ⟩ := exists_potential A H
  have whole := hφ h.bottom h.top h.left h.right
  rw [rectangle_whole, H.comp_id] at whole
  rw [whole, hφ h.bottom h.top h.right h.left]; abel

end Framed

end RelationGap
