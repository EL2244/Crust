import RelationGap.Background.Topology.Convex

/-!
# Cocycles with values in a group

A singular 1-cocycle with values in a group Γ, which need not be abelian, is the same as a homomorphism from the
fundamental groupoid to Γ. It needs no base point.
-/

noncomputable section

open Set

namespace RelationGap

variable {X Y Z Γ : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z] [TopologicalConvexSpace Z]
  [Group Γ] {A : Set X} {c : C(Δ 1, X) → Γ}

/-- On every singular triangle in A, `c` takes the same value on the long side as on the two short sides together. -/
def IsCocycle (A : Set X) (c : C(Δ 1, X) → Γ) : Prop :=
  ∀ σ : C(Δ 2, X), (∀ x, σ x ∈ A) → c (σ.comp (face 1)) = c (σ.comp (face 2)) * c (σ.comp (face 0))

/-- The cocycle `c`, changed by the coboundary of `g`. -/
def gauge (g : X → Γ) (c : C(Δ 1, X) → Γ) (σ : C(Δ 1, X)) : Γ := g (σ (vertex 0)) * c σ * (g (σ (vertex 1)))⁻¹

namespace IsCocycle

theorem comp (hc : IsCocycle A c) (f : C(Y, X)) {B : Set Y} (hf : ∀ y ∈ B, f y ∈ A) :
    IsCocycle B fun σ => c (f.comp σ) := fun σ hσ => hc (f.comp σ) fun x => hf _ (hσ x)

theorem mono (hc : IsCocycle A c) {B : Set X} (h : B ⊆ A) : IsCocycle B c := hc.comp (.id X) h

theorem map (hc : IsCocycle A c) {Γ' : Type} [Group Γ'] (φ : Γ →* Γ') : IsCocycle A fun σ => φ (c σ) :=
  fun σ hσ => (congrArg φ (hc σ hσ)).trans (map_mul φ _ _)

protected theorem gauge (hc : IsCocycle A c) (g : X → Γ) : IsCocycle A (gauge g c) := fun σ hσ => by
  simp only [gauge, hc σ hσ, ContinuousMap.comp_apply, face_vertex]
  show g (σ (vertex 0)) * _ * (g (σ (vertex 2)))⁻¹ =
    g (σ (vertex 0)) * _ * (g (σ (vertex 1)))⁻¹ * (g (σ (vertex 1)) * _ * (g (σ (vertex 2)))⁻¹)
  simp [mul_assoc]

theorem const (hc : IsCocycle A c) {a : X} (ha : a ∈ A) : c (.const _ a) = 1 :=
  left_eq_mul.1 (hc (.const _ a) fun _ => ha)

theorem edge_mul_edge (hc : IsCocycle A c) (f : C(Z, X)) (hf : ∀ z, f z ∈ A) (p q r : Z) :
    c (edge f p q) * c (edge f q r) = c (edge f p r) := by
  simpa using (hc (triangle f p q r) fun _ => hf _).symm

/-- A cocycle takes the same value on the two ways round a square. -/
theorem square (hc : IsCocycle A c) (H : C(I × Δ 1, X)) (hH : ∀ z, H z ∈ A) {σ τ α β : C(Δ 1, X)}
    (hσ : ∀ x, H (0, x) = σ x) (hτ : ∀ x, H (1, x) = τ x) (hα : ∀ x, H (affine ![0, 1] x, vertex 0) = α x)
    (hβ : ∀ x, H (affine ![0, 1] x, vertex 1) = β x) : c σ * c β = c α * c τ := by
  have hv : (![vertex 0, vertex 1] : Fin 2 → Δ 1) = vertex := funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩)
  have h := (hc.edge_mul_edge H hH (0, vertex 0) (0, vertex 1) (1, vertex 1)).trans
    (hc.edge_mul_edge H hH _ (1, vertex 0) _).symm
  convert h using 3 <;> ext <;> simp [edge, hv, affine_vertex_eq_id, hσ, hτ, hα, hβ]

/-- In a convex space, an edge may be straightened. -/
theorem comp_eq_edge (hc : IsCocycle A c) (f : C(Z, X)) (hf : ∀ z, f z ∈ A) (σ : C(Δ 1, Z)) :
    c (f.comp σ) = c (edge f (σ (vertex 0)) (σ (vertex 1))) := by
  have h := hc.square { toFun p := f (lineMap (σ p.2) (affine ![σ (vertex 0), σ (vertex 1)] p.2) p.1) }
    (fun _ => hf _) (σ := f.comp σ) (τ := edge f (σ (vertex 0)) (σ (vertex 1))) (α := .const _ (f (σ (vertex 0))))
    (β := .const _ (f (σ (vertex 1)))) (by simp) (by simp [edge]) (by simp) (by simp)
  simpa [hc.const (hf _)] using h

variable {x y z : X}

theorem homotopic (hc : IsCocycle univ c) {γ δ : Path x y} : γ.Homotopic δ → c γ.toEdge = c δ.toEdge := by
  rintro ⟨H⟩
  have h := hc.square { toFun p := H (p.1, affine ![0, 1] p.2) } (fun _ => trivial) (σ := γ.toEdge) (τ := δ.toEdge)
    (α := .const _ x) (β := .const _ y) (fun _ => H.apply_zero _) (fun _ => H.apply_one _) (by simp) (by simp)
  simpa [hc.const (mem_univ _)] using h

theorem trans (hc : IsCocycle univ c) (γ : Path x y) (δ : Path y z) :
    c (γ.trans δ).toEdge = c γ.toEdge * c δ.toEdge := by
  rw [Path.toEdge, ← hc.edge_mul_edge _ (fun _ => trivial) 0 I.half 1]
  congr 2 <;> ext s
  · simpa [← I.lineMap_eq, lineMap, Path.toEdge, edge] using trans_first_half γ δ (affine ![0, 1] s)
  · simpa [← I.lineMap_eq, lineMap, Path.toEdge, edge] using trans_second_half γ δ (affine ![0, 1] s)

end IsCocycle

end RelationGap
