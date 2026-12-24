import TwoRelators.Topology.Cocycles

/-!
# Complexes with a base vertex, and their edge paths

The vertex `0` serves as base point. A list `[v₀, …, vₘ₋₁]` stands for the edge path `v₀, …, vₘ₋₁, 0`, which has `m` edges.
The holonomy of a cocycle along the path is the product of the labels of these edges.
-/

noncomputable section

namespace TwoRelators.Triangulation

variable {G : Type} [Group G] {K L : FiniteComplex} {c : ℕ → ℕ → G} {γ : List ℕ} {s : Finset ℕ} {u v w i n : ℕ}

/-! ## Counting faces -/

/-- The faces, as a finite set. -/
def faceFinset (K : FiniteComplex) : Finset (Finset ℕ) := K.finite.toFinset

@[simp] theorem mem_faceFinset : s ∈ faceFinset K ↔ s ∈ K.faces := K.finite.mem_toFinset

/-- The faces with `n` vertices. -/
def facesOfCard (K : FiniteComplex) (n : ℕ) : Finset (Finset ℕ) := (faceFinset K).filter (·.card = n)

@[simp] theorem mem_facesOfCard : s ∈ facesOfCard K n ↔ s ∈ K.faces ∧ s.card = n := by simp [facesOfCard]

/-- Vertices minus edges plus triangles. -/
def eulerCharacteristic (K : FiniteComplex) : ℤ :=
  (facesOfCard K 1).card - (facesOfCard K 2).card + (facesOfCard K 3).card

/-! ## Cocycles -/

theorem cocycle_restrict (hc : L.IsCocycle c) (h : K.faces ⊆ L.faces) : K.IsCocycle c := fun u v w hs => hc u v w (h hs)

theorem cocycle_mul (hc : K.IsCocycle c) (hs : s ∈ K.faces) (hu : u ∈ s) (hv : v ∈ s) (hw : w ∈ s) :
    c u v * c v w = c u w :=
  hc u v w (triangle_mem_faces hs hu hv hw)

theorem cocycle_self (hc : K.IsCocycle c) (hs : s ∈ K.faces) (hu : u ∈ s) : c u u = 1 := by
  simpa using cocycle_mul hc hs hu hu hu

theorem cocycle_swap (hc : K.IsCocycle c) (h : {u, v} ∈ K.faces) : c v u = (c u v)⁻¹ := by
  rw [eq_inv_iff_mul_eq_one, cocycle_mul hc h, cocycle_self hc h] <;> simp

/-! ## Paths -/

/-- The vertex that a path has reached after `i` steps. -/
def vertex (γ : List ℕ) (i : ℕ) : ℕ := γ.getD i 0

@[simp] theorem vertex_nil : vertex [] i = 0 := rfl
@[simp] theorem vertex_cons_zero : vertex (u :: γ) 0 = u := rfl
@[simp] theorem vertex_cons_succ : vertex (u :: γ) (i + 1) = vertex γ i := rfl
@[simp] theorem vertex_length : vertex γ γ.length = 0 := by simp [vertex]

/-- Each step goes along an edge of `K`. -/
def IsPath (K : FiniteComplex) (γ : List ℕ) : Prop :=
  ∀ i < γ.length, vertex γ i ≠ vertex γ (i + 1) ∧ {vertex γ i, vertex γ (i + 1)} ∈ K.faces

@[simp] theorem isPath_nil : IsPath K [] := nofun

@[simp] theorem isPath_cons : IsPath K (u :: γ) ↔ (u ≠ vertex γ 0 ∧ {u, vertex γ 0} ∈ K.faces) ∧ IsPath K γ :=
  Nat.forall_lt_succ_left

/-- A closed path with at least three edges, along which a disc can be attached. -/
structure IsLoop (K : FiniteComplex) (γ : List ℕ) : Prop where
  path : IsPath K γ
  start : vertex γ 0 = 0
  long : 3 ≤ γ.length

theorem IsLoop.mono (hγ : IsLoop K γ) (h : K.faces ⊆ L.faces) : IsLoop L γ :=
  ⟨fun i hi => (hγ.path i hi).imp_right (@h _), hγ.start, hγ.long⟩

/-- The product of the labels along a path. -/
@[simp] def holonomy (c : ℕ → ℕ → G) : List ℕ → G
  | [] => 1
  | u :: γ => c u (vertex γ 0) * holonomy c γ

theorem holonomy_drop (c : ℕ → ℕ → G) (hi : i < γ.length) :
    holonomy c (γ.drop i) = c (vertex γ i) (vertex γ (i + 1)) * holonomy c (γ.drop (i + 1)) := by
  rw [List.drop_eq_getElem_cons hi, holonomy]
  simp [vertex, hi]

end TwoRelators.Triangulation
