import RelationGap.Background.Homology.Cones

/-!
# The method of acyclic models

Let S be a rule for cutting simplices into affine pieces, and H a homotopy from f to g. For every cycle z, the cycles f(z)
and g(Sz) are homologous. The proof fills the prism I × Δⁿ by induction on n, each time with a cone. With the rule that cuts
nothing, this is the homotopy invariance of relative homology. With a constant homotopy, it says that subdivision does not
change a homology class.
-/

noncomputable section

open Set
open Finsupp (single)

namespace RelationGap

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z] {k m n : ℕ} {A B : Set X}

/-! ## Operators given by a chain in the standard simplex -/

/-- The standard simplex, as a chain in itself. -/
def Δ.self (n : ℕ) : Chain (Δ n) n := single (.id _) 1

theorem Δ.self_mem_affineChains : Δ.self n ∈ affineChains (Δ n) n := single_mem_spanned ⟨_, affine_vertex_eq_id.symm⟩

@[simp] theorem Δ.map_self (σ : C(Δ n, X)) : Chain.map σ (Δ.self n) = single σ 1 := Chain.map_single _ _ _

/-- Replace each simplex by its image of the chain `c`. -/
def substitute (c : Chain (Δ n) k) : Chain X n →ₗ[ℤ] Chain X k := Finsupp.linearCombination ℤ fun σ => Chain.map σ c

@[simp] theorem substitute_single (c : Chain (Δ n) k) (σ : C(Δ n, X)) : substitute c (single σ 1) = Chain.map σ c := by
  simp [substitute]

theorem map_substitute (c : Chain (Δ n) k) (f : C(X, Y)) (z : Chain X n) :
    Chain.map f (substitute c z) = substitute c (Chain.map f z) :=
  apply_eq_of_single (Chain.map f ∘ₗ substitute c) (substitute c ∘ₗ Chain.map f) z fun σ => by simp [Chain.map_map]

theorem substitute_mem_chainsIn (c : Chain (Δ n) k) {z : Chain X n} (hz : z ∈ chainsIn A n) :
    substitute c z ∈ chainsIn A k :=
  apply_mem_of_spanned _ hz fun σ h => substitute_single c σ ▸ map_mem_chainsIn_of_forall h c

theorem substitute_mem_affineChains [TopologicalConvexSpace Z] {c : Chain (Δ n) k} (hc : c ∈ affineChains (Δ n) k)
    {z : Chain Z n} (hz : z ∈ affineChains Z n) : substitute c z ∈ affineChains Z k :=
  apply_mem_of_spanned _ hz fun σ ⟨v, h⟩ => substitute_single c σ ▸ h ▸ map_mem_affineChains v hc

/-- Such operators commute with the boundary if they do so on the standard simplex. -/
theorem boundary_substitute {c : Chain (Δ n) n} {c' : Chain (Δ (n + 1)) (n + 1)}
    (h : boundary c' = substitute c (boundary (Δ.self (n + 1)))) (z : Chain X (n + 1)) :
    boundary (substitute c' z) = substitute c (boundary z) :=
  apply_eq_of_single (boundary ∘ₗ substitute c') (substitute c ∘ₗ boundary) z fun σ => by
    rw [LinearMap.comp_apply, substitute_single, boundary_map, h, map_substitute, ← boundary_map, Δ.map_self]
    rfl

/-- A way to cut the standard simplices into affine pieces, which is compatible with faces. -/
structure CuttingRule where
  pieces (n : ℕ) : Chain (Δ n) n
  affine (n : ℕ) : pieces n ∈ affineChains (Δ n) n
  pieces_zero : pieces 0 = Δ.self 0
  boundary_pieces (n : ℕ) : boundary (pieces (n + 1)) = substitute (pieces n) (boundary (Δ.self (n + 1)))

theorem substitute_self (z : Chain X n) : substitute (Δ.self n) z = z :=
  apply_eq_of_single (substitute _) .id z fun σ => by simp

/-! ## Prisms -/

/-- The product of a map with the interval. -/
abbrev cylinder (f : C(X, Y)) : C(I × X, I × Y) := .prodMap (.id I) f

/-- Replace each simplex by the image of the chain `c` in the prism that the simplex sweeps out under H. -/
def sweep (c : Chain (I × Δ n) k) (H : C(I × X, Y)) : Chain X n →ₗ[ℤ] Chain Y k :=
  Finsupp.linearCombination ℤ fun σ => Chain.map (H.comp (cylinder σ)) c

@[simp] theorem sweep_single (c : Chain (I × Δ n) k) (H : C(I × X, Y)) (σ : C(Δ n, X)) :
    sweep c H (single σ 1) = Chain.map (H.comp (cylinder σ)) c := by simp [sweep]

theorem map_sweep (c : Chain (I × Δ n) k) (H : C(I × X, Y)) (f : C(Z, X)) (z : Chain Z n) :
    Chain.map (H.comp (cylinder f)) (sweep c (.id _) z) = sweep c H (Chain.map f z) :=
  apply_eq_of_single (Chain.map _ ∘ₗ sweep c _) (sweep c H ∘ₗ Chain.map f) z fun σ => by
    simp only [LinearMap.comp_apply, sweep_single, Chain.map_single, Chain.map_map]
    rfl

theorem sweep_mem_chainsIn (c : Chain (I × Δ n) k) {H : C(I × X, Y)} {A' : Set Y} (hH : ∀ t, ∀ a ∈ A, H (t, a) ∈ A')
    {z : Chain X n} (hz : z ∈ chainsIn A n) : sweep c H z ∈ chainsIn A' k :=
  apply_mem_of_spanned _ hz fun σ h => sweep_single c H σ ▸ map_mem_chainsIn_of_forall (fun p => hH p.1 _ (h p.2)) c

theorem sweep_mem_affineChains {c : Chain (I × Δ n) k} (hc : c ∈ affineChains _ k) {z : Chain (Δ m) n}
    (hz : z ∈ affineChains _ n) : sweep c (.id _) z ∈ affineChains _ k := by
  refine apply_mem_of_spanned _ hz ?_
  rintro _ ⟨v, rfl⟩
  rw [sweep_single]
  refine map_mem_spanned hc ?_
  rintro _ ⟨w, rfl⟩
  refine ⟨fun i => ((w i).1, affine v (w i).2), ContinuousMap.ext fun x => ?_⟩
  simp [affine_prod, ← affine_comp_affine]

namespace CuttingRule

variable (S : CuttingRule) (H : C(I × X, Y))

/-- The top of the prism, cut into pieces, minus its bottom. -/
def ends : Chain X n →ₗ[ℤ] Chain Y n := Chain.map (H.curry 1) ∘ₗ substitute (S.pieces n) - Chain.map (H.curry 0)

theorem ends_apply (z : Chain X n) :
    S.ends H z = Chain.map (H.curry 1) (substitute (S.pieces n) z) - Chain.map (H.curry 0) z := rfl

theorem boundary_ends (z : Chain X (n + 1)) : boundary (S.ends H z) = S.ends H (boundary z) := by
  simp only [ends_apply, map_sub, boundary_map, boundary_substitute (S.boundary_pieces n)]

theorem map_ends (f : C(Z, X)) (z : Chain Z n) :
    Chain.map (H.comp (cylinder f)) (S.ends (.id _) z) = S.ends H (Chain.map f z) := by
  simp only [ends_apply, map_sub, ← map_substitute, Chain.map_map]
  rfl

theorem ends_mem_affineChains : S.ends (.id _) (Δ.self n) ∈ affineChains _ n := by
  have level (t : I) : (ContinuousMap.id (I × Δ n)).curry t = RelationGap.affine fun i => (t, vertex i) :=
    ContinuousMap.ext fun x => by simp [affine_prod, affine_vertex_eq_id]
  rw [ends_apply, level, level]
  exact sub_mem (map_mem_affineChains _ (substitute_mem_affineChains (S.affine n) Δ.self_mem_affineChains))
    (map_mem_affineChains _ Δ.self_mem_affineChains)

/-- The prism over the standard simplex is filled by the cone on its two ends and its sides. -/
def prism : (n : ℕ) → Chain (I × Δ n) (n + 1)
  | 0 => cone (0, vertex 0) (S.ends (.id _) (Δ.self 0))
  | n + 1 => cone (0, vertex 0) (S.ends (.id _) (Δ.self (n + 1)) - sweep (prism n) (.id _) (boundary (Δ.self (n + 1))))

theorem boundary_sweep_zero (z : Chain X 0) : boundary (sweep (S.prism 0) H z) = S.ends H z :=
  apply_eq_of_single (boundary ∘ₗ sweep _ H) (S.ends H) z fun σ => by
    rw [LinearMap.comp_apply, sweep_single, boundary_map, prism, boundary_cone_zero, map_ends, Δ.map_self]
    simp [ends_apply, S.pieces_zero, Δ.self]

/-- If the sides of the standard prism meet its ends properly, then the prisms form a chain homotopy. -/
private theorem boundary_sweep_of
    (h : boundary (sweep (S.prism n) (.id _) (boundary (Δ.self (n + 1)))) = S.ends (.id _) (boundary (Δ.self (n + 1))))
    (z : Chain X (n + 1)) : boundary (sweep (S.prism (n + 1)) H z) = S.ends H z - sweep (S.prism n) H (boundary z) := by
  have haffine : S.prism n ∈ affineChains _ _ := by cases n <;> exact cone_mem_affineChains _ _
  refine apply_eq_of_single (boundary ∘ₗ sweep _ H) (S.ends H - sweep _ H ∘ₗ boundary) z fun σ => ?_
  rw [LinearMap.comp_apply, sweep_single, boundary_map, prism, boundary_cone, map_sub, map_ends, map_sweep,
    ← boundary_map, Δ.map_self]
  · rfl
  · exact sub_mem S.ends_mem_affineChains
      (sweep_mem_affineChains haffine (boundary_mem_affineChains Δ.self_mem_affineChains))
  · rw [map_sub, h, boundary_ends, sub_self]

theorem boundary_sweep (z : Chain X (n + 1)) :
    boundary (sweep (S.prism (n + 1)) H z) = S.ends H z - sweep (S.prism n) H (boundary z) := by
  induction n generalizing X Y with
  | zero => exact S.boundary_sweep_of H (S.boundary_sweep_zero _ _) z
  | succ n ih => exact S.boundary_sweep_of H (by rw [ih, boundary_boundary, map_zero, sub_zero]) z

/-- A relative cycle at the start of a homotopy of pairs is homologous to the cut-up cycle at its end. -/
theorem ends_mem_relBoundaries {A' B' : Set Y} (hB : ∀ t, ∀ b ∈ B, H (t, b) ∈ B') (hA : ∀ t, ∀ a ∈ A, H (t, a) ∈ A')
    {z : Chain X n} (hz : z ∈ relCycles B A n) : S.ends H z ∈ relBoundaries B' A' n := by
  refine mem_relBoundaries.2 ⟨sweep (S.prism n) H z, sweep_mem_chainsIn _ hB (relCycles_le_chainsIn hz), ?_⟩
  cases n
  · rw [boundary_sweep_zero, sub_self]
    exact zero_mem _
  · rw [boundary_sweep, sub_sub_cancel]
    exact sweep_mem_chainsIn _ hA hz.2

end CuttingRule

end RelationGap
