import Froberg.TwoConstructions.AdmissibleMaps
/-!
# Gluing copies of the source to the target

Step 3 of Proposition 9.3. Put the target A at the root of a tree, and a copy of the source X at every other vertex.
Identify yᵢ times each copy with its image in the module at the parent. The result is an iterated extension of copies of
C = X / yᵢ X by A. It is therefore admissible, and by the definition of β it has a quotient that grows fast.

The root is `none`, and the other vertices are `some w` for `w : V`.
-/
namespace Froberg.Dual
open Module
universe u

variable {F : Type u} [Field F]
variable {n : ℕ} {Λ : Type} {i : Λ} (P : AdmissibleMap F n Λ i) {V : Type}

/-- The module at a vertex of the tree. -/
def vertexSpace : Option V → ℕ → Submodule F P.A.M
  | none => P.A.G
  | some _ => P.X

/-- The direct sum of these modules. -/
def directSum (V : Type) (s : ℕ) : Submodule F (Option V → P.A.M) := .pi Set.univ (vertexSpace P · s)

theorem mem_directSum {P : AdmissibleMap F n Λ i} {s : ℕ} {ξ : Option V → P.A.M} :
    ξ ∈ directSum P V s ↔ ∀ o, ξ o ∈ vertexSpace P o s := Set.mem_univ_pi

theorem lowersDegree_vertexSpace {f : End F P.A.M} (hf : f ∈ P.A.maps) (o : Option V) :
    LowersDegree (vertexSpace P o) f := by
  cases o with
  | none => exact P.A.commuting.lowers f hf
  | some w => exact P.lowers f hf

/-- The direct sum consists of A and a number of copies of X. -/
def directSumEquiv (V : Type) (s : ℕ) : directSum P V s ≃ₗ[F] (P.A.G s).prod (vectors V (P.X s)) :=
  .trans (.ofEq _ _ <| Submodule.ext fun _ => by
      exact mem_directSum.trans (Option.forall.trans (and_congr_right' mem_vectors.symm)))
    ((LinearEquiv.piOptionEquivProd F (M := fun _ : Option V => P.A.M)).ofSubmodule' _)

instance [Fintype V] (s : ℕ) : FiniteDimensional F (directSum P V s) := (directSumEquiv P V s).symm.finiteDimensional

theorem dim_directSum [Fintype V] (s : ℕ) : dim (directSum P V s) = dim (P.A.G s) + Fintype.card V * dim (P.X s) := by
  rw [← dim_vectors, ← dim_prod, dim, dim, (directSumEquiv P V s).finrank_eq]

/-- The vertex `w` has the depth `len w`. Its copy of X is attached to the module at `parent w` by a homomorphism
`g w` of degree one. -/
structure IsGluing (parent : V → Option V) (g : V → End F P.A.M) (len : V → ℕ) : Prop where
  lt : ∀ w w', parent w = some w' → len w' < len w
  commute : ∀ w, ∀ f ∈ P.A.maps, Commute (g w) f
  zero : ∀ w, ∀ m ∈ vertexSpace P (parent w) 0, g w m = 0
  succ : ∀ w s, ∀ m ∈ vertexSpace P (parent w) (s + 1), g w m ∈ P.X s

variable (parent : V → Option V) (g : V → End F P.A.M)

/-- The relations yᵢ ξ = g(ξ), for the ξ in each copy of X. -/
def gluingRelations : (Option V → P.A.M) →ₗ[F] (V → P.A.M) :=
  .pi fun w => P.A.y i ∘ₗ .proj (some w) - g w ∘ₗ .proj (parent w)

/-- The direct sum modulo these relations. -/
def glued (s : ℕ) : Submodule F (Option V → P.A.M) :=
  directSum P V s ⊓ LinearMap.ker (gluingRelations P parent g)

instance [Fintype V] (s : ℕ) : FiniteDimensional F (glued P parent g s) := by rw [glued]; infer_instance

variable {P parent g} {len : V → ℕ}

theorem mem_glued {s : ℕ} {ξ : Option V → P.A.M} :
    ξ ∈ glued P parent g s ↔ (∀ o, ξ o ∈ vertexSpace P o s) ∧ ∀ w, P.A.y i (ξ (some w)) = g w (ξ (parent w)) := by
  simp [glued, mem_directSum, gluingRelations, funext_iff, sub_eq_zero]

theorem lowersDegree_glued (h : IsGluing P parent g len) {f : End F P.A.M} (hf : f ∈ P.A.maps) :
    LowersDegree (glued P parent g) (diag (Option V) f) := by
  refine ⟨fun ξ hξ => funext fun o => (lowersDegree_vertexSpace P hf o).1 _ ((mem_glued.1 hξ).1 o), fun s ξ hξ => ?_⟩
  obtain ⟨degree, relations⟩ := mem_glued.1 hξ
  refine mem_glued.2 ⟨fun o => (lowersDegree_vertexSpace P hf o).2 s _ (degree o), fun w => ?_⟩
  rw [diag_apply, diag_apply, (P.A.commuting.commute _ (P.A.y_mem i) f hf).apply_comm, relations w,
    (h.commute w f hf).apply_comm]

/-- There are no relations in degree zero. -/
theorem glued_zero (h : IsGluing P parent g len) : glued P parent g 0 = directSum P V 0 :=
  le_antisymm inf_le_left fun ξ hξ =>
    have degree := mem_directSum.1 hξ
    mem_glued.2 ⟨degree, fun w => by
      rw [(P.lowers _ (P.A.y_mem i)).1 _ (degree (some w)), h.zero w _ (degree (parent w))]⟩

variable [Fintype V]

/-- The relations are triangular, with yᵢ on the diagonal. So the glued module is free over S. -/
theorem isFree_glued (h : IsGluing P parent g len) : IsFree (glued P parent g) fun j => diag (Option V) (P.A.x j) := by
  refine ⟨⟨fun s => inferInstance, fun j => lowersDegree_glued h (P.A.x_mem j),
    fun a b => commute_diag _ (P.A.free.isGenerated.commute a b), fun s ξ hξ hx => ?_⟩, fun s => ?_⟩
  -- It is generated in degree zero, by induction on the depth.
  · obtain ⟨degree, relations⟩ := mem_glued.1 hξ
    have root : ξ none = 0 := P.A.free.isGenerated.generated s _ (degree none) fun j => congrFun (hx j) none
    refine funext (Option.forall.2 ⟨root, fun w => ?_⟩)
    induction w using (measure len).wf.induction with | h w ih => ?_
    refine P.generated s _ (degree (some w)) (fun j => congrFun (hx j) (some w)) ?_
    have : ξ (parent w) = 0 := by
      cases e : parent w with
      | none => exact root
      | some w' => exact ih w' (h.lt w w' e)
    rw [relations w, this, map_zero]
  -- The relations remove no more than the extra variable of each copy.
  · cases s with
    | zero => simp
    | succ s =>
      have count := dim_le_add (directSum P V (s + 1)) (glued P parent g (s + 1)) (vectors V (P.X s))
        (gluingRelations P parent g) (fun ξ hξ h0 => ⟨hξ, h0⟩) fun ξ hξ => mem_vectors.2 fun w =>
          have degree := mem_directSum.1 hξ
          (P.X s).sub_mem ((P.lowers _ (P.A.y_mem i)).2 s _ (degree (some w))) (h.succ w s _ (degree (parent w)))
      rw [dim_directSum, dim_vectors] at count
      rw [glued_zero h, dim_directSum]
      linear_combination count + P.A.free.le_dim (s + 1) + (Fintype.card V : ℝ) * P.le_dim s

/-- The glued module is admissible. -/
noncomputable def extension (h : IsGluing P parent g len) : Admissible F n Λ where
  M := Option V → P.A.M
  G := glued P parent g
  maps := diag (Option V) '' P.A.maps
  x j := diag (Option V) (P.A.x j)
  y l := diag (Option V) (P.A.y l)
  free := isFree_glued h
  commuting := ⟨by rintro _ ⟨f, hf, rfl⟩; exact lowersDegree_glued h hf,
    by rintro _ ⟨f, hf, rfl⟩ _ ⟨f', hf', rfl⟩; exact commute_diag _ (P.A.commuting.commute f hf f' hf')⟩
  x_mem j := ⟨_, P.A.x_mem j, rfl⟩
  y_mem l := ⟨_, P.A.y_mem l, rfl⟩
  pos := by
    rw [glued_zero h, dim_directSum]
    exact add_pos_of_pos_of_nonneg P.A.pos (mul_nonneg (Nat.cast_nonneg _) (dim_nonneg _))

/-- So for every `b` below β(μ) times its rank, the glued module has a quotient with dim Q_D - μ dim Q_{D-j} ≥ b. -/
theorem extension_has_growing_quotient (h : IsGluing P parent g len) {σ : Type} [Fintype σ] (v : σ → End F P.A.M)
    (hv : ∀ q, v q ∈ P.A.maps) (S : Finset Λ) (d : Λ → ℕ) (D j : ℕ) (μ b : ℝ)
    (hb : b < beta F n S d D j μ * (P.A.rank + Fintype.card V * dim (P.X 0))) :
    ∃ Q : Submodule F (Option V → P.A.M), FiniteDimensional F Q ∧
      (∀ ξ ∈ Q, ξ none ∈ P.A.quotient S d D ∧ ∀ w, ξ (some w) ∈ moduloPowers (P.X D) S P.A.y d ∧
        P.A.y i (ξ (some w)) = g w (ξ (parent w))) ∧
      μ * dim (lowerBy (fun q => diag (Option V) (v q)) j Q) + b ≤ dim Q := by
  have rank : (extension h).rank = P.A.rank + Fintype.card V * dim (P.X 0) :=
    (congrArg dim (glued_zero h)).trans (dim_directSum P 0)
  have pos := (extension h).rank_pos
  have large : ¬ DefectLE (fun q => diag (Option V) (v q))
      (moduloPowers (glued P parent g D) S (fun l => diag (Option V) (P.A.y l)) d) j μ b := fun small => by
    rw [← div_mul_cancel₀ b pos.ne'] at small
    rw [← rank, ← div_lt_iff₀ pos] at hb
    exact hb.not_ge (beta_le (Z := extension h) ⟨_, fun q => ⟨_, hv q, rfl⟩, small⟩)
  obtain ⟨Q, hQ, grows⟩ := not_forall₂.1 large
  refine ⟨Q, Submodule.finiteDimensional_of_le hQ, fun ξ hξ => ?_, (not_le.1 grows).le⟩
  obtain ⟨inGlued, killed⟩ := mem_moduloPowers.1 (hQ hξ)
  obtain ⟨degree, relations⟩ := mem_glued.1 inGlued
  have each (o : Option V) : ξ o ∈ moduloPowers (vertexSpace P o D) S P.A.y d :=
    mem_moduloPowers.2 ⟨degree o, fun l hl => by rw [← diag_pow_apply, killed l hl, Pi.zero_apply]⟩
  exact ⟨each none, fun w => ⟨each (some w), relations w⟩⟩

end Froberg.Dual
