import Lueck.Topology.Complexes

/-!
# Chains of simplices

Simplicial and singular homology are both the homology of a Δ-set. Here its chains are finitely supported functions.
-/

noncomputable section

open Module Finsupp

namespace Lueck

/-- A Δ-set, or semi-simplicial set: ordered simplices with their faces. -/
structure DeltaSet where
  /-- The simplices of a given dimension. -/
  Simplex : ℕ → Type
  /-- The face opposite the `i`th vertex. -/
  face {n} (i : Fin (n + 2)) : Simplex (n + 1) → Simplex n
  /-- Two vertices can be deleted in either order. -/
  face_face {n} {i j : Fin (n + 2)} (σ : Simplex (n + 2)) :
    i ≤ j → face i (face j.succ σ) = face j (face i.castSucc σ)

theorem succAbove_comp_succAbove {n : ℕ} {i j : Fin (n + 2)} (h : i ≤ j) :
    j.succ.succAbove ∘ i.succAbove = i.castSucc.succAbove ∘ j.succAbove :=
  congrArg (fun f => ⇑(SimplexCategory.Hom.toOrderHom f)) (SimplexCategory.δ_comp_δ h)

/-- The faces of a simplicial complex, each with its vertices listed by increasing height. -/
@[reducible] def ordered {V : Type} (K : AbstractSimplicialComplex V) (height : V → ℕ) : DeltaSet where
  Simplex n := {σ : Fin (n + 1) → V // StrictMono (height ∘ σ) ∧ Spans K (Set.range σ)}
  face i σ := ⟨σ.1 ∘ i.succAbove, σ.2.1.comp i.strictMono_succAbove, σ.2.2.mono (Set.range_comp_subset_range _ _)⟩
  face_face σ h := Subtype.ext (congrArg (σ.1 ∘ ·) (succAbove_comp_succAbove h))

/-- To see where a linear map sends the chains on a set of simplices, look at the simplices. -/
theorem map_mem_of_supported {k α M : Type*} [Semiring k] [AddCommMonoid M] [Module k M] (f : (α →₀ k) →ₗ[k] M)
    {S : Set α} {W : Submodule k M} {c : α →₀ k} (hc : c ∈ supported k k S) (h : ∀ σ ∈ S, f (single σ 1) ∈ W) :
    f c ∈ W :=
  (Submodule.span_le (p := W.comap f)).2 (Set.forall_mem_image.2 h) (supported_eq_span_single k S ▸ hc)

section Subquotients

variable {k M M' : Type} [Field k] [AddCommGroup M] [Module k M] [AddCommGroup M'] [Module k M']

/-- The dimension of `Z` modulo `B`. -/
def finrankModulo (Z B : Submodule k M) : ℕ := finrank k (Z ⧸ B.comap Z.subtype)

theorem finrank_homology (S : CategoryTheory.ShortComplex (ModuleCat.{0} k)) :
    finrank k S.homology = finrankModulo (LinearMap.ker S.g.hom) (LinearMap.range S.f.hom) :=
  S.moduleCatHomologyIso.toLinearEquiv.finrank_eq.trans
    (Submodule.quotEquivOfEq _ _ (LinearMap.range_codRestrict (LinearMap.ker S.g.hom) S.f.hom _)).finrank_eq

variable {Z B : Submodule k M} {Z' B' : Submodule k M'}

theorem finrankModulo_add [FiniteDimensional k M] (le : B ≤ Z) : finrankModulo Z B + finrank k B = finrank k Z := by
  rw [finrankModulo, ← (Submodule.comapSubtypeEquivOfLe le).finrank_eq, Submodule.finrank_quotient_add_finrank]

theorem finrankModulo_eq (f : M →ₗ[k] M') (maps : ∀ z ∈ Z, f z ∈ Z') (kernel : ∀ z ∈ Z, z ∈ B ↔ f z ∈ B')
    (onto : ∀ z' ∈ Z', ∃ z ∈ Z, f z - z' ∈ B') : finrankModulo Z B = finrankModulo Z' B' := by
  let g := (B'.comap Z'.subtype).mkQ ∘ₗ f.restrict maps
  rw [finrankModulo, show B.comap Z.subtype = LinearMap.ker g by ext z; simp [g, kernel z z.2]]
  refine (g.quotKerEquivOfSurjective ((Submodule.mkQ_surjective _).forall.2 fun z' => ?_)).finrank_eq
  obtain ⟨z, hz, close⟩ := onto z' z'.2
  exact ⟨⟨z, hz⟩, (Submodule.Quotient.eq _).2 close⟩

end Subquotients

namespace DeltaSet

variable (A B : DeltaSet) (k : Type) [Field k] (n : ℕ)

/-- The boundary map, which sends a simplex to the alternating sum of its faces. -/
def boundary : (A.Simplex (n + 1) →₀ k) →ₗ[k] A.Simplex n →₀ k :=
  Finsupp.linearCombination k fun σ => ∑ i : Fin (n + 2), .single (A.face i σ) ((-1) ^ i.val)

theorem boundary_single (σ : A.Simplex (n + 1)) :
    A.boundary k n (single σ 1) = ∑ i : Fin (n + 2), (-1 : k) ^ i.val • single (A.face i σ) 1 := by
  simp [boundary]

/-- The boundary of a boundary is zero: each face of a face arises twice, with opposite signs. -/
theorem boundary_comp_boundary : A.boundary k n ∘ₗ A.boundary k (n + 1) = 0 := by
  ext σ : 2
  simp only [LinearMap.comp_apply, lsingle_apply, boundary_single, map_sum, map_smul, Finset.smul_sum]
  rw [Fin.sum_sum_eq_sum_triangle_add]
  refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j hj => ?_
  rw [A.face_face σ (Finset.mem_Ici.1 hj), Fin.val_succ, Fin.val_castSucc]
  module

@[simp] theorem boundary_boundary (c : A.Simplex (n + 2) →₀ k) : A.boundary k n (A.boundary k (n + 1) c) = 0 :=
  LinearMap.congr_fun (A.boundary_comp_boundary k n) c

/-- The complex of chains over `k`. -/
def chainComplex : ChainComplex (ModuleCat.{0} k) ℕ :=
  .of (fun n => .of k (A.Simplex n →₀ k)) (fun n => ModuleCat.ofHom (A.boundary k n))
    fun n => ModuleCat.hom_ext (A.boundary_comp_boundary k n)

theorem chainComplex_d : (A.chainComplex k).d (n + 1) n = ModuleCat.ofHom (A.boundary k n) :=
  ChainComplex.of_d (fun n => ModuleCat.of k (A.Simplex n →₀ k)) (fun n => ModuleCat.ofHom (A.boundary k n)) n

/-- The dimension of the homology. -/
def betti : ℕ := finrank k ((A.chainComplex k).homology n)

/-- The chains without boundary. -/
def cycles : ∀ n, Submodule k (A.Simplex n →₀ k)
  | 0 => ⊤
  | n + 1 => LinearMap.ker (A.boundary k n)

/-- The chains that are boundaries. -/
abbrev boundaries : Submodule k (A.Simplex n →₀ k) := LinearMap.range (A.boundary k n)

theorem betti_eq_finrankModulo : A.betti k n = finrankModulo (A.cycles k n) (A.boundaries k n) := by
  have e := (A.chainComplex k).homologyIsoSc' (n + 1) n (n - 1) (by simp) (by cases n <;> simp)
  refine e.toLinearEquiv.finrank_eq.trans <| (finrank_homology _).trans <|
    congrArg₂ (finrankModulo (M := A.Simplex n →₀ k)) ?_ (congrArg (LinearMap.range ·.hom) (A.chainComplex_d k n))
  obtain _ | n := n
  · exact LinearMap.ker_zero
  · exact congrArg (LinearMap.ker ·.hom) (A.chainComplex_d k n)

theorem betti_succ [Finite (A.Simplex (n + 1))] : A.betti k (n + 1) +
    finrank k (LinearMap.range (A.boundary k (n + 1))) = finrank k (LinearMap.ker (A.boundary k n)) := by
  rw [betti_eq_finrankModulo]
  exact finrankModulo_add (LinearMap.range_le_ker_iff.2 (A.boundary_comp_boundary k n))

/-! ## Maps -/

/-- Linear maps on the chains that commute with the boundary. -/
structure ChainMap where
  map : ∀ n, (A.Simplex n →₀ k) →ₗ[k] B.Simplex n →₀ k
  boundary_map : ∀ n c, B.boundary k n (map (n + 1) c) = map n (A.boundary k n c)

/-- A map on the simplices that commutes with taking faces. -/
structure Hom where
  map : ∀ n, A.Simplex n → B.Simplex n
  face_map : ∀ n i σ, B.face i (map (n + 1) σ) = map n (A.face i σ)

variable {A B n}

/-- The map that a map of simplices induces on the chains. -/
def Hom.chains (f : Hom A B) : ChainMap A B k where
  map n := lmapDomain k k (f.map n)
  boundary_map n c := by
    induction c using Finsupp.induction_linear with
    | zero => simp
    | add _ _ h h' => simp only [map_add, h, h']
    | single σ a => simp [boundary, f.face_map]

@[simp] theorem Hom.chains_single (f : Hom A B) (σ : A.Simplex n) (a : k) :
    (f.chains k).map n (single σ a) = single (f.map n σ) a := mapDomain_single

variable {k}

theorem ChainMap.map_mem_cycles (f : ChainMap A B k) : ∀ {n}, ∀ z ∈ A.cycles k n, f.map n z ∈ B.cycles k n
  | 0, _, _ => trivial
  | n + 1, z, (h : A.boundary k n z = 0) => (f.boundary_map n z).trans (by rw [h, map_zero])

/-- What it takes for a chain map to be an isomorphism on the homology. -/
theorem ChainMap.betti_eq (f : ChainMap A B k)
    (injective : ∀ z ∈ A.cycles k n, f.map n z ∈ B.boundaries k n → z ∈ A.boundaries k n)
    (surjective : ∀ z' ∈ B.cycles k n, ∃ z ∈ A.cycles k n, f.map n z - z' ∈ B.boundaries k n) :
    A.betti k n = B.betti k n := by
  rw [betti_eq_finrankModulo, betti_eq_finrankModulo]
  refine finrankModulo_eq (f.map n) f.map_mem_cycles (fun z hz => ⟨?_, injective z hz⟩) surjective
  exact fun ⟨c, e⟩ => ⟨f.map _ c, (f.boundary_map n c).trans (congrArg _ e)⟩

end DeltaSet

end Lueck
