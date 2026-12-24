import RelationGap.Background.Homology.Cells
import RelationGap.Background.Covers.Attachment
import RelationGap.Background.Covers.Deck

/-!
# The vanishing of H³ with local coefficients

Consider the preimages of subspaces A ⊆ B in the universal cover. Suppose that their relative homology is zero in degree
three, and that in every degree some subgroup of chains, preserved by the deck group, contains exactly one representative
of each class. Then H³(B, A; M) = 0 for every module M. This applies when the pair is acyclic, and when B is A with cells
attached of a dimension other than three.

The deck group permutes the singular simplices freely. So, degree by degree, every boundary can be filled in a linear and
equivariant way, and a cocycle is the coboundary of its values on these fillings.
-/

noncomputable section

open Set
open Finsupp (single)

namespace RelationGap

variable {X J : Type} [TopologicalSpace X] {k n : ℕ} {A B C : Set X} {Φ : J → C(Disc n, X)}

namespace UniversalCover

variable (U : UniversalCover X) (M : Type) [AddCommGroup M] [DistribMulAction U.deck M]

/-! ## The action of the deck group on chains -/

theorem deck_mem_chainsIn (g : U.deck) {z : Chain U k} (hz : z ∈ chainsIn (U.proj ⁻¹' A) k) :
    Chain.map (U.deckMap g) z ∈ chainsIn (U.proj ⁻¹' A) k :=
  map_mem_chainsIn (fun e he => by rwa [mem_preimage, proj_deckMap]) hz

/-- The operator commutes with the deck transformations. -/
def Equivariant (D : Chain U k →ₗ[ℤ] Chain U n) : Prop :=
  ∀ g z, D (Chain.map (U.deckMap g) z) = Chain.map (U.deckMap g) (D z)

/-- To choose a chain for every simplex equivariantly, choose it for one simplex in each orbit. -/
theorem equivariant_choice (P : C(Δ k, U) → Chain U n → Prop) (hP : ∀ σ, ∃ y, P σ y)
    (hinv : ∀ g σ y, P σ y → P ((U.deckMap g).comp σ) (Chain.map (U.deckMap g) y)) :
    ∃ D : Chain U k →ₗ[ℤ] Chain U n, U.Equivariant D ∧ ∀ σ, P σ (D (single σ 1)) := by
  obtain ⟨rep, hrep, horbit⟩ : ∃ rep : C(Δ k, U) → C(Δ k, U),
      (∀ g σ, rep ((U.deckMap g).comp σ) = rep σ) ∧ ∀ σ, ∃ g, (U.deckMap g).comp (rep σ) = σ := by
    have orbit (σ : C(Δ k, U)) : ∃ τ g, (U.deckMap g).comp τ = σ := ⟨σ, 1, rfl⟩
    refine ⟨fun σ => (orbit σ).choose, fun g σ => ?_, fun σ => (orbit σ).choose_spec⟩
    have same (τ : C(Δ k, U)) : (∃ h, (U.deckMap h).comp τ = (U.deckMap g).comp σ) ↔ ∃ h, (U.deckMap h).comp τ = σ :=
      ⟨fun ⟨h, e⟩ => ⟨g⁻¹ * h, ContinuousMap.ext fun x => g.1.symm_apply_eq.2 (DFunLike.congr_fun e x)⟩,
        fun ⟨h, e⟩ => ⟨g * h, e ▸ rfl⟩⟩
    simp only [same]
  choose γ hγ using horbit
  choose y hy using hP
  let D : Chain U k →ₗ[ℤ] Chain U n := Finsupp.linearCombination ℤ fun σ => Chain.map (U.deckMap (γ σ)) (y (rep σ))
  refine ⟨D, fun g z => ?_, fun σ => by simpa [D, hγ] using hinv (γ σ) _ _ (hy (rep σ))⟩
  refine apply_eq_of_single (D ∘ₗ Chain.map (U.deckMap g)) (Chain.map (U.deckMap g) ∘ₗ D) z fun σ => ?_
  have : γ ((U.deckMap g).comp σ) = g * γ σ := by
    have e := (hγ ((U.deckMap g).comp σ)).trans (congrArg _ (hγ σ).symm)
    rw [hrep] at e
    exact U.deck_free (DFunLike.congr_fun e (vertex 0))
  simp only [D, LinearMap.comp_apply, Chain.map_single, Finsupp.linearCombination_single, one_smul, hrep, this,
    Chain.map_map]
  rfl

/-! ## Filling boundaries equivariantly -/

/-- Some invariant subgroup of k-chains contains exactly one representative of each relative homology class of the
preimages of B and A. -/
def Represented (B A : Set X) (k : ℕ) : Prop :=
  ∃ W : Submodule ℤ (Chain U k), (∀ g, ∀ w ∈ W, Chain.map (U.deckMap g) w ∈ W) ∧
    (∀ z ∈ relCycles (U.proj ⁻¹' B) (U.proj ⁻¹' A) k, ∃ w ∈ W, z - w ∈ relBoundaries (U.proj ⁻¹' B) (U.proj ⁻¹' A) k) ∧
    ∀ w ∈ W, w ∈ relBoundaries (U.proj ⁻¹' B) (U.proj ⁻¹' A) k → w = 0

theorem represented_of_vanishes (h : HomologyVanishes (U.proj ⁻¹' B) (U.proj ⁻¹' A) k) : U.Represented B A k :=
  ⟨⊥, by simp, fun z hz => ⟨0, zero_mem _, by simpa using h hz⟩, fun _ hw _ => hw⟩

/-- Over B and modulo A, the operator D fills every k-dimensional boundary. -/
structure Fills (B A : Set X) (D : Chain U k →ₗ[ℤ] Chain U (k + 1)) : Prop where
  equivariant : U.Equivariant D
  mem : ∀ z ∈ chainsIn (U.proj ⁻¹' B) k, D z ∈ chainsIn (U.proj ⁻¹' B) (k + 1)
  eq_zero : ∀ z ∈ chainsIn (U.proj ⁻¹' A) k, D z = 0
  fills : ∀ y ∈ chainsIn (U.proj ⁻¹' B) (k + 1), boundary y - boundary (D (boundary y)) ∈ chainsIn (U.proj ⁻¹' A) k

variable {U}

theorem Fills.sub_mem_relCycles {D : Chain U k →ₗ[ℤ] Chain U (k + 1)} (hD : U.Fills B A D) {y : Chain U (k + 1)}
    (hy : y ∈ chainsIn (U.proj ⁻¹' B) (k + 1)) : y - D (boundary y) ∈ relCycles (U.proj ⁻¹' B) (U.proj ⁻¹' A) (k + 1) :=
  mem_relCycles_succ.2 ⟨sub_mem hy (hD.mem _ (boundary_mem_chainsIn hy)), by simpa using hD.fills y hy⟩

/-- Given a way `close` to close chains up to cycles, fill what is left of each closed-up simplex when the representative
of its class is taken away. -/
theorem Represented.exists_fills (h : U.Represented B A k) (close : Chain U k →ₗ[ℤ] Chain U k)
    (hclose : U.Equivariant close)
    (hB : ∀ z ∈ chainsIn (U.proj ⁻¹' B) k, close z ∈ relCycles (U.proj ⁻¹' B) (U.proj ⁻¹' A) k)
    (hA : ∀ z ∈ chainsIn (U.proj ⁻¹' A) k, close z = z) (hboundary : ∀ y, close (boundary y) = boundary y) :
    ∃ D, U.Fills (k := k) B A D := by
  obtain ⟨W, invariant, spans, independent⟩ := h
  obtain ⟨D, hD, hσ⟩ := U.equivariant_choice
    (fun σ y => y ∈ chainsIn (U.proj ⁻¹' B) (k + 1) ∧ ((∀ x, U.proj (σ x) ∈ A) → y = 0) ∧
      ((∀ x, U.proj (σ x) ∈ B) → close (single σ 1) - boundary y ∈ W ⊔ chainsIn (U.proj ⁻¹' A) k))
    (fun σ => by
      by_cases inA : ∀ x, U.proj (σ x) ∈ A
      · have : single σ 1 ∈ chainsIn (U.proj ⁻¹' A) k := single_mem_chainsIn inA
        exact ⟨0, zero_mem _, fun _ => rfl, fun _ => Submodule.mem_sup_right (by rwa [hA _ this, map_zero, sub_zero])⟩
      by_cases inB : ∀ x, U.proj (σ x) ∈ B
      · obtain ⟨w, hw, h⟩ := spans _ (hB _ (single_mem_chainsIn inB))
        obtain ⟨y, hy, h⟩ := mem_relBoundaries.1 h
        exact ⟨y, hy, (absurd · inA), fun _ => Submodule.mem_sup.2 ⟨w, hw, _, h, by abel⟩⟩
      · exact ⟨0, zero_mem _, fun _ => rfl, (absurd · inB)⟩)
    (fun g σ y ⟨hy, inA, inB⟩ => by
      simp only [ContinuousMap.comp_apply, proj_deckMap]
      refine ⟨U.deck_mem_chainsIn g hy, fun h => by rw [inA h, map_zero], fun h => ?_⟩
      obtain ⟨w, hw, a, ha, e⟩ := Submodule.mem_sup.1 (inB h)
      rw [← Chain.map_single, hclose, boundary_map, ← map_sub, ← e, map_add]
      exact Submodule.add_mem_sup (invariant g w hw) (U.deck_mem_chainsIn g ha))
  have mem (z) (hz : z ∈ chainsIn (U.proj ⁻¹' B) k) := apply_mem_of_spanned D hz fun σ _ => (hσ σ).1
  refine ⟨D, hD, mem, fun z hz => apply_eq_of_spanned D 0 hz fun σ => (hσ σ).2.1, fun y hy => ?_⟩
  obtain ⟨w, hw, a, ha, e⟩ := Submodule.mem_sup.1 <|
    apply_mem_of_spanned (close - boundary ∘ₗ D) (boundary_mem_chainsIn hy) fun σ => (hσ σ).2.2
  rw [LinearMap.sub_apply, hboundary, LinearMap.comp_apply] at e
  have : w = 0 := independent w hw <| mem_relBoundaries.2
    ⟨_, sub_mem hy (mem _ (boundary_mem_chainsIn hy)), by rw [map_sub, ← e]; simpa using ha⟩
  rwa [← e, this, zero_add]

theorem exists_fills (h : ∀ k, U.Represented B A k) (k : ℕ) : ∃ D, U.Fills (k := k) B A D := by
  induction k with
  | zero => exact (h 0).exists_fills .id (fun _ _ => rfl) (fun _ hz => hz) (fun _ _ => rfl) fun _ => rfl
  | succ k ih =>
    obtain ⟨D, hD⟩ := ih
    refine (h (k + 1)).exists_fills (.id - D ∘ₗ boundary) (fun g z => ?_) (fun z hz => ?_) (fun z hz => ?_) (by simp)
    · simp [boundary_map, hD.equivariant g]
    · simpa using hD.sub_mem_relCycles hz
    · simp [hD.eq_zero _ (boundary_mem_chainsIn hz)]

/-! ## Cohomology in degree three -/

variable (U)

/-- The cochains with local coefficients, as functions of formal sums. -/
def localCochains (n : ℕ) : Set (Chain U n →ₗ[ℤ] M) := {φ | ∀ g z, φ (Chain.map (U.deckMap g) z) = g • φ z}

theorem h3Vanishes_iff : U.H3Vanishes M ↔ ∀ φ ∈ U.localCochains M 3, (∀ z, φ (boundary z) = 0) →
    ∃ ψ ∈ U.localCochains M 2, ∀ z, φ z = ψ (boundary z) := by
  obtain ⟨T, onto, hT⟩ : ∃ T : ∀ n, (Chain U n →ₗ[ℤ] M) → U.chains.X n →+ M,
      (∀ n, (T n).Surjective) ∧ ∀ n φ z, T n φ (Chain.equiv z) = φ z :=
    ⟨fun _ φ => φ.toAddMonoidHom.comp Chain.equiv.symm.toAddMonoidHom,
      fun _ φ => ⟨(φ.comp Chain.equiv.toAddMonoidHom).toIntLinearMap,
        AddMonoidHom.ext fun c => congrArg φ (Chain.equiv.apply_symm_apply c)⟩,
      fun _ φ z => congrArg φ (Chain.equiv.symm_apply_apply z)⟩
  simp only [H3Vanishes, cochains, localCochains, mem_ofPred_eq, (onto 3).forall, (onto 2).exists,
    (Chain.equiv (X := U)).surjective.forall, ← Chain.equiv_map, ← Chain.equiv_boundary, hT, deckMap]

/-- H³(B, A; M) = 0. -/
def CohomologyVanishes (B A : Set X) : Prop :=
  ∀ φ ∈ U.localCochains M 3, (∀ z ∈ relBoundaries (U.proj ⁻¹' B) (U.proj ⁻¹' A) 3, φ z = 0) →
    ∃ ψ ∈ U.localCochains M 2, (∀ z ∈ chainsIn (U.proj ⁻¹' A) 2, ψ z = 0) ∧
      ∀ z ∈ chainsIn (U.proj ⁻¹' B) 3, φ z = ψ (boundary z)

theorem cohomologyVanishes_of_represented (h : ∀ k, U.Represented B A k)
    (h₃ : HomologyVanishes (U.proj ⁻¹' B) (U.proj ⁻¹' A) 3) : U.CohomologyVanishes M B A := by
  intro φ hφ hcocycle
  obtain ⟨D, hD⟩ := exists_fills h 2
  refine ⟨φ ∘ₗ D, fun g z => (congrArg φ (hD.equivariant g z)).trans (hφ g _), fun z hz => by simp [hD.eq_zero z hz],
    fun z hz => ?_⟩
  simpa [sub_eq_zero] using hcocycle _ (h₃ (hD.sub_mem_relCycles hz))

theorem cohomologyVanishes_of_acyclic (h : ∀ k, HomologyVanishes (U.proj ⁻¹' B) (U.proj ⁻¹' A) k) :
    U.CohomologyVanishes M B A :=
  U.cohomologyVanishes_of_represented M (fun k => U.represented_of_vanishes (h k)) (h 3)

variable {U M}

/-- From the exact sequence of a triple. -/
theorem CohomologyVanishes.trans (h : U.CohomologyVanishes M C B) (h' : U.CohomologyVanishes M B A) (hAB : A ⊆ B)
    (hBC : B ⊆ C) : U.CohomologyVanishes M C A := by
  intro φ hφ hcocycle
  obtain ⟨ψ, hψ, hψA, hψB⟩ := h' φ hφ fun z hz => hcocycle z (relBoundaries_mono (preimage_mono hBC) subset_rfl hz)
  obtain ⟨χ, hχ, hχB, hχC⟩ := h (φ - ψ ∘ₗ boundary) (fun g z => by simp [boundary_map, hφ g, hψ g, smul_sub]) fun z hz => by
    obtain ⟨b, hb, _, ⟨y, hy, rfl⟩, rfl⟩ := Submodule.mem_sup.1 hz
    simp [hψB b hb, hcocycle _ (boundary_mem_relBoundaries hy)]
  exact ⟨ψ + χ, fun g z => by simp [hψ g, hχ g],
    fun z hz => by simp [hψA z hz, hχB z (chainsIn_mono (preimage_mono hAB) hz)], fun z hz => by simp [← hχC z hz]⟩

theorem CohomologyVanishes.h3Vanishes (h : U.CohomologyVanishes M univ ∅) : U.H3Vanishes M := by
  refine (U.h3Vanishes_iff M).2 fun φ hφ hcocycle => ?_
  obtain ⟨ψ, hψ, -, e⟩ := h φ hφ fun z hz => by
    obtain ⟨y, rfl⟩ := (relBoundaries_univ_empty (X := U)).le hz
    exact hcocycle y
  exact ⟨ψ, hψ, fun z => e z (by simp)⟩

end UniversalCover

/-- The lifted cells represent the relative homology, and the deck group permutes them. -/
theorem Attachment.cohomologyVanishes (h : Attachment A B Φ) (hn : n ≠ 3) (U : UniversalCover X) (M : Type)
    [AddCommGroup M] [DistribMulAction U.deck M] : U.CohomologyVanishes M B A := by
  have lifted := h.preimage U.isCoveringMap
  refine U.cohomologyVanishes_of_represented M (fun k => ?_) (lifted.homologyVanishes hn.symm)
  obtain hk | rfl := ne_or_eq k n
  · exact U.represented_of_vanishes (lifted.homologyVanishes hk)
  obtain ⟨c, hc⟩ := exists_isFundamental k
  refine ⟨LinearMap.range (cellChain (LiftedCell.map (p := U.proj) (Φ := Φ)) c), ?_, fun z hz => ?_, ?_⟩
  · rintro g _ ⟨m, rfl⟩
    induction m using Finsupp.induction_linear with
    | zero => simp only [map_zero, zero_mem]
    | add m m' h h' => simpa only [map_add] using add_mem h h'
    | single l m =>
      exact ⟨single ⟨l.cell, (U.deckMap g).comp l.map, .trans (ContinuousMap.ext fun _ => U.proj_deckMap g _) l.proj⟩ m,
        by simp [Chain.map_map]⟩
  · obtain ⟨m, hm⟩ := lifted.exists_cellChain hc hz
    exact ⟨_, ⟨m, rfl⟩, hm⟩
  · rintro _ ⟨m, rfl⟩ hm
    rw [lifted.eq_zero_of_cellChain hc hm, map_zero]

end RelationGap
