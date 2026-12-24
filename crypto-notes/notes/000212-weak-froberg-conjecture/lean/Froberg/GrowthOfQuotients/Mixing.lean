import Froberg.GrowthOfQuotients.AdmissibleModules
import Froberg.GrowthOfQuotients.Semicontinuity
/-!
# Mixing two admissible modules

On Z ⊗_S Z', let yₗ act as (1 - tₗ) yₗ ⊗ 1 + tₗ (1 ⊗ yₗ), as in (8.5). We move along a line on which each tₗ is either
the parameter s or stays at zero. A general point of it has the small defects of both ends, up to any error.
-/
namespace Froberg.Dual
open Module
open Filter (cofinite)
universe u

variable {F : Type u} [Field F]
variable {n : ℕ} {Λ : Type}

/-- Each variable `f` of `Z` is the `r` × `r` matrix `c f` of linear forms. These matrices make every Bʳ into the
module B ⊗_S Z, whose defect is at most that of Z times the number of generators of B. -/
structure RepresentedBy (Z : Admissible F n Λ) (r : ℕ) (c : End F Z.M → Fin n → Matrix (Fin r) (Fin r) F) :
    Prop where
  rank_eq : (r : ℝ) = Z.rank
  commute : ∀ f ∈ Z.maps, ∀ g ∈ Z.maps, ∀ (B : Type u) [AddCommGroup B] [Module F B]
    (τ : Fin n → End F B), (∀ i j, Commute (τ i) (τ j)) →
    Commute (matrixOf (c f) τ : End F (Fin r → B)) (matrixOf (c g) τ)
  defectLE : ∀ (B : Type u) [AddCommGroup B] [Module F B] (H : ℕ → Submodule F B)
    (τ : Fin n → End F B), IsGenerated H τ → ∀ (σ : Type) [Fintype σ] (v : σ → End F Z.M),
    (∀ q, v q ∈ Z.maps) → ∀ (S : Finset Λ) (d : Λ → ℕ) (D j : ℕ) (μ b : ℝ), 0 ≤ μ →
    DefectLE v (Z.quotient S d D) j μ b → DefectLE (fun q => (matrixOf (c (v q)) τ : End F (Fin r → B)))
      (moduloPowers (vectors (Fin r) (H D)) S (fun l => matrixOf (c (Z.y l)) τ) d) j μ (dim (H 0) * b)

theorem Admissible.exists_representedBy (Z : Admissible F n Λ) : ∃ r c, RepresentedBy Z r c := by
  obtain ⟨r, c, hr, hc, hΘ⟩ := exists_tensor Z.free
  refine ⟨r, c, hr, fun f hf g hg =>
    hc f g (Z.isLinearMatrix hf) (Z.isLinearMatrix hg) (Z.commuting.commute f hf g hg), ?_⟩
  intro B _ _ H τ hG σ _ v hv S d D j μ b hμ h
  obtain ⟨r', Θ, hr', hE, hI⟩ := hΘ B H τ hG
  rw [← hr']
  have := hG.finDim D
  refine (h.copies hμ r').of_embedding (G := fun s => vectors (Fin r) (H s)) hμ
    (fun q => hI _ (Z.isLinearMatrix (hv q))) (s := D) (moduloPowers_le _ _ _ _) (fun m hm => ?_)
    (fun m hm => (hE D m (moduloPowers_le _ _ _ _ hm)).2)
  unfold Admissible.quotient
  rw [← moduloPowers_vectors]
  exact mem_moduloPowers_of_intertwines (G := fun s => vectors (Fin r) (H s))
    (fun l _ => hI _ (Z.isLinearMatrix (Z.y_mem l))) hm (hE D m (moduloPowers_le _ _ _ _ hm)).1

variable (Z Z' : Admissible F n Λ) {r : ℕ} (c : End F Z'.M → Fin n → Matrix (Fin r) (Fin r) F)

/-! ## The tensor product -/

/-- The variables f ⊗ 1 and 1 ⊗ f on Z ⊗_S Z'. -/
def tensorMaps : Set (End F (Fin r → Z.M)) :=
  {f | (∃ g ∈ Z.maps, f = diag (Fin r) g) ∨ ∃ g ∈ Z'.maps, f = matrixOf (c g) Z.x}

/-- The mixed action of yₗ. -/
noncomputable def mixedY (t : Λ → F) (l : Λ) : End F (Fin r → Z.M) :=
  diag (Fin r) (Z.y l) + t l • ((matrixOf (c (Z'.y l)) Z.x : End F (Fin r → Z.M)) - diag (Fin r) (Z.y l))

theorem mixedY_of_eq_zero {t : Λ → F} {l : Λ} (h : t l = 0) : mixedY Z Z' c t l = diag (Fin r) (Z.y l) := by
  rw [mixedY, h, zero_smul, add_zero]

theorem mixedY_of_eq_one {t : Λ → F} {l : Λ} (h : t l = 1) : mixedY Z Z' c t l = matrixOf (c (Z'.y l)) Z.x := by
  rw [mixedY, h, one_smul, add_sub_cancel]

theorem lowersDegree_tensorMaps {H : ℕ → Submodule F Z.M} (hH : ∀ f ∈ Z.maps, LowersDegree H f) :
    ∀ f ∈ tensorMaps Z Z' c, LowersDegree (fun s => vectors (Fin r) (H s)) f := by
  rintro _ (⟨g, hg, rfl⟩ | ⟨g, hg, rfl⟩)
  · exact lowersDegree_diag _ (hH g hg)
  · exact lowersDegree_matrixOf _ fun j => hH _ (Z.x_mem j)

theorem commute_tensorMaps {ψ : End F Z.M} (hψ : ∀ f ∈ Z.maps, Commute ψ f) :
    ∀ f ∈ tensorMaps Z Z' c, Commute (diag (Fin r) ψ : End F (Fin r → Z.M)) f := by
  rintro _ (⟨g, hg, rfl⟩ | ⟨g, hg, rfl⟩)
  · exact commute_diag _ (hψ g hg)
  · exact commute_diag_matrixOf _ fun j => hψ _ (Z.x_mem j)

variable {c}

/-- The tensor product of `Z` and `Z'`, on which `y l` acts through `Z` if `t l = 0` and through `Z'` if
`t l = 1`. -/
noncomputable def Admissible.mix (h : RepresentedBy Z' r c) (t : Λ → F) : Admissible F n Λ where
  M := Fin r → Z.M
  G := fun s => vectors (Fin r) (Z.G s)
  maps := (Submodule.span F (tensorMaps Z Z' c) : Set (End F (Fin r → Z.M)))
  x := fun j => diag (Fin r) (Z.x j)
  y := mixedY Z Z' c t
  free := Z.free.copies _
  commuting := CommutingMaps.span ⟨lowersDegree_tensorMaps Z Z' c Z.commuting.lowers, by
    rintro _ (⟨g, hg, rfl⟩ | ⟨g, hg, rfl⟩) f hf
    · exact commute_tensorMaps Z Z' c (Z.commuting.commute g hg) f hf
    · rcases hf with ⟨g', hg', rfl⟩ | ⟨g', hg', rfl⟩
      · exact (commute_diag_matrixOf _ fun j => Z.commuting.commute _ hg' _ (Z.x_mem j)).symm
      · exact h.commute g hg g' hg' Z.M Z.x Z.free.isGenerated.commute⟩
  x_mem := fun j => Submodule.subset_span (Or.inl ⟨_, Z.x_mem j, rfl⟩)
  y_mem := fun l => Submodule.add_mem _ (Submodule.subset_span (Or.inl ⟨_, Z.y_mem l, rfl⟩))
    (Submodule.smul_mem _ _ (Submodule.sub_mem _
      (Submodule.subset_span (Or.inr ⟨_, Z'.y_mem l, rfl⟩))
      (Submodule.subset_span (Or.inl ⟨_, Z.y_mem l, rfl⟩))))
  pos := by
    rw [dim_vectors_fin, h.rank_eq]
    exact mul_pos Z'.pos Z.pos

theorem Admissible.mix_rank (h : RepresentedBy Z' r c) (t : Λ → F) : (Z.mix Z' h t).rank = Z'.rank * Z.rank := by
  rw [← h.rank_eq]
  exact dim_vectors_fin r (Z.G 0)

theorem left_mem_mix (h : RepresentedBy Z' r c) (t : Λ → F) {f : End F Z.M} (hf : f ∈ Z.maps) :
    (diag (Fin r) f : End F (Fin r → Z.M)) ∈ (Z.mix Z' h t).maps :=
  Submodule.subset_span (Or.inl ⟨_, hf, rfl⟩)

theorem right_mem_mix (h : RepresentedBy Z' r c) (t : Λ → F) {f : End F Z'.M} (hf : f ∈ Z'.maps) :
    (matrixOf (c f) Z.x : End F (Fin r → Z.M)) ∈ (Z.mix Z' h t).maps :=
  Submodule.subset_span (Or.inr ⟨_, hf, rfl⟩)

/-! ## A general mixture -/

variable {σ : Type} [Fintype σ] (t : F → Λ → F) {S : Finset Λ} {d : Λ → ℕ} {j : ℕ} {μ b ε : ℝ}

theorem isPolynomial_mixedY {l : Λ} (ht : (∀ s, t s l = s) ∨ ∀ s, t s l = 0) :
    IsPolynomial fun s => mixedY Z Z' c (t s) l := by
  rcases ht with ht | ht
  · exact (IsPolynomial.line _ _).congr fun s => by rw [mixedY, ht s]
  · exact (IsPolynomial.const _).congr fun s => (mixedY_of_eq_zero Z Z' c (ht s)).symm

/-- At s = 0 the quotient is a sum of copies of that of `Z`. -/
theorem moduloPowers_mixedY_zero (ht : ∀ l ∈ S, (∀ s, t s l = s) ∨ ∀ s, t s l = 0) (T : Submodule F Z.M) :
    moduloPowers (vectors (Fin r) T) S (mixedY Z Z' c (t 0)) d = vectors (Fin r) (moduloPowers T S Z.y d) := by
  rw [← moduloPowers_vectors]
  exact moduloPowers_congr _ fun l hl => by rw [mixedY_of_eq_zero Z Z' c ((ht l hl).elim (· 0) (· 0))]

variable [Infinite F]

/-- A general mixture has the defect of the left factor. -/
theorem eventually_defectLE_left (h : RepresentedBy Z' r c) (ht : ∀ l ∈ S, (∀ s, t s l = s) ∨ ∀ s, t s l = 0)
    {T : Submodule F Z.M} [FiniteDimensional F T] {v : σ → End F Z.M} (hμ : 0 ≤ μ) (hε : 0 < ε)
    (hc : DefectLE v (moduloPowers T S Z.y d) j μ b) :
    ∀ᶠ s in cofinite, DefectLE (fun q => (diag (Fin r) (v q) : End F (Fin r → Z.M)))
      (moduloPowers (vectors (Fin r) T) S (mixedY Z Z' c (t s)) d) j μ (Z'.rank * b + ε) := by
  refine eventually_defectLE _ _ S (fun s => mixedY Z Z' c (t s))
    (fun l hl => isPolynomial_mixedY Z Z' t (ht l hl)) d 0 hμ ?_ hε
  rw [moduloPowers_mixedY_zero Z Z' t ht, ← h.rank_eq]
  exact hc.copies hμ r

/-- It also has the defect of the right factor. The left factor may be any module `H` in the ambient space of `Z`. -/
theorem eventually_defectLE_right (h : RepresentedBy Z' r c) (ht : ∀ l ∈ S, ∀ s, t s l = s) {H : ℕ → Submodule F Z.M}
    (hH : IsGenerated H Z.x) {v : σ → End F Z'.M} (hv : ∀ q, v q ∈ Z'.maps) {D : ℕ} (hμ : 0 ≤ μ) (hε : 0 < ε)
    (hc : DefectLE v (Z'.quotient S d D) j μ b) :
    ∀ᶠ s in cofinite, DefectLE (fun q => (matrixOf (c (v q)) Z.x : End F (Fin r → Z.M)))
      (moduloPowers (vectors (Fin r) (H D)) S (mixedY Z Z' c (t s)) d) j μ (dim (H 0) * b + ε) := by
  have := hH.finDim D
  refine eventually_defectLE _ _ S (fun s => mixedY Z Z' c (t s))
    (fun l hl => isPolynomial_mixedY Z Z' t (Or.inl (ht l hl))) d 1 hμ ?_ hε
  rw [moduloPowers_congr (y' := fun l => matrixOf (c (Z'.y l)) Z.x) (d' := d) _
    fun l hl => by rw [mixedY_of_eq_one Z Z' c (ht l hl 1)]]
  exact h.defectLE Z.M H Z.x hH σ v hv S d D j μ b hμ hc

end Froberg.Dual
