import RankBarrier.Background.PolynomialMaps
import RankBarrier.Tools.RankRatio
import Shared.Algebra.MvPolynomial.Dimension

/-!
# The parameters of a cone (Section 8.2)

Each cone of the paper is the set of outputs of one circuit, as its parameters vary, and the circuit is the same over every
field. So the cone over a field `K` is covered by a polynomial map, and parameters from a subfield `L` give elements of the
cone over `L`. This file has the rules by which such a description is built up along with the cone.
-/

namespace RankBarrier

variable {L K U U' U'' V V' V'' ι : Type} [Field L] [Field K] [AddCommGroup V] [Module K V] [AddCommGroup V'] [Module K V']
  [AddCommGroup V''] [Module K V'']

/-- Some polynomial map of degree at most `e` covers `X`, and takes parameters from the subfield `L` into `Y`. Here `μ`
extends the scalars from `L` to `K`. -/
def Parametrized (φ : L →+* K) (μ : U → V) (e : ℕ) (Y : Set U) (X : Set V) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (Φ : (ι → K) → V), IsPolyMap e Φ ∧ X ⊆ Set.range Φ ∧ ∀ ξ : ι → L, Φ (φ ∘ ξ) ∈ μ '' Y

/-- The sets `X K` of polynomials, one for each field, are parametrized in degree `e`, compatibly with extension of fields. -/
def IsPolynomialFamily [AddMonoid ι] (e : ℕ) (X : ∀ (K : Type) [Field K], Set (AddMonoidAlgebra K ι)) : Prop :=
  ∀ (L K : Type) [Field L] [Field K] (φ : L →+* K), Parametrized φ (AddMonoidAlgebra.mapRingHom ι φ) e (X L) (X K)

namespace Parametrized

variable {φ : L →+* K} {μ : U → V} {μ' : U' → V'} {μ'' : U'' → V''} {e e' : ℕ} {Y : Set U} {X : Set V} {Y' : Set U'}
  {X' : Set V'}

theorem mono {Y' : Set U} {X' : Set V} (h : Parametrized φ μ e Y X) (he : e ≤ e') (hY : Y ⊆ Y') (hX : X' ⊆ X) :
    Parametrized φ μ e' Y' X' :=
  let ⟨ι, _, Φ, degree, covers, rational⟩ := h
  ⟨ι, ‹_›, Φ, degree.mono he, hX.trans covers, fun ξ => Set.image_mono hY (rational ξ)⟩

/-- The linear combinations of finitely many vectors. -/
theorem span [AddCommGroup U] [Module L U] [Fintype ι] (y : ι → U) (x : ι → V)
    (comm : ∀ ξ : ι → L, μ (∑ i, ξ i • y i) = ∑ i, φ (ξ i) • x i) :
    Parametrized φ μ 1 (Submodule.span L (Set.range y)) (Submodule.span K (Set.range x)) :=
  ⟨ι, ‹_›, fun ξ => ∑ i, ξ i • x i, .sum fun i _ => .term (hasDegreeLE_apply i) _,
    fun _ => (Submodule.mem_span_range_iff_exists_fun K).1,
    fun ξ => ⟨_, (Submodule.mem_span_range_iff_exists_fun L).2 ⟨ξ, rfl⟩, comm ξ⟩⟩

theorem image (h : Parametrized φ μ e Y X) (ρ : U → U') (π : V →ₗ[K] V') (comm : ∀ y, μ' (ρ y) = π (μ y)) :
    Parametrized φ μ' e (ρ '' Y) (π '' X) := by
  obtain ⟨ι, _, Φ, degree, covers, rational⟩ := h
  refine ⟨ι, ‹_›, _, degree.map π, ?_, fun ξ => ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨ξ, rfl⟩ := covers hx
    exact ⟨ξ, rfl⟩
  · obtain ⟨y, hy, eq⟩ := rational ξ
    exact ⟨ρ y, ⟨y, hy, rfl⟩, by rw [comm, eq]⟩

/-- Two parametrizations can be run side by side, on separate parameters. -/
private theorem combine {e'' : ℕ} (h : Parametrized φ μ e Y X) (h' : Parametrized φ μ' e' Y' X') (γ : U → U' → U'')
    (β : V → V' → V'') (comm : ∀ y y', μ'' (γ y y') = β (μ y) (μ' y'))
    (hβ : ∀ {ι : Type} {Φ : (ι → K) → V} {Φ' : (ι → K) → V'}, IsPolyMap e Φ → IsPolyMap e' Φ' →
      IsPolyMap e'' fun ξ => β (Φ ξ) (Φ' ξ)) : Parametrized φ μ'' e'' (Set.image2 γ Y Y') (Set.image2 β X X') := by
  obtain ⟨ι, _, Φ, degree, covers, rational⟩ := h
  obtain ⟨ι', _, Φ', degree', covers', rational'⟩ := h'
  refine ⟨ι ⊕ ι', inferInstance, fun ξ => β (Φ (ξ ∘ .inl)) (Φ' (ξ ∘ .inr)), hβ ?_ ?_, ?_, fun ξ => ?_⟩
  · exact (degree.comp fun i => hasDegreeLE_apply (Sum.inl i)).mono (mul_one e).le
  · exact (degree'.comp fun i => hasDegreeLE_apply (Sum.inr i)).mono (mul_one e').le
  · rintro _ ⟨x, hx, x', hx', rfl⟩
    obtain ⟨ξ, rfl⟩ := covers hx
    obtain ⟨ξ', rfl⟩ := covers' hx'
    exact ⟨Sum.elim ξ ξ', rfl⟩
  · obtain ⟨y, hy, eq⟩ := rational (ξ ∘ .inl)
    obtain ⟨y', hy', eq'⟩ := rational' (ξ ∘ .inr)
    exact ⟨γ y y', ⟨y, hy, y', hy', rfl⟩, by rw [comm, eq, eq']; rfl⟩

theorem image2 (h : Parametrized φ μ e Y X) (h' : Parametrized φ μ' e' Y' X') (γ : U → U' → U'')
    (β : V →ₗ[K] V' →ₗ[K] V'') (comm : ∀ y y', μ'' (γ y y') = β (μ y) (μ' y')) :
    Parametrized φ μ'' (e + e') (Set.image2 γ Y Y') (Set.image2 (β · ·) X X') :=
  combine h h' γ _ comm fun h h' => h.map₂ h' β

theorem sums {Hom : Type} [AddCommGroup U] [FunLike Hom U V] [AddMonoidHomClass Hom U V] {μ : Hom}
    (h : Parametrized φ μ e Y X) (zero : 0 ∈ X) (k : ℝ) : Parametrized φ μ e (sums k Y) (sums k X) := by
  rw [RankBarrier.sums, RankBarrier.sums, Set.insert_eq_of_mem zero]
  induction ⌊k⌋₊ with
  | zero => exact ⟨Unit, inferInstance, fun _ => 0, .const 0, fun _ hx => ⟨0, hx.symm⟩, fun _ => ⟨0, rfl, map_zero μ⟩⟩
  | succ j ih => exact combine ih (h.mono le_rfl (Set.subset_insert 0 Y) subset_rfl) (· + ·) (· + ·) (map_add μ) .add

end Parametrized

/-- For polynomials in commuting variables, the extension of scalars is `MvPolynomial.map`. -/
theorem mapRingHom_eq_map {σ : Type} (φ : L →+* K) : AddMonoidAlgebra.mapRingHom (σ →₀ ℕ) φ = MvPolynomial.map φ := rfl

open MvPolynomial in
/-- The forms of a given degree are parametrized by their coefficients. -/
theorem isPolynomialFamily_forms (n d : ℕ) : IsPolynomialFamily 1 (forms n d) := by
  intro L K _ _ φ
  have span (F : Type) [Field F] :
      forms n d F = Submodule.span F (Set.range fun s : monomialsOfDegree (Fin n) d => monomial s.1 (1 : F)) := by
    change (homogeneousSubmodule (Fin n) F d : Set (MvPolynomial (Fin n) F)) = _
    rw [homogeneousSubmodule_eq, restrictSupport_eq_span, Set.image_eq_range]
    rfl
  rw [span L, span K, mapRingHom_eq_map]
  exact .span _ _ fun ξ => by simp [smul_eq_C_mul]

end RankBarrier
