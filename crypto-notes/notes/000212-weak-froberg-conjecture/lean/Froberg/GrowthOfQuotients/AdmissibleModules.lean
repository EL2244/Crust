import Froberg.GrowthOfQuotients.Defect
import Froberg.Dual.Matrices
/-!
# Admissible modules and their infima (Section 8.2)

An admissible module is a tuple of commuting matrices of linear forms, seen as a module over S[y₁, y₂, …]. The
variables yₗ whose powers may be divided out are indexed by a type `Λ`, and a finite set `S` says which are.

| Paper | Lean |
|-|-|
| the rank r(Z) | `Z.rank` |
| Z̄ and Z^(i), in degree D | `Z.quotient S d D` and `Z.quotient (S.erase i) d D` |
| h_D and h_D^(i) | `hInf F n S d D` and `hInf F n (S.erase i) d D` |
| βᵢ^{D-j,D}(μ) | `beta F n (S.erase i) d D j μ` |

The field `F` need only be infinite. In the code, `δ` is a small error and not the defect.
-/
namespace Froberg.Dual
open Module
universe u

variable {F : Type u} [Field F]

/-- **Definition 8.3.** An admissible module is a free module over F[x₁, …, xₙ], with a basis in degree zero, on
which further commuting variables act. -/
structure Admissible (F : Type u) [Field F] (n : ℕ) (Λ : Type) : Type (u + 1) where
  M : Type u
  [addCommGroup : AddCommGroup M]
  [isModule : Module F M]
  /-- The homogeneous components. -/
  G : ℕ → Submodule F M
  /-- All the commuting maps of degree one that act: the `x j`, the `y l`, and the spare variables. -/
  maps : Set (End F M)
  x : Fin n → End F M
  y : Λ → End F M
  free : IsFree G x
  commuting : CommutingMaps G maps
  x_mem : ∀ j, x j ∈ maps
  y_mem : ∀ l, y l ∈ maps
  pos : 0 < dim (G 0)

attribute [instance] Admissible.addCommGroup Admissible.isModule

variable {n : ℕ} {Λ : Type}

/-- The rank r(Z). -/
noncomputable def Admissible.rank (Z : Admissible F n Λ) : ℝ := dim (Z.G 0)

/-- The component of degree `D` of the quotient by the powers `y l ^ d l` with `l ∈ S`. -/
def Admissible.quotient (Z : Admissible F n Λ) (S : Finset Λ) (d : Λ → ℕ) (D : ℕ) : Submodule F Z.M :=
  moduloPowers (Z.G D) S Z.y d

/-- The defect of that quotient, from degree `D - j` to degree `D`, is at most b r(Z). This is to hold already when
the quotients are required to be modules only over some family of the variables, indexed by `σ`. -/
def Admissible.DefectLE (Z : Admissible F n Λ) (σ : Type) (S : Finset Λ) (d : Λ → ℕ) (D j : ℕ) (μ b : ℝ) : Prop :=
  ∃ v : σ → End F Z.M, (∀ i, v i ∈ Z.maps) ∧ Dual.DefectLE v (Z.quotient S d D) j μ (b * Z.rank)

/-- The least defect β(μ): the infimum of the defect, divided by the rank, over all admissible modules. -/
noncomputable def beta (F : Type u) [Field F] (n : ℕ) (S : Finset Λ) (d : Λ → ℕ) (D j : ℕ) (μ : ℝ) : ℝ :=
  sInf {b | ∃ (Z : Admissible F n Λ) (σ : Type) (_ : Fintype σ), Z.DefectLE σ S d D j μ b}

/-- The infimum h_D of the dimension of the quotient in degree `D`, divided by the rank. It is the value of β at
μ = 0, and is characterized by `hInf_le` and `exists_dim_le_hInf`. -/
noncomputable def hInf (F : Type u) [Field F] (n : ℕ) (S : Finset Λ) (d : Λ → ℕ) (D : ℕ) : ℝ :=
  beta F n S d D 0 0

/-! ## Basic properties -/

instance (Z : Admissible F n Λ) (s : ℕ) : FiniteDimensional F (Z.G s) := Z.free.isGenerated.finDim s

theorem Admissible.quotient_le (Z : Admissible F n Λ) (S : Finset Λ) (d : Λ → ℕ) (D : ℕ) : Z.quotient S d D ≤ Z.G D :=
  moduloPowers_le _ _ _ _

instance (Z : Admissible F n Λ) (S : Finset Λ) (d : Λ → ℕ) (D : ℕ) : FiniteDimensional F (Z.quotient S d D) :=
  Submodule.finiteDimensional_of_le (Z.quotient_le S d D)

theorem Admissible.rank_pos (Z : Admissible F n Λ) : 0 < Z.rank := Z.pos

theorem Admissible.isLinearMatrix (Z : Admissible F n Λ) {f : End F Z.M} (h : f ∈ Z.maps) : IsLinearMatrix Z.G Z.x f :=
  ⟨Z.commuting.lowers f h, fun j => Z.commuting.commute _ (Z.x_mem j) f h⟩

/-- The admissible module of rank one on which all `y l` act as zero. -/
noncomputable def Admissible.base (F : Type u) [Field F] (n : ℕ) (Λ : Type) : Admissible F n Λ where
  M := (Fin n → ℕ) → F
  G := ringComponent F n
  maps := (Submodule.span F (Set.range (ringVar F n)) : Set (End F ((Fin n → ℕ) → F)))
  x := ringVar F n
  y := fun _ => 0
  free := isFree_ring n
  commuting := commutingMaps_linearForms F n
  x_mem := fun j => Submodule.subset_span ⟨j, rfl⟩
  y_mem := fun _ => Submodule.zero_mem _
  pos := by rw [dim_ringComponent, Nat.multichoose_zero_right]; norm_num

theorem Admissible.base_rank : (Admissible.base F n Λ).rank = 1 := by
  show dim (ringComponent F n 0) = 1
  rw [dim_ringComponent, Nat.multichoose_zero_right, Nat.cast_one]

theorem Admissible.DefectLE.nonneg {Z : Admissible F n Λ} {σ : Type} {S : Finset Λ} {d : Λ → ℕ} {D j : ℕ}
    {μ b : ℝ} (h : Z.DefectLE σ S d D j μ b) : 0 ≤ b := by
  obtain ⟨v, _, h⟩ := h
  exact nonneg_of_mul_nonneg_left h.nonneg Z.rank_pos

theorem Admissible.DefectLE.mono {Z : Admissible F n Λ} {σ : Type} {S : Finset Λ} {d : Λ → ℕ} {D j : ℕ} {μ μ' b b' : ℝ}
    (h : Z.DefectLE σ S d D j μ b) (hμ : μ ≤ μ') (hb : b ≤ b') : Z.DefectLE σ S d D j μ' b' := by
  obtain ⟨v, hv, h⟩ := h
  exact ⟨v, hv, h.mono le_rfl hμ (mul_le_mul_of_nonneg_right hb Z.rank_pos.le)⟩

theorem Admissible.DefectLE.dim_le {Z : Admissible F n Λ} {σ : Type} {S : Finset Λ} {d : Λ → ℕ} {D j : ℕ}
    {b : ℝ} (h : Z.DefectLE σ S d D j 0 b) : dim (Z.quotient S d D) ≤ b * Z.rank := by
  obtain ⟨v, _, h⟩ := h
  exact defectLE_zero_iff.1 h

theorem Admissible.defectLE_of_dim_le (Z : Admissible F n Λ) {S : Finset Λ} {d : Λ → ℕ} {D : ℕ} (j : ℕ) {b : ℝ}
    (h : dim (Z.quotient S d D) ≤ b * Z.rank) : Z.DefectLE Empty S d D j 0 b :=
  ⟨fun i => i.elim, fun i => i.elim, defectLE_zero_iff.2 h⟩

/-! ## The infima are lower bounds, and are approached -/

theorem beta_le {Z : Admissible F n Λ} {σ : Type} [Fintype σ] {S : Finset Λ} {d : Λ → ℕ} {D j : ℕ}
    {μ b : ℝ} (h : Z.DefectLE σ S d D j μ b) : beta F n S d D j μ ≤ b :=
  csInf_le ⟨0, fun _ ⟨_, _, _, h⟩ => h.nonneg⟩ ⟨Z, σ, inferInstance, h⟩

theorem hInf_le (Z : Admissible F n Λ) {S : Finset Λ} {d : Λ → ℕ} {D : ℕ} {b : ℝ}
    (h : dim (Z.quotient S d D) ≤ b * Z.rank) : hInf F n S d D ≤ b := beta_le (Z.defectLE_of_dim_le 0 h)

theorem exists_defectLE_beta (F : Type u) [Field F] (n : ℕ) (S : Finset Λ) (d : Λ → ℕ) (D j : ℕ) {μ δ : ℝ} (hμ : 0 ≤ μ)
    (hδ : 0 < δ) :
    ∃ (Z : Admissible F n Λ) (σ : Type) (_ : Fintype σ), Z.DefectLE σ S d D j μ (beta F n S d D j μ + δ) := by
  have hne : Set.Nonempty
      {b | ∃ (Z : Admissible F n Λ) (σ : Type) (_ : Fintype σ), Z.DefectLE σ S d D j μ b} :=
    ⟨dim ((Admissible.base F n Λ).quotient S d D), Admissible.base F n Λ, Empty, inferInstance,
      ((Admissible.base F n Λ).defectLE_of_dim_le j (by rw [Admissible.base_rank, mul_one])).mono hμ le_rfl⟩
  obtain ⟨b, ⟨Z, σ, hσ, h⟩, hb⟩ := exists_lt_of_csInf_lt hne (lt_add_of_pos_right _ hδ)
  exact ⟨Z, σ, hσ, h.mono le_rfl hb.le⟩

theorem exists_dim_le_hInf (F : Type u) [Field F] (n : ℕ) (S : Finset Λ) (d : Λ → ℕ) (D : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ Z : Admissible F n Λ, dim (Z.quotient S d D) ≤ (hInf F n S d D + δ) * Z.rank := by
  obtain ⟨Z, _, _, h⟩ := exists_defectLE_beta F n S d D 0 le_rfl hδ
  exact ⟨Z, h.dim_le⟩

/-- An inequality holds if it holds up to a fixed multiple of every positive error. -/
theorem le_of_small {a b : ℝ} (C : ℝ) (h : ∀ δ : ℝ, 0 < δ → a ≤ b + δ * C) : a ≤ b :=
  le_of_forall_pos_le_add fun ε hε =>
    have ⟨δ, hδ, small⟩ := exists_pos_mul_lt hε C
    by linarith [h δ hδ]

end Froberg.Dual
