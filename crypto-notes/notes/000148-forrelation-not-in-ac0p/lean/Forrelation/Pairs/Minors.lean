import Forrelation.Background.Dimension
import Forrelation.Pairs.Operators

/-!
# The loss for a pair is a dimension, less two excess overlaps (Lemmas 4.1 and 10.2)

Multiplication by a polynomial never removes a variable from a monomial, so its matrix is *triangular*. Nothing else is used
in this file. For a triangular matrix, the ranks of the deletions and contractions give the dimensions of the spaces `Wᵢ` and
`Mᵢ`, and lower bounds for their overlaps. The excess overlaps are `σ` and `τ`.
-/

noncomputable section
namespace Forrelation
open Finset

variable {K ι κ : Type} [Field K]

/-- A monomial times a basis vector. For a single polynomial, rather than a matrix of them, `κ` has one element. -/
abbrev Monomial (ι κ : Type) : Type := (ι → Bool) × κ

/-- A matrix whose rows and columns are monomials. -/
abbrev MonomialMatrix (ι κ K : Type) : Type := Matrix (Monomial ι κ) (Monomial ι κ) K

/-- The image of a monomial is a combination of its multiples. -/
def Triangular (B : MonomialMatrix ι κ K) : Prop := ∀ t' t, B t' t ≠ 0 → t.1 ≤ t'.1

/-- The submatrix on the monomials in `S`. -/
def minor (S : Set (ι → Bool)) (B : MonomialMatrix ι κ K) : MonomialMatrix ι κ K := block (Prod.fst ⁻¹' S) (Prod.fst ⁻¹' S) B

variable {B : MonomialMatrix ι κ K}

theorem minor_minor (S S' : Set (ι → Bool)) (B : MonomialMatrix ι κ K) : minor S' (minor S B) = minor (S ∩ S') B :=
  block_block ..

protected theorem Triangular.block (hB : Triangular B) (R C : Set (Monomial ι κ)) : Triangular (block R C B) :=
  fun t' t ne => hB t' t (block_ne_zero.1 ne).2.2

/-- An *ideal* of monomials contains all multiples of its members, so it is an upper set. -/
theorem isUpperSet_half (i : ι) : IsUpperSet (half i true) := fun _ _ le => le i

variable [Fintype ι] [DecidableEq ι] [Fintype κ]

/-- The quantity `w`: the rank of the submatrix on a set of monomials. -/
def rankOn (B : MonomialMatrix ι κ K) : Quantity ι := fun S => (minor S B).rank

theorem rankOn_nonneg (B : MonomialMatrix ι κ K) (S : Set (ι → Bool)) : 0 ≤ rankOn B S := Nat.cast_nonneg _

@[simp] theorem rankOn_empty (B : MonomialMatrix ι κ K) : rankOn B ∅ = 0 := by
  have : minor ∅ B = 0 := by ext; simp [minor, block]
  simp [rankOn, this]

/-! ## The spaces, and the three integers -/

section
variable (B) (S I : Set (ι → Bool))

/-- In the state `S`, the span of the images of the monomials in `I`. For `I = half i true` this is `Wᵢ`. -/
def spaceW : Submodule K (Monomial ι κ → K) := columnSpan (minor S B) (Prod.fst ⁻¹' I)

/-- In the state `S`, the images that consist of monomials in `I`. For `I = half i true` this is `Mᵢ`. -/
def spaceM : Submodule K (Monomial ι κ → K) := spaceW B S Set.univ ⊓ Pi.spanSubset K (Prod.fst ⁻¹' I)

/-- `σᵢⱼ = dim (Wᵢ ∩ Wⱼ) / Wᵢⱼ`. -/
def sigma (i j : ι) : Quantity ι := fun S =>
  dim (spaceW B S (half i true) ⊓ spaceW B S (half j true)) - dim (spaceW B S (half i true ∩ half j true))

/-- `τᵢⱼ = dim Mᵢⱼ / (Mᵢ + Mⱼ)`. -/
def tau (i j : ι) : Quantity ι := fun S =>
  dim (spaceM B S (half i true ∪ half j true)) - dim (spaceM B S (half i true) ⊔ spaceM B S (half j true))

/-- `κᵢⱼ = dim (Mᵢ ∩ Mⱼ) / ((Wᵢ ∩ Mⱼ) + (Wⱼ ∩ Mᵢ))`. -/
def kappa (i j : ι) : Quantity ι := fun S =>
  dim (spaceM B S (half i true) ⊓ spaceM B S (half j true)) -
    dim (spaceW B S (half i true) ⊓ spaceM B S (half j true) ⊔ spaceW B S (half j true) ⊓ spaceM B S (half i true))

end

variable {I J S : Set (ι → Bool)} {i j : ι}

theorem spaceW_mono (h : I ⊆ J) : spaceW B S I ≤ spaceW B S J := columnSpan_mono _ fun _ mem => h mem

theorem spaceM_mono (h : I ⊆ J) : spaceM B S I ≤ spaceM B S J := inf_le_inf_left _ (spanSubset_mono fun _ mem => h mem)

theorem Triangular.spaceW_le (hB : Triangular B) (i : ι) : spaceW B S (half i true) ≤ spaceM B S (half i true) :=
  le_inf (spaceW_mono (Set.subset_univ _)) (columnSpan_le_spanSubset fun t' t ne => hB.block _ _ t' t ne i)

theorem sigma_nonneg : 0 ≤ sigma B i j S :=
  sub_nonneg.2 (dim_mono (le_inf (spaceW_mono Set.inter_subset_left) (spaceW_mono Set.inter_subset_right)))

theorem tau_nonneg : 0 ≤ tau B i j S :=
  sub_nonneg.2 (dim_mono (sup_le (spaceM_mono Set.subset_union_left) (spaceM_mono Set.subset_union_right)))

theorem Triangular.kappa_nonneg (hB : Triangular B) : 0 ≤ kappa B i j S :=
  sub_nonneg.2 (dim_mono (sup_le (inf_le_inf_right _ (hB.spaceW_le i))
    (le_inf inf_le_right (inf_le_left.trans (hB.spaceW_le j)))))

/-! ## Their dimensions -/

theorem dim_spaceW_univ : dim (spaceW B S Set.univ) = rankOn B S := (rank_eq_dim _).symm

variable [DecidableEq κ]

namespace Triangular

/-- The columns in an ideal vanish outside the rows in it. -/
theorem dim_spaceW (hB : Triangular B) (hI : IsUpperSet I) : dim (spaceW B S I) = rankOn B (S ∩ I) := by
  have : minor I (minor S B) = block Set.univ (Prod.fst ⁻¹' I) (minor S B) := block_congr fun t' t ne => by
    simpa using hI (hB.block _ _ t' t ne)
  have zero : Pi.spanSubset K (∅ : Set (Monomial ι κ)) = ⊥ := by simp [Pi.spanSubset]
  rw [rankOn, ← minor_minor, this, rank_block, Set.compl_univ, zero, inf_bot_eq, dim_bot, sub_zero, spaceW]

/-- Discarding the rows in an ideal `J` also discards the columns in it. -/
theorem dim_spaceW_inf_spaceM (hB : Triangular B) (hI : IsUpperSet I) (hJ : IsUpperSet J) :
    dim (spaceW B S I ⊓ spaceM B S J) = rankOn B (S ∩ I) - rankOn B (S ∩ I ∩ Jᶜ) := by
  have : minor (I ∩ Jᶜ) (minor S B) = block (Prod.fst ⁻¹' J)ᶜ (Prod.fst ⁻¹' I) (minor S B) := block_congr fun t' t ne => by
    have := hI (hB.block _ _ t' t ne)
    have := hJ (hB.block _ _ t' t ne)
    simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_compl_iff]
    tauto
  rw [← hB.dim_spaceW hI, rankOn, Set.inter_assoc, ← minor_minor, this, rank_block, compl_compl, ← spaceW, sub_sub_cancel,
    spaceM, ← inf_assoc, inf_eq_left.2 (spaceW_mono (Set.subset_univ I))]

theorem dim_spaceM (hB : Triangular B) (hJ : IsUpperSet J) : dim (spaceM B S J) = rankOn B S - rankOn B (S ∩ Jᶜ) := by
  simpa [spaceM] using hB.dim_spaceW_inf_spaceM (S := S) isUpperSet_univ hJ

variable (hB : Triangular B) (i j : ι)
include hB

theorem dim_W : dim (spaceW B S (half i true)) = opX i (rankOn B) S := hB.dim_spaceW (isUpperSet_half i)

theorem dim_M : dim (spaceM B S (half i true)) = opY i (rankOn B) S := by
  rw [hB.dim_spaceM (isUpperSet_half i), compl_half, opY_apply]

theorem dim_W_inf_W :
    dim (spaceW B S (half i true) ⊓ spaceW B S (half j true)) = opX i (opX j (rankOn B)) S + sigma B i j S := by
  rw [sigma, hB.dim_spaceW ((isUpperSet_half i).inter (isUpperSet_half j)), opX_apply, opX_apply, Set.inter_assoc]
  ring

theorem dim_M_inf_M :
    dim (spaceM B S (half i true) ⊓ spaceM B S (half j true)) = opY i (opY j (rankOn B)) S + tau B i j S := by
  rw [tau, hB.dim_spaceM ((isUpperSet_half i).union (isUpperSet_half j)), dim_sup]
  simp only [hB.dim_M, opY_apply, Set.compl_union, compl_half, Set.inter_assoc]
  ring

/-- **Lemmas 4.1 and 10.2.** The loss for a pair is `κ - σ - τ`. -/
theorem loss_eq : opZ i (opZ j (rankOn B)) S = kappa B i j S - sigma B i j S - tau B i j S := by
  have both : spaceW B S (half i true) ⊓ spaceM B S (half j true) ⊓ (spaceW B S (half j true) ⊓ spaceM B S (half i true)) =
      spaceW B S (half i true) ⊓ spaceW B S (half j true) :=
    le_antisymm (inf_le_inf inf_le_left inf_le_left) fun _ ⟨hi, hj⟩ => ⟨⟨hi, hB.spaceW_le j hj⟩, hj, hB.spaceW_le i hi⟩
  rw [kappa, dim_sup, both, hB.dim_W_inf_W, hB.dim_M_inf_M]
  simp only [hB.dim_spaceW_inf_spaceM (isUpperSet_half _) (isUpperSet_half _), opX_apply, opY_apply, opZ_apply, compl_half,
    Set.inter_right_comm S (half j true) (half i false)]
  ring

/-- Inequality (4.3): the absolute value of the loss is at most a sum of dimensions, in which nothing cancels. -/
theorem abs_loss_le : |opZ i (opZ j (rankOn B)) S| ≤ kappa B i j S + sigma B i j S + tau B i j S := by
  have : 0 ≤ kappa B i j S := hB.kappa_nonneg
  have : 0 ≤ sigma B i j S := sigma_nonneg
  have : 0 ≤ tau B i j S := tau_nonneg
  rw [hB.loss_eq, abs_le]
  constructor <;> linarith

end Triangular
end Forrelation
