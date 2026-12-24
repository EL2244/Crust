import LowDegreeSharing.LowerBound.Expansion
import LowDegreeSharing.LowerBound.Groups
import Shared.Probability.Coupling

/-!
# The count (Proposition 4.8)

A dealer with short shares has a rough copy whose seed is about as long as the shares. The copy is a list of polynomials
in few variables, and it describes the access structure. There are few such lists.
-/

namespace LowDegreeSharing

open Finset

variable {n d B : ℕ} {δ ε τ : ℝ} {Γ : AccessStructure n} {ι U : Type} [Fintype ι] [Finite U] [Nonempty U]

/-- Two ways of dealing shares describe `Γ` if its authorized coalitions are those that tell them apart with advantage
above `τ`. This is equation (4.4). -/
def Describes {H : Fin n → Type} (τ : ℝ) (f₀ f₁ : U → ∀ i, H i) (Γ : AccessStructure n) : Prop :=
  ∀ A, Γ.Authorizes A ↔ τ < statDist (law fun u => A.restrict (f₀ u)) (law fun u => A.restrict (f₁ u))

/-- `Γ` is described by two polynomials of degree `d` that turn a seed `ι → Bool` into `B` bits of shares. -/
def HasShortDescription (ι : Type) [Fintype ι] (d B : ℕ) (τ : ℝ) (Γ : AccessStructure n) : Prop :=
  ∃ (H : Fin n → Type) (_ : ∀ i, AddCommGroup (H i)) (_ : ∀ i, Finite (H i)) (f₀ f₁ : (ι → Bool) → ∀ i, H i),
    Nat.card (∀ i, H i) ≤ 2 ^ B ∧ IsCubePolynomial f₀ d ∧ IsCubePolynomial f₁ d ∧ Describes τ f₀ f₁ Γ

/-- A rough copy of the dealer describes the access structure. -/
theorem Scheme.Realizes.describes {P : Scheme n} (realizes : P.Realizes Γ δ ε) {s₀ s₁ : P.Secret} (distinct : s₀ ≠ s₁)
    {ρ : U → P.Randomness} (rough : IsRoughCopy δ ε (P.deal s₀) (P.deal s₁) ρ) :
    Describes (threshold δ ε) (fun u => P.deal s₀ (ρ u)) (fun u => P.deal s₁ (ρ u)) Γ := fun A =>
  IsRoughCopy.allowed_iff (view := P.view A) (rough.part A.restrict) distinct (realizes.reveals A) (realizes.hides A)

/-- **A dealer with short shares has a short description,** however much randomness it uses. -/
theorem Scheme.HasDegree.hasShortDescription {P : Scheme n} (degree : P.HasDegree d) (errors : SmallErrors δ ε)
    (realizes : P.Realizes Γ δ ε) (short : P.size ≤ B) :
    HasShortDescription (Fin (B + extraBits δ ε)) d B (threshold δ ε) Γ := by
  obtain ⟨_, _, degree⟩ := degree
  obtain ⟨s₀, s₁, distinct⟩ := exists_pair_ne P.Secret
  have few := card_le_of_size_le short
  obtain ⟨ρ, -, rough⟩ := Law.exists_not_of_pr_lt_one _
    ((pr_not_roughCopy errors few (P.deal s₀) (P.deal s₁)).trans_lt (by norm_num))
  exact ⟨P.Share, _, P.finiteShare, _, _, few, (degree s₀).comp_affine ρ, (degree s₁).comp_affine ρ,
    realizes.describes distinct (not_not.1 rough)⟩

/-- The names of the shares do not matter. -/
theorem Describes.rename {H H' : Fin n → Type} {f₀ f₁ : U → ∀ i, H i} (h : Describes τ f₀ f₁ Γ) (e : ∀ i, H i ≃ H' i) :
    Describes τ (fun u i => e i (f₀ u i)) (fun u i => e i (f₁ u i)) Γ := fun A => by
  rw [h A, ← statDist_map_of_injective _ _ (Equiv.piCongrRight fun i : A => e i).injective]
  rfl

/-- Once the groups are fixed, a description is two lists of coefficients. -/
theorem card_le_of_describes (H : Fin n → Type) [∀ i, AddCommGroup (H i)] [∀ i, Finite (H i)]
    (few : Nat.card (∀ i, H i) ≤ 2 ^ B) (s : Finset (AccessStructure n))
    (h : ∀ Γ : s, ∃ f₀ f₁ : {f : (ι → Bool) → ∀ i, H i // IsCubePolynomial f d}, Describes τ f₀.1 f₁.1 Γ.1) :
    #s ≤ 2 ^ (2 * B * chooseAtMost (Fintype.card ι) d) := by
  choose f₀ f₁ describes using h
  have each := (card_cubePolynomials (ι := ι) (d := d)).trans (Nat.pow_le_pow_left few _)
  rw [← Nat.card_eq_finsetCard]
  refine (Nat.card_le_card_of_injective (fun Γ => (f₀ Γ, f₁ Γ)) fun Γ Γ' same => ?_).trans ?_
  · ext A
    rw [describes Γ A, describes Γ' A, (Prod.mk.inj same).1, (Prod.mk.inj same).2]
  · rw [Nat.card_prod]
    exact (Nat.mul_le_mul each each).trans_eq (by ring)

/-- **Few access structures have a short description.** -/
theorem card_hasShortDescription_le :
    Nat.card {Γ : AccessStructure n // HasShortDescription ι d B τ Γ} ≤
      2 ^ (2 * B * chooseAtMost (Fintype.card ι) d + (3 * B + n)) := by
  classical
  have := Fintype.ofFinite (AccessStructure n)
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, pow_add]
  set s : Finset (AccessStructure n) := {Γ | HasShortDescription ι d B τ Γ}
  -- Write each group as a product of cyclic groups.
  have standard : ∀ Γ ∈ s, ∃ t : Fin n → List ℕ, Nat.card (∀ i, CyclicProduct (t i)) ≤ 2 ^ B ∧
      ∃ f₀ f₁ : {f : (ι → Bool) → ∀ i, CyclicProduct (t i) // IsCubePolynomial f d}, Describes τ f₀.1 f₁.1 Γ := by
    intro Γ hΓ
    obtain ⟨H, _, _, f₀, f₁, few, poly₀, poly₁, describes⟩ := (mem_filter.1 hΓ).2
    choose t iso using fun i => exists_cyclicProduct (H i)
    let e := AddEquiv.piCongrRight fun i => (iso i).some
    exact ⟨t, Nat.card_congr e.toEquiv ▸ few, ⟨_, poly₀.map e.toAddMonoidHom⟩, ⟨_, poly₁.map e.toAddMonoidHom⟩,
      describes.rename fun i => (iso i).some.toEquiv⟩
  choose! groups few described using standard
  have few' : ∀ t ∈ s.image groups, Nat.card (∀ i, CyclicProduct (t i)) ≤ 2 ^ B := forall_mem_image.2 few
  refine (card_le_mul_card_image s _ fun t ht => ?_).trans (Nat.mul_le_mul_left _ (card_groupTuples_le _ few'))
  refine card_le_of_describes (τ := τ) _ (few' t ht) _ fun ⟨Γ, hΓ⟩ => ?_
  obtain ⟨mem, rfl⟩ := mem_filter.1 hΓ
  exact described Γ mem

/-- **Proposition 4.8.** -/
theorem few_short_schemes : FewShortSchemes := by
  intro n d B δ ε hd errors
  calc _ ≤ Nat.card {Γ : AccessStructure n // HasShortDescription (Fin (B + extraBits δ ε)) d B (threshold δ ε) Γ} := by
        refine Nat.card_mono (Set.toFinite _) ?_
        exact fun Γ ⟨P, degree, realizes, short⟩ => degree.hasShortDescription errors realizes short
    _ ≤ _ := card_hasShortDescription_le
    _ ≤ 2 ^ (3 * B * chooseAtMost (B + extraBits δ ε) d + 2 * n + 2) := by
      have : 3 ≤ chooseAtMost (B + extraBits δ ε) d := by
        linarith [lt_chooseAtMost (B + extraBits δ ε) hd, errors.six_le_extraBits]
      rw [Fintype.card_fin]
      exact Nat.pow_le_pow_right two_pos (by linarith [Nat.mul_le_mul_left B this])

end LowDegreeSharing
