import SumsOfProducts.Statements
import SumsOfProducts.Blocks.Foreheads
import Shared.Algebra.Fields.Defs

/-!
# From views to blocks (Section 14)

A product of many functions of short views is a short sum of products for polylogarithmically many blocks. The factors
are put at the leaves of a tree, and each batch is merged into one factor whose digests are only polylogarithmically
longer. The arithmetic takes place in a large field, where sums over all scalars cancel the unwanted terms.

The algebra of Section 13 is in the folder `Degrees`: merging two vectors raises the degree (`Interpolation`), and
chains of links lower it again (`DedekindMertens`, `Phases`, `Chains`, `Lowering`). The folder `Blocks` has the players:
`Turn` for one member of a team, `Absorbing` for one batch, and `Tree` for all the levels.
-/

noncomputable section

namespace SumsOfProducts

open Blocks Degrees Filter

/-- Proposition 6.4, with the number of blocks and the cost that the tree gives. -/
theorem Blocks.prod_views_mem {X : Type} {ℓ m h σ K T T₀ : ℕ} (fits : ∀ V, 0 < V → V ≤ 2 ^ ℓ → Fits ℓ V) (pos : 0 < ℓ)
    (hm : 0 < m) (few : m ^ h ≤ 2 ^ ℓ) (shallow : h ≤ ℓ) (hσ : 0 < σ) (short : stretch ℓ ^ h * σ ≤ 2 ^ ℓ)
    (hK : K ≤ m ^ h) (enough : h * (m * teamSize ℓ) + 2 ≤ T₀) (hT : T₀ ≤ T) {B : Fin T → Set X}
    (disjoint : DisjointBlocks B) (V : Fin K → (X → 𝔽₂) →ₗ[𝔽₂] (Fin σ → 𝔽₂)) (χ : Fin K → BoolFun (Fin σ)) :
    (fun x => ∏ a, χ a (V a x)) ∈ sumsOf (2 ^ (treeCost ℓ m h σ + fieldBits ℓ * T₀)) (products B) := by
  obtain ⟨k, _, _, _, _, _, hk⟩ : ∃ (k : Type) (_ : Field k) (_ : Fintype k) (_ : DecidableEq k) (_ : CharP k 2)
      (_ : Algebra 𝔽₂ k), Fintype.card k = 2 ^ fieldBits ℓ :=
    ⟨GaloisField 2 (fieldBits ℓ), inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
      GaloisField.fintype_card 2 _ (by unfold fieldBits; omega)⟩
  have factor := view_mem_factors (k := k) (σ := σ) (B := fun v => B (Fin.castLE hT v))
    (disjoint.comp_of_injective (Fin.castLE_injective hT))
  obtain ⟨J, _, G, count, -, tree⟩ := merge_tree (C := fun v => blind k (B (Fin.castLE hT v))) (S := Finset.univ)
    hk fits hm h few shallow hσ short (by simpa using enough)
  -- Put the factors at the leaves, and 1 at the leaves that are left over.
  obtain ⟨leaf⟩ : Nonempty (Fin K ↪ J) := Function.Embedding.nonempty_of_card_le (by simpa [count] using hK)
  let f : J → (X → 𝔽₂) → k := Function.extend leaf (fun a x => algebraMap 𝔽₂ k (χ a (V a x))) 1
  have used (a) : f (leaf a) = fun x => algebraMap 𝔽₂ k (χ a (V a x)) := leaf.injective.extend_apply _ _ a
  have unused (y) (hy : y ∉ Set.range leaf) : f y = 1 := Function.extend_apply' _ _ y hy
  have overField := tree (∏ y, f y) <| Set.finsetProd_mem_finsetProd _ _ _ fun y _ => by
    by_cases hy : y ∈ Set.range leaf
    · obtain ⟨a, rfl⟩ := hy
      rw [used]
      exact factor (V a) (fun z => algebraMap 𝔽₂ k (χ a z)) _ _
    · rw [unused y hy]
      exact factor 0 (fun _ => 1) _ _
  rw [← Fintype.prod_of_injective leaf leaf.injective _ f unused fun a => (used a).symm] at overField
  -- Return to bits by a linear map that fixes them.
  obtain ⟨ψ, fixes⟩ := (Algebra.linearMap 𝔽₂ k).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 (algebraMap 𝔽₂ k).injective)
  let bitOf : ((X → 𝔽₂) → k) →+ BoolFun X := ψ.toAddMonoidHom.compLeft _
  have same : bitOf (∏ a, fun x => algebraMap 𝔽₂ k (χ a (V a x))) = fun x => ∏ a, χ a (V a x) := funext fun x => by
    refine Eq.trans (congrArg ψ ?_) (LinearMap.congr_fun fixes (∏ a, χ a (V a x)))
    exact (Finset.prod_apply ..).trans (map_prod (algebraMap 𝔽₂ k) _ _).symm
  rw [← same, pow_add]
  refine map_mem_sumsOf bitOf overField fun g hg => ?_
  have bits := comp_mem_sumsOf_products (Fin.castLE hT) ψ hg
  rwa [hk, Fintype.card_fin, ← pow_mul] at bits

/-- **Proposition 6.4.** -/
theorem from_views_to_blocks : FromViewsToBlocks := by
  obtain ⟨C, bound⟩ : ∃ C, ∀ᶠ ℓ in atTop,
      ℓ * factorCost ℓ + (ℓ * teamSize ℓ + 2) * (2 * fieldBits ℓ) + stretch ℓ ≤ ℓ ^ C :=
    Shared.polyBounded_iff_eventually.1 <| by
      simp only [factorCost, turnCost, stretch, groupSize, teamSize, fieldBits, links, phaseLength, rounds]
      fun_prop
  refine ⟨C + 1, by omega, ?_⟩
  filter_upwards [bound, eventually_fits, eventually_gt_atTop 0] with ℓ bound fits pos
  replace bound := bound.trans (Nat.pow_le_pow_right pos (Nat.le_add_right C 1))
  generalize C + 1 = C at bound ⊢
  intro m h σ K T Λ hm _ hσ few short hK hT hΛ X _ V χ B disjoint
  have shallow : h ≤ ℓ := (Nat.pow_le_pow_iff_right Nat.one_lt_two).1 ((Nat.pow_le_pow_left hm h).trans few)
  have root : stretch ℓ ^ h * σ ≤ ℓ ^ (C * h) * σ := by
    rw [pow_mul]
    exact Nat.mul_le_mul_right σ (Nat.pow_le_pow_left (by omega) h)
  have enough : h * (m * teamSize ℓ) + 2 ≤ m * (ℓ * teamSize ℓ + 2) :=
    (Nat.add_le_add (Nat.mul_le_mul_right _ shallow) (show 2 ≤ m * 2 by omega)).trans_eq (by ring)
  have players : m * (ℓ * teamSize ℓ + 2) ≤ T := by
    have := Nat.le_mul_of_pos_right (ℓ * teamSize ℓ + 2) (show 0 < 2 * fieldBits ℓ by unfold fieldBits; omega)
    exact (Nat.mul_le_mul_left m (by omega)).trans hT
  refine isSumOnBlocks_of_mem_two_pow (prod_views_mem fits pos (by omega) few shallow hσ (root.trans short) hK enough
    players disjoint V χ) (le_trans (Nat.cast_le.2 ?_) hΛ)
  calc treeCost ℓ m h σ + fieldBits ℓ * (m * (ℓ * teamSize ℓ + 2))
      ≤ ℓ * m ^ h * factorCost ℓ + m * (ℓ * teamSize ℓ + 2) * (fieldBits ℓ * (ℓ ^ (C * h) * σ)) +
          fieldBits ℓ * (m * (ℓ * teamSize ℓ + 2)) * (ℓ ^ (C * h) * σ) :=
        Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ shallow))
          (Nat.mul_le_mul (by omega) (Nat.mul_le_mul_left _ root)))
          (Nat.le_mul_of_pos_right _ (Nat.mul_pos (Nat.pow_pos pos) hσ))
    _ = ℓ * factorCost ℓ * m ^ h + (ℓ * teamSize ℓ + 2) * (2 * fieldBits ℓ) * (m * ℓ ^ (C * h) * σ) := by ring
    _ ≤ ℓ ^ C * (m ^ h + m * ℓ ^ (C * h) * σ) := by
      rw [mul_add (ℓ ^ C)]
      exact Nat.add_le_add (Nat.mul_le_mul_right _ (by omega)) (Nat.mul_le_mul_right _ (by omega))

end SumsOfProducts
