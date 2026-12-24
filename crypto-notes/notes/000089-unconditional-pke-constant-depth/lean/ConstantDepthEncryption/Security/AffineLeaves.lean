import ConstantDepthEncryption.Security.ProductLevel
import ConstantDepthEncryption.Security.SumLevel
import Shared.Algebra.MvPolynomial.Functions

/-!
# Hiding a product in a random tree (Lemma 7.1)

The value of the root is a product of `H ^ C` factors, where `H = h + 1`. We multiply them along a complete `H`-ary tree. A phase
starts with an affine function of the partial products on one layer of that tree, and ends with an affine function of those on
the layer below. Its sum levels shorten the sum to one product, and its product level removes that product.
-/

noncomputable section

namespace ConstantDepthEncryption

open Finset

variable {F V : Type} [Field F] {h : ℕ} (I : Fin (h + 1) ↪ F)

/-- The rules of a tree of `C` phases, from the root down. Each phase has one more sum level than the one before it. -/
def phases : ℕ → List (Rule F)
  | 0 => []
  | C + 1 => phases C ++ (List.replicate C (sumRule I) ++ [productRule F h])

theorem length_phases_le (C : ℕ) : (phases I C).length ≤ C ^ 2 := by
  induction C with
  | zero => rfl
  | succ C ih => simp only [phases, List.length_append, List.length_replicate, List.length_singleton, add_sq]; omega

theorem length_le_of_mem_phases {C : ℕ} {r : Rule F} (mem : r ∈ phases I C) : r.length ≤ (h + 1) ^ 2 := by
  induction C with
  | zero => cases mem
  | succ C ih =>
    simp only [phases, List.mem_append, List.mem_replicate, List.mem_singleton] at mem
    rcases mem with mem | ⟨-, rfl⟩ | rfl
    exacts [ih mem, le_rfl, (Fintype.card_subtype_le _).trans (by simp [sq])]

variable [Fintype F] {W : Submodule F (V → F)}

/-- One phase turns a sum of products of functions from `W` into functions from `W`. -/
theorem one_phase (one : 1 ∈ W) {r : ℕ} {a : V → F} (ha : a ∈ sumsOfProducts (h + 1) W r) :
    Reduces (List.replicate r (sumRule I) ++ [productRule F h]) a W := by
  induction r generalizing a with
  | zero => exact product_level one ha
  | succ r ih => exact (sum_level I ha).append fun _ => ih

/-- All the phases turn a product of `H ^ C` functions from `W` into functions from `W`. -/
theorem all_phases (one : 1 ∈ W) {C : ℕ} {t : (Fin C → Fin (h + 1)) → V → F} (factors : ∀ i, t i ∈ W) :
    Reduces (phases I C) (∏ i, t i) W := by
  induction C generalizing W with
  | zero => simpa [phases, Reduces] using factors _
  | succ C ih =>
    let partialProduct j := ∏ y, t (Fin.cons y j)
    have regroup : ∏ i, t i = ∏ j, partialProduct j := by
      rw [← (Fin.consEquiv fun _ => Fin (h + 1)).prod_comp, Fintype.prod_prod_type_right]
      rfl
    have upper := ih (W := .span F (Set.range fun j : Option _ => j.elim 1 partialProduct)) (Submodule.subset_span ⟨none, rfl⟩)
      (t := partialProduct) fun j => Submodule.subset_span ⟨some j, rfl⟩
    refine (regroup ▸ upper).append fun a affine => one_phase I one ?_
    obtain ⟨γ, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun F).1 affine
    -- The coefficient of a partial product goes into its first factor.
    refine ⟨γ none, fun j y => (if y = 0 then γ (some j) else 1) • t (Fin.cons y j),
      fun j y => W.smul_mem _ (factors _), fun v => ?_⟩
    simp only [Pi.smul_apply, smul_eq_mul, prod_mul_distrib]
    simp [partialProduct]

/-- **Lemma 7.1.** For every string `v` the prover makes a perfectly random key tree with `ω ^ |v|` at the root. Yet for fixed
coins, the value of each leaf is an affine function of `v`. -/
theorem affine_leaves {C : ℕ} {L : List (Level F)} (rules : L.map Level.toRule = phases I C) (ω : F) :
    ∃ prover : Law (((Fin C → Fin (h + 1)) → Bool) → KeyTree L), (∀ v, prover.map (· v) = unif (KeyTree L)) ∧
      ∀ T ∈ prover.support, ∀ w, HasCubeDegreeLE (fun v => leaves L (ω ^ #{i | v i}) (T v) w) 1 := by
  have := all_phases I (W := lowDegreeIn cubePoint 1) (HasDegreeLEIn.const 1)
    fun i : Fin C → _ => hasCubeDegreeLE_comp_apply (fun b => if b then ω else 1) i
  refine Reduces.exists_tree (simple := {f | HasCubeDegreeLE f 1}) L ?_
  simp only [Finset.prod_fn, ← prod_filter, prod_const] at this
  rwa [rules]

end ConstantDepthEncryption
