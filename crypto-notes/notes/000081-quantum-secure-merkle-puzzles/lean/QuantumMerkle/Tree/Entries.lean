import QuantumMerkle.Tree.Halves
import Shared.Probability.RandomLinear

/-! # Redrawing one function of an entry

The lists up to height `h` depend only on the functions `f₀, …, f_{h-1}` of the entries, and the labels at height `h` are
made from `f_h`. Where the paper conditions on the lower functions, we draw `f_h` afresh. That changes neither the law of
the entry nor those lists, and it makes the labels uniform and pairwise independent. -/

noncomputable section
namespace QuantumMerkle.Setup
open Finset
variable {ℓ h : ℕ} (S : Setup ℓ)

/-- The coefficients of an affine function of a tuple. -/
abbrev Affine (h : ℕ) : Type := S.Label × (Fin (2 ^ h) → S.Label)

/-- The value of an affine function. -/
def eval (f : S.Affine h) (z : S.Tuple h) : S.Label := f.1 + ∑ j, f.2 j * z j

/-- A value of a uniform affine function is uniform. -/
theorem law_eval_add (z : S.Tuple h) (c : S.Label) : (law fun f : S.Affine h => S.eval f z + c) = unif S.Label := by
  simp only [law_prod', eval, add_assoc, law_add_right, Law.bind_const]

/-- So is the difference of its values at two tuples. -/
theorem law_eval_sub {z z' : S.Tuple h} (ne : z ≠ z') :
    (law fun f : S.Affine h => S.eval f z - S.eval f z') = unif S.Label := by
  rw [← law_dotProduct_left (sub_ne_zero.2 ne), ← law_snd (Ξ := S.Label) fun w => w ⬝ᵥ (z - z')]
  exact law_congr fun f => by simp [eval, dotProduct, mul_sub]

/-- The entry `σ` with its function `f_h` replaced by `f`. -/
def redraw (lt : h < depth ℓ) (σ : Entry ℓ) (f : S.Affine h) : Entry ℓ :=
  S.coefficients.symm (Function.update (S.coefficients σ) ⟨h, lt⟩ f)

theorem ex_redraw (lt : h < depth ℓ) (φ : Entry ℓ → ℝ) :
    (unif (Entry ℓ)).ex φ = (unif (Entry ℓ)).ex fun σ => (unif (S.Affine h)).ex fun f => φ (S.redraw lt σ f) := by
  rw [← ex_unif_equiv S.coefficients.symm, ← ex_unif_equiv S.coefficients.symm, unif_pi, Law.ex_pi_update _ ⟨h, lt⟩]
  simp only [redraw, Equiv.apply_symm_apply]

theorem affine_redraw (lt : h < depth ℓ) (σ : Entry ℓ) (f : S.Affine h) (z : S.Tuple h) :
    S.affine (S.redraw lt σ f) z = S.eval f z := by
  simp [affine, redraw, eval, lt]

/-- Two entries have the same functions `f₀, …, f_{h-1}`. -/
def AgreeBelow (h : ℕ) (σ σ' : Entry ℓ) : Prop := ∀ i < h, ∀ z : S.Tuple i, S.affine σ z = S.affine σ' z

theorem agreeBelow_redraw (lt : h < depth ℓ) (σ : Entry ℓ) (f : S.Affine h) : S.AgreeBelow h (S.redraw lt σ f) σ :=
  fun i lower z => by simp [affine, redraw, lower.ne]

/-- A list at height `h` depends only on the functions `f₀, …, f_{h-1}`. -/
theorem list_congr {F F' : S.Table h} (s : Targets S.Label h) (agree : ∀ p, S.AgreeBelow h (F p) (F' p)) :
    S.list F s = S.list F' s := by
  induction s with
  | leaf => rw [list_leaf, list_leaf]
  | @node h a child ih =>
    have lists (side) : S.list (S.below side F) (child side) = S.list (S.below side F') (child side) :=
      ih side fun p i lower => agree _ i (by omega)
    have labels (z side) : S.halfLabel F z side = S.halfLabel F' z side := by
      simp only [halfLabel, label, restrict, below, agree _ h h.lt_succ_self]
    ext z
    simp only [mem_list_node, lists, labels]

theorem list_update_redraw (lt : h < depth ℓ) (F : S.Table h) (p : S.Position h) (σ : Entry ℓ) (f : S.Affine h)
    (s : Targets S.Label h) : S.list (Function.update F p (S.redraw lt σ f)) s = S.list (Function.update F p σ) s :=
  S.list_congr s fun q => by
    simp only [Function.update_apply]
    split_ifs
    exacts [S.agreeBelow_redraw lt σ f, fun _ _ _ => rfl]

/-- What the entries at the leaves other than `j` contribute to a label. -/
def labelWithout (F : S.Table h) (j : Fin (2 ^ h)) (z : S.Tuple h) : S.Label := ∑ i ∈ univ.erase j, S.affine (F (i, z i)) z

/-- The label of a tuple that contains the entry `σ` is `f_h(z)` plus a term that does not depend on `σ`. -/
theorem label_update (F : S.Table h) (j : Fin (2 ^ h)) (z : S.Tuple h) (σ : Entry ℓ) :
    S.label (S.restrict (Function.update F (j, z j) σ) z) = S.affine σ z + S.labelWithout F j z := by
  rw [label, ← add_sum_erase _ _ (mem_univ j)]
  exact congrArg₂ _ (by simp [restrict]) (sum_congr rfl fun i mem => by simp [restrict, ne_of_mem_erase mem])

end QuantumMerkle.Setup
