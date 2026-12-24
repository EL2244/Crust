import Shared.Algebra.Polynomial.Lagrange

/-! # The low-degree extension of a seed (Section 6)

We use a polynomial in many variables only through its restrictions to the lines parallel to the axes, so that is how its
degree is defined. -/

noncomputable section
namespace WorstCaseLpn.Votes
open Finset Function Polynomial

variable {K : Type} [Field K] {ℓ r n : ℕ}

/-- `P` is a polynomial of degree less than `r` in each of its `ℓ` variables. -/
def LowDegree (r : ℕ) (P : (Fin ℓ → K) → K) : Prop := ∀ a i, ∃ f : degreeLT K r, ∀ t, P (update a i t) = f.1.eval t

/-- A polynomial of degree less than `r` is determined by its values at `r` points. -/
theorem eq_of_agree {f f' : degreeLT K r} {points : Finset K} (many : r ≤ #points)
    (agree : ∀ t ∈ points, f.1.eval t = f'.1.eval t) : f = f' :=
  Subtype.ext <| eq_of_degrees_lt_of_eval_finset_eq points (mem_degreeLT.1 (degreeLT_mono many f.2))
    (mem_degreeLT.1 (degreeLT_mono many f'.2)) agree

theorem lowDegree_sum_prod (c : Fin n → K) (f : Fin n → Fin ℓ → degreeLT K r) :
    LowDegree r fun a => ∑ p, c p * ∏ i, (f p i).1.eval (a i) := by
  refine fun a i => ⟨∑ p, (c p * ∏ j ∈ univ.erase i, (f p j).1.eval (a j)) • f p i, fun t => ?_⟩
  rw [Submodule.coe_sum, eval_finsetSum]
  refine sum_congr rfl fun p _ => ?_
  rw [Submodule.coe_smul, eval_smul, smul_eq_mul, mul_assoc, ← prod_erase_mul _ _ (mem_univ i), update_self]
  congr 2
  exact prod_congr rfl fun j other => by rw [update_of_ne (ne_of_mem_erase other)]

/-- Place the `n ≤ r ^ ℓ` positions on a grid with the side `r`. Then any values at the positions extend to a polynomial of low
degree. -/
theorem exists_extension [Fintype K] (side : r ≤ Fintype.card K) (room : n ≤ r ^ ℓ) :
    ∃ position : Fin n → Fin ℓ → K, ∀ values : Fin n → K, ∃ P, LowDegree r P ∧ ∀ p, P (position p) = values p := by
  obtain ⟨H⟩ : Nonempty (Fin r ↪ K) := Embedding.nonempty_of_card_le (by simpa using side)
  obtain ⟨digits⟩ : Nonempty (Fin n ↪ (Fin ℓ → Fin r)) := Embedding.nonempty_of_card_le (by simpa using room)
  have lagrange (d : Fin r) : ∃ f : degreeLT K r, ∀ d', f.1.eval (H d') = if d' = d then 1 else 0 := by
    obtain ⟨f, low, values⟩ := exists_mem_degreeLT_eval_eq (s := univ) H.injective.injOn (if · = d then 1 else 0)
    exact ⟨⟨f, by simpa using low⟩, fun d' => values d' (mem_univ d')⟩
  choose basis at_grid using lagrange
  refine ⟨fun p i => H (digits p i), fun values => ⟨_, lowDegree_sum_prod values fun p i => basis (digits p i), fun p => ?_⟩⟩
  simp [at_grid, prod_boole, ← funext_iff]

end WorstCaseLpn.Votes
