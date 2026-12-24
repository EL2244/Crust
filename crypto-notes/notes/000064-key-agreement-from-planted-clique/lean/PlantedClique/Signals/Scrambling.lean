import CliqueToHypergraph.Signs.Basic
import Shared.Probability.Birthday

/-!
# Scrambling the arrays of a sum of products

The signed counts of Part II and the contractions of Part III are sums of the same kind. There is an array for each `e`,
its leg `d` is attached to the index `node e d`, and the sum is over all placements of the indices on `m` points. In a
signed count the indices are the nodes of the pattern, and each edge has an array with two legs.

To scramble the arrays, relabel the points of each index, and multiply by random signs that cancel around each index.
This keeps the sum, and on average it keeps nothing else that is linear in every array.
-/

noncomputable section

namespace PlantedClique

open CliqueToHypergraph Finset

variable {U E D : Type} [Fintype U] [Fintype E] [Fintype D] [DecidableEq U] {m : ℕ} (node : E → D → U)

/-- The sum, over all choices of one point for each index, of the product of the entries that they select. -/
def placementSum (z : E → (D → Fin m) → ℝ) : ℝ := ∑ i : U → Fin m, ∏ e, z e fun d => i (node e d)

/-- The coins for scrambling: a permutation for each index, and a sign for each pair of legs and each point. -/
abbrev Scrambler (U E D : Type) (m : ℕ) := (U → Equiv.Perm (Fin m)) × ((E × D) × (E × D) → Fin m → Bool)

/-- The sign of the point `i` on the leg `l`: the product of the coins that `l` shares with the legs of its own index.
So the signs of a point have the product 1 around the index. -/
def legSign (σ : (E × D) × (E × D) → Fin m → Bool) (l : E × D) (i : Fin m) : ℝ :=
  ∏ l' : E × D with node l'.1 l'.2 = node l.1 l.2, sgn (σ (l, l') i) * sgn (σ (l', l) i)

/-- The arrays `z`, with their points relabeled and multiplied by their signs. -/
def scramble (ω : Scrambler U E D m) (z : E → (D → Fin m) → ℝ) (e : E) (c : D → Fin m) : ℝ :=
  (∏ d, legSign node ω.2 (e, d) (c d)) * z e fun d => ω.1 (node e d) (c d)

section

omit [Fintype U]

@[simp] theorem abs_legSign (σ : (E × D) × (E × D) → Fin m → Bool) (l : E × D) (i : Fin m) :
    |legSign node σ l i| = 1 := by
  simp [legSign, abs_prod, abs_mul]

/-- Choose a point on each leg and multiply their signs. Each pair of legs at one index gives two factors. -/
theorem prod_legSign (σ : (E × D) × (E × D) → Fin m → Bool) (c : E → D → Fin m) :
    ∏ e, ∏ d, legSign node σ (e, d) (c e d) = ∏ p : (E × D) × (E × D) with node p.2.1 p.2.2 = node p.1.1 p.1.2,
      sgn (σ p (c p.1.1 p.1.2)) * sgn (σ p (c p.2.1 p.2.2)) := by
  rw [← Fintype.prod_prod_type fun l : E × D => legSign node σ l (c l.1 l.2)]
  simp only [legSign, prod_mul_distrib]
  simp only [prod_filter, Fintype.prod_prod_type (α₁ := E × D)]
  exact congrArg _ (prod_comm.trans (by simp only [eq_comm]))

/-- The product has mean 0, unless all legs of each index have chosen the same point. -/
theorem ex_prod_legSign (c : E → D → Fin m) {e e' : E} {d d' : D} (joined : node e' d' = node e d)
    (differ : c e d ≠ c e' d') :
    ((unif ((E × D) × (E × D) → Fin m → Bool)).ex fun σ => ∏ e, ∏ d, legSign node σ (e, d) (c e d)) = 0 := by
  simp only [prod_legSign]
  rw [unif_fun, Law.ex_pi_prod_finset (fun _ => unif (Fin m → Bool)) _
    fun (p : (E × D) × (E × D)) σ => sgn (σ (c p.1.1 p.1.2)) * sgn (σ (c p.2.1 p.2.2))]
  refine prod_eq_zero (i := ((e, d), (e', d'))) (mem_filter.2 ⟨mem_univ _, joined⟩) ?_
  have independent := Law.ex_pi_prod_finset (fun _ : Fin m => unif Bool) {c e d, c e' d'} fun _ => sgn
  simpa [unif_fun (Fin m), prod_pair differ, ex_unif_bool] using independent

/-- The signs cancel in each term of the sum. -/
theorem prod_scramble (ω : Scrambler U E D m) (z : E → (D → Fin m) → ℝ) (i : U → Fin m) :
    (∏ e, scramble node ω z e fun d => i (node e d)) = ∏ e, z e fun d => ω.1 (node e d) (i (node e d)) := by
  simp only [scramble, prod_mul_distrib (f := fun e => ∏ d, legSign node ω.2 (e, d) (i (node e d))),
    prod_legSign node ω.2 fun e d => i (node e d)]
  rw [prod_eq_one fun p joined => by rw [(mem_filter.1 joined).2, sgn_mul_self], one_mul]

end

/-- Scrambling keeps the sum. -/
theorem placementSum_scramble (ω : Scrambler U E D m) (z : E → (D → Fin m) → ℝ) :
    placementSum node (scramble node ω z) = placementSum node z :=
  Fintype.sum_equiv (Equiv.piCongrRight ω.1) _ _ (prod_scramble node ω z)

/-- Uniform permutations send each placement to a uniform one. -/
theorem ex_permute_placement (i : U → Fin m) (f : (U → Fin m) → ℝ) :
    ((unif (U → Equiv.Perm (Fin m))).ex fun π => f fun u => π u (i u)) = (∑ j, f j) / m ^ Fintype.card U := by
  have mass (u : U) (j : Fin m) : (law fun π : Equiv.Perm (Fin m) => π (i u)).mass j = 1 / m := by
    have : Nonempty (Fin m) := ⟨j⟩
    rw [law_perm_apply, mass_unif, Fintype.card_fin]
  rw [← ex_law (fun (π : U → Equiv.Perm (Fin m)) u => π u (i u)),
    law_pi_eq_pi fun u (π : Equiv.Perm (Fin m)) => π (i u), Law.ex_eq_sum_mass, sum_div]
  simp [Law.mass_pi, mass, div_eq_inv_mul]

/-- On average, scrambled arrays meet other arrays only through the two sums. -/
theorem ex_prod_scramble [DecidableEq D] (attached : ∀ u, ∃ e d, node e d = u) (z y : E → (D → Fin m) → ℝ) :
    ((unif (Scrambler U E D m)).ex fun ω => ∏ e, scramble node ω z e ⬝ᵥ y e)
      = placementSum node z * placementSum node y / m ^ Fintype.card U := by
  classical
  -- Expand the product as a sum over the choices of one cell in each array.
  simp only [dotProduct, prod_univ_sum, Fintype.piFinset_univ, prod_mul_distrib, Law.ex_sum, Law.ex_mul_const]
  rw [mul_div_right_comm, placementSum.eq_1 node y, mul_sum]
  choose array leg attached using attached
  refine (Fintype.sum_of_injective (fun (i : U → Fin m) e d => i (node e d)) ?_ _ _ ?_ fun i => ?_).symm
  · exact fun i j same => funext fun u => by simpa only [attached] using congrFun₂ same (array u) (leg u)
  -- If a choice does not come from a placement, its signs have the mean 0.
  · intro c other
    obtain ⟨e, d, differ⟩ : ∃ e d, c e d ≠ c (array (node e d)) (leg (node e d)) := by
      by_contra! same
      exact other ⟨fun u => c (array u) (leg u), (funext₂ same).symm⟩
    simp only [scramble, prod_mul_distrib, ex_unif_pair, Law.ex_mul_const, ex_prod_legSign node c (attached _) differ,
      zero_mul, Law.ex_const]
  -- If it does, they cancel, and the permutations make the placement uniform.
  · simp only [prod_scramble, ex_unif_pair, Law.ex_const]
    rw [ex_permute_placement i fun j => ∏ e, z e fun d => j (node e d), placementSum]

end PlantedClique
