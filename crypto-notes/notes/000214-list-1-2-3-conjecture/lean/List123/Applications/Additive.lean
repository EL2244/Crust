import List123.Applications.Conditions
import Shared.Algebra.Graphs.Basic

/-!
# Additive colorings (Corollary 6.3)

The condition for an edge involves the labels at both its ends. So the edges of any set `J` lie inside `N(J)`, and the bound
on the average degree is the count that the criterion asks for.
-/

open Finset

namespace List123

/-- **Corollary 6.3.** -/
theorem additive_colorings : AdditiveColorings := by
  classical
  intro K _ _ V _ G _ μ hμ L hL
  let _ : LinearOrder V := LinearOrder.lift' _ (Fintype.equivFin V).injective
  let A : Matrix (V × V) V K := .of fun p => G.adjMatrix K p.1 - G.adjMatrix K p.2
  have value (u v : V) (y : V → K) : A (u, v) ⬝ᵥ y = ∑ w ∈ G.neighborFinset u, y w - ∑ w ∈ G.neighborFinset v, y w := by
    rw [← G.adjMatrix_mulVec_apply, ← G.adjMatrix_mulVec_apply]
    exact sub_dotProduct _ _ _
  have count (J : Finset (V × V)) (hJ : ∀ p ∈ J, p.1 < p.2 ∧ G.Adj p.1 p.2) : 2 * #J ≤ ⌈μ⌉₊ * #(occurring A J) := by
    let inside := G.interedges (occurring A J) (occurring A J)
    have ends (p) (hp : p ∈ J) : p ∈ inside ∧ p.swap ∈ inside := by
      have adj := (hJ p hp).2
      have h₁ : p.1 ∈ occurring A J := mem_occurring.2 ⟨p, hp, by simp [A, adj.symm]⟩
      have h₂ : p.2 ∈ occurring A J := mem_occurring.2 ⟨p, hp, by simp [A, adj]⟩
      exact ⟨G.mem_interedges_iff.2 ⟨h₁, h₂, adj⟩, G.mem_interedges_iff.2 ⟨h₂, h₁, adj.symm⟩⟩
    calc 2 * #J = ∑ p ∈ J, ((if p ∈ inside then 1 else 0) + if p.swap ∈ inside then 1 else 0) := by
          simp +contextual [ends, mul_comm]
      _ ≤ ∑ p, if p ∈ inside then 1 else 0 := sum_add_swap_le (fun p hp => (hJ p hp).1) _
      _ = #inside := by simp
      _ ≤ ⌈μ⌉₊ * #(occurring A J) := by
          exact_mod_cast (hμ (occurring A J)).trans (mul_le_mul_of_nonneg_right (Nat.le_ceil μ) (Nat.cast_nonneg _))
  obtain ⟨y, hy, hne⟩ := exists_ne_of_two_mul_le A _ (fun _ => 0) hL count
  simp only [Prod.forall, value, sub_ne_zero] at hne
  exact ⟨y, hy, fun u v h => (lt_or_gt_of_ne h.ne).elim (fun lt => hne u v ⟨lt, h⟩) fun lt => (hne v u ⟨lt, h.symm⟩).symm⟩

theorem bounded_degree_lists : BoundedDegreeLists := by
  refine fun K _ _ V _ G _ Δ hΔ L hL => additive_colorings K V G Δ (fun U => ?_) L (by simpa using hL)
  norm_cast
  rw [G.card_interedges, mul_comm]
  refine sum_le_card_nsmul _ _ Δ fun u _ => le_trans ?_ (hΔ u)
  rw [← card_filter]
  exact card_le_card fun w hw => by simpa using (mem_filter.1 hw).2

end List123
