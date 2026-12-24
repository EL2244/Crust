import Shared.Algebra.Hamming
import Shared.Complexity.LinearSize.Spielman
import Shared.Probability.Fourier.Binary

/-! # Small-bias sets of linear size

This is the construction of Alon, Bruck, Naor, Naor and Roth. Put the columns of the generator matrix of a good code on the
vertices of an expander. Pick a vertex, and add up a random subset of the columns next to it. -/

noncomputable section

open Finset Matrix Complexity

namespace SmallBias

section

variable {ι V D : Type*} [Fintype ι] [Fintype V] [Fintype D]

/-- The sum of the columns of `G` at those neighbours of the vertex `z.1` that `z.2` selects. -/
def amplify (G : Matrix ι V (ZMod 2)) (π : D → Equiv.Perm V) (z : V × (D → ZMod 2)) : ι → ZMod 2 :=
  fun i => ∑ j, G i (π j z.1) * z.2 j

/-- A code of relative distance `δ` and an expander with bound `ε` give bias at most `ε² / δ`. -/
theorem smallBias_amplify [Nonempty V] [Nonempty D] {G : Matrix ι V (ZMod 2)} {π : D → Equiv.Perm V} {δ ε : ℝ} (hδ : 0 < δ)
    (hG : ∀ x, x ≠ 0 → δ * Fintype.card V ≤ hammingNorm (x ᵥ* G)) (hπ : IsExpandingFamily π ε) :
    (law (amplify G π)).SmallBias (ε ^ 2 / δ) := by
  classical
  intro x hx
  have test (v : V) (z : D → ZMod 2) : x ⬝ᵥ amplify G π (v, z) = (fun j => (x ᵥ* G) (π j v)) ⬝ᵥ z :=
    dotProduct_mulVec x (of fun i j => G i (π j v)) z
  -- The test is unbiased unless the codeword vanishes on all the neighbours of the vertex.
  have bias : (law (amplify G π)).bias x = (unif V).pr fun v => ∀ j, (x ᵥ* G) (π j v) = 0 := by
    rw [Law.bias, ex_law, ex_unif_pair, Law.pr_eq]
    refine Law.ex_congr _ fun v => ?_
    simp only [test, Cube.ex_bitSign_dotProduct, funext_iff, Pi.zero_apply]
  have few : (#{v | ∀ j, (x ᵥ* G) (π j v) = 0} : ℝ) * hammingNorm (x ᵥ* G) ≤ (ε * Fintype.card V) ^ 2 := not_lt.1 fun h => by
    obtain ⟨j, v, hv, hj⟩ := hπ.exists_edge (S := {v | ∀ j, (x ᵥ* G) (π j v) = 0}) (T := {v | (x ᵥ* G) v ≠ 0}) h
    exact (mem_filter.1 hj).2 ((mem_filter.1 hv).2 j)
  have hV : (0 : ℝ) < Fintype.card V := Nat.cast_pos.2 Fintype.card_pos
  have := (mul_le_mul_of_nonneg_left (hG x hx) (Nat.cast_nonneg _)).trans few
  rw [bias, abs_of_nonneg (Law.pr_nonneg _ _), pr_unif, div_le_div_iff₀ hV hδ]
  exact le_of_mul_le_mul_right (by linarith) hV

end

/-- For each `ε > 0`, an `ε`-biased multiset of `O(n)` words of length `n` is written down in polynomial time. -/
theorem exists_ptime_linear {ε : ℝ} (hε : 0 < ε) :
    ∃ c d : ℕ, ∀ ⦃α : Type⦄ ⦃e : α → Complexity.Tree⦄ ⦃n : α → ℕ⦄, PTime e n →
      ∃ s : ∀ a, Fin (c * (n a + 1) + 1) × (Fin d → ZMod 2) → Fin (n a) → ZMod 2, PTime e s ∧ ∀ a, (law (s a)).SmallBias ε := by
  obtain ⟨c, -, code⟩ := exists_linearSize_code
  have hδ : (0 : ℝ) < 1 / (c + 1) := by positivity
  obtain ⟨d, hd, graph⟩ := exists_ptime_isExpandingFamily (Real.sqrt_pos.2 (mul_pos hε hδ))
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  refine ⟨c, d, fun α e n hn => ?_⟩
  have hk : PTime e fun a => c * (n a + 1) + 1 := by ptime
  obtain ⟨G, -, circuit, far⟩ := code hn (d := fun a => n a + 1) (by ptime) hk fun a => ⟨Nat.succ_pos _, Nat.le_succ _, Nat.le_succ _⟩
  obtain ⟨π, hπ, expands⟩ := graph (e := e) (V := fun a => Fin (c * (n a + 1) + 1)) (by ptime)
  refine ⟨fun a => amplify (G a) (π a), ?_, fun a => ?_⟩
  · have product := circuit.ptime (by ptime) (by ptime)
    have basis : PTime (Complexity.ext e fun a => Fin (c * (n a + 1) + 1))
        fun p (w : Fin (c * (n p.1 + 1) + 1)) => if w = p.2 then (1 : ZMod 2) else 0 := by ptime
    have columns : PTime e fun a (v : Fin (c * (n a + 1) + 1)) => G a *ᵥ fun w => if w = v then 1 else 0 :=
      .lam (by ptime) (product.pull (fun p : Σ a, Fin (c * (n a + 1) + 1) => ⟨p.1, fun w => if w = p.2 then 1 else 0⟩)
        (ptree_ext.node basis))
    obtain ⟨col, hcol, same⟩ : ∃ col : ∀ a, Fin (c * (n a + 1) + 1) → Fin (n a) → ZMod 2, PTime e col ∧ ∀ a v i, col a v i = G a i v :=
      ⟨_, columns, fun a v i => by simp [mulVec, dotProduct]⟩
    obtain ⟨next, hnext, same'⟩ : ∃ next : ∀ a, Fin d → Fin (c * (n a + 1) + 1) → Fin (c * (n a + 1) + 1),
        PTime e next ∧ ∀ a j v, next a j v = π a j v := ⟨_, hπ, fun _ _ _ => rfl⟩
    exact PTime.congr (f := fun a (z : Fin (c * (n a + 1) + 1) × (Fin d → ZMod 2)) i => ∑ j, col a (next a j z.1) i * z.2 j)
      (by ptime) fun a => by simp only [same, same']; rfl
  · have := smallBias_amplify (G := G a) hδ (fun x hx => le_trans ?_ (Nat.cast_le.2 (far a x hx))) (expands a)
    · rwa [Real.sq_sqrt (mul_pos hε hδ).le, mul_div_cancel_right₀ _ hδ.ne'] at this
    · rw [Fintype.card_fin, one_div, inv_mul_le_iff₀ (by positivity)]
      push_cast
      linarith [Nat.cast_nonneg (α := ℝ) (n a)]

end SmallBias
