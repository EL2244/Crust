import MinimumBisection.Graphs.Cliques

/-!
# There is no ideal gadget (Section 2)

An ideal gadget would cost more whenever its equation is violated than whenever it holds. Because cut sizes are submodular,
no equation in three or more variables has one. This explains why the reduction has to count pairs, and it is not used in
the proofs.
-/

noncomputable section

namespace MinimumBisection.WeightedGraph

open Finset

/-- Cut sizes are submodular. For bits, `s * t` is AND and `s + t + s * t` is OR. -/
theorem cut_submodular {C : Type} [Fintype C] (W : WeightedGraph C) (s t : C → ZMod 2) :
    W.cut (s * t) + W.cut (s + t + s * t) ≤ W.cut s + W.cut t := by
  have edge : ∀ a b c d : ZMod 2, (if a * b ≠ c * d then 1 else 0) + (if a + b + a * b ≠ c + d + c * d then 1 else 0) ≤
      (if a ≠ c then 1 else 0) + if b ≠ d then 1 else 0 := by decide
  simp only [cut, ← sum_add_distrib]
  refine sum_le_sum fun c _ => sum_le_sum fun d _ => ?_
  simpa only [add_mul, boole_mul, Pi.add_apply, Pi.mul_apply] using
    Nat.mul_le_mul_right (W.edges c d) (edge (s c) (t c) (s d) (t d))

variable {n : ℕ} {X : Type} [Fintype X] (W : WeightedGraph (Fin n ⊕ ZMod 2 ⊕ X))

/-- A gadget has `n` variables, two anchors and any auxiliary vertices, joined in any way. Its cost under an assignment is
the number of its edges that are cut when the auxiliary vertices are placed as well as possible. -/
def cost (A : Fin n → ZMod 2) : ℕ := ⨅ B : X → ZMod 2, W.cut (Sum.elim A (Sum.elim id B))

theorem cost_submodular (A A' : Fin n → ZMod 2) : W.cost (A * A') + W.cost (A + A' + A * A') ≤ W.cost A + W.cost A' := by
  have best (A) : ∃ B, W.cut (Sum.elim A (Sum.elim id B)) = W.cost A := ciInf_mem _
  obtain ⟨B, hB⟩ := best A
  obtain ⟨B', hB'⟩ := best A'
  have anchors : ∀ b : ZMod 2, b = b * b ∧ b = b + b + b * b := by decide
  rw [← hB, ← hB']
  refine (add_le_add (ciInf_le_of_le' (B * B') ?_) (ciInf_le_of_le' (B + B' + B * B') ?_)).trans (W.cut_submodular _ _)
  all_goals refine (congrArg W.cut (funext ?_)).le; rintro (u | b | x)
  exacts [rfl, (anchors b).1, rfl, rfl, (anchors b).2, rfl]

/-- **No gadget is ideal.** Some assignment that violates the equation costs no more than one that satisfies it. -/
theorem not_ideal (three : 3 ≤ n) (a : ZMod 2) :
    ∃ good bad : Fin n → ZMod 2, ∑ i, good i = a ∧ ∑ i, bad i ≠ a ∧ W.cost bad ≤ W.cost good := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' three
  -- Two solutions whose AND and OR both violate the equation.
  obtain ⟨A, A', hA, hA', hAnd, hOr⟩ : ∃ A A' : Fin (n + 3) → ZMod 2,
      ∑ i, A i = a ∧ ∑ i, A' i = a ∧ ∑ i, (A * A') i ≠ a ∧ ∑ i, (A + A' + A * A') i ≠ a := by
    refine ⟨Fin.cons 1 (Fin.cons 0 (Fin.cons (a + 1) 0)), Fin.cons 0 (Fin.cons 1 (Fin.cons (a + 1) 0)), ?_⟩
    obtain rfl | rfl := Complexity.F2.eq_zero_or_one a <;> simp +decide [Fin.sum_univ_succ]
  by_contra! ideal
  linarith [ideal A _ hA hAnd, ideal A' _ hA' hOr, W.cost_submodular A A']

end MinimumBisection.WeightedGraph
