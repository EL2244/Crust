import PlantedXor.FreshNoise.TopUp.Frames

/-!
# The triple (Steps 4 and 5 of Lemma 15.1)

Decompose a uniform family and put it into uniform frames. The error of each member becomes noise whose inner dimension is
its rank. Then add generators whose combination is the noise that is missing.
-/

noncomputable section
namespace PlantedXor.TopUp
open Complexity Cryptography Finset

variable {J X K K' : Type} [Fintype J] [Fintype X] [Fintype K] {n : ℕ}

/-- The generators `Γ` of the decomposition in their frames, followed by the generators `Δ` of the missing noise. -/
def bothLists (O : J → Frame n X) (Γ : K → J → Matrix X X F2) (Δ : J → K' → Square n) : K ⊕ K' → J → Square n :=
  fun k j => Sum.elim (fun k => (O j).1 * Γ k j * (O j).2) (fun k => Δ j k) k

/-- The triple `(Γ, U, key)`. Here `decompose` is the masking procedure, and `topUp` is given the ranks of the errors. -/
def triple (decompose : (J → Matrix X X F2) → Law ((K → J → Matrix X X F2) × (K → F2)))
    (topUp : (J → ℕ) → Law ((J → K' → Square n) × (K' → F2))) :
    Law ((K ⊕ K' → J → Square n) × (J → Square n) × (K ⊕ K' → F2)) :=
  (unif (J → Frame n X)).bind fun O => (unif (J → Matrix X X F2)).bind fun U => (decompose U).bind fun y =>
    (topUp fun j => (U j - ∑ k, y.2 k • y.1 k j).rank).map fun x =>
      (bothLists O y.1 x.1, fun j => (O j).1 * U j * (O j).2, fun k => Sum.elim y.2 x.2 k)

/-- The generators of the triple, when both lists are drawn by themselves. -/
def simulatedLists (Γ : Law (K → J → Matrix X X F2)) (Δ : Law (J → K' → Square n)) : Law (K ⊕ K' → J → Square n) :=
  (unif (J → Frame n X)).bind fun O => Γ.bind fun Γ => Δ.map fun Δ => bothLists O Γ Δ

/-- **The error of the triple is noise of the fixed inner dimension `r`.** -/
theorem triple_error [DecidableEq X] [Fintype K'] {W r : ℕ}
    {decompose : (J → Matrix X X F2) → Law ((K → J → Matrix X X F2) × (K → F2))}
    {topUp : (J → ℕ) → Law ((J → K' → Square n) × (K' → F2))}
    (low : ∀ U, ∀ y ∈ (decompose U).support, ∀ j, (U j - ∑ k, y.2 k • y.1 k j).rank ≤ W) (le : W ≤ r)
    (missing : ∀ ranks : J → ℕ, (∀ j, ranks j ≤ W) →
      ((topUp ranks).map fun x j => ∑ k, x.2 k • x.1 j k) = Law.pi fun j => noise n (r - ranks j)) :
    ((triple decompose topUp).map fun x j => x.2.1 j - ∑ k, x.2.2 k • x.1 k j) = (noise n r).iid J := by
  simp only [triple, Law.bind_map, Law.map_map]
  -- Fix the family and its decomposition.
  rw [Law.bind_comm]
  refine (Law.bind_congr _ fun U => ?_).trans (Law.bind_const _ _)
  rw [Law.bind_comm]
  refine (Law.bind_congr_support _ fun y mem => ?_).trans (Law.bind_const _ _)
  have sum := framed_add_noise (n := n) (fun j => U j - ∑ k, y.2 k • y.1 k j) fun j => r - (U j - ∑ k, y.2 k • y.1 k j).rank
  simp only [Nat.add_sub_cancel' ((low U y mem _).trans le), ← missing _ (low U y mem), Law.map_map] at sum
  refine Eq.trans (Law.bind_congr _ fun O => Law.map_congr _ fun x => funext fun j => ?_) sum
  simp only [bothLists, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_sum,
    Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul, ← sub_sub]
  exact ZModModule.sub_eq_add _ _

end PlantedXor.TopUp
