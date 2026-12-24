import MinRankToLPN.Factors.Tables
import MinRankToLPN.Garbling.Block.Duals
import MinRankToLPN.Garbling.Block.Contraction

/-!
# Cancelling the remainder

The first vector of a secret may have entries in the field `K`. A few linear conditions on it make the remainder vanish, and with it
all the noise on the slice `none` (Step 2 of Proposition 11.5).
-/

noncomputable section
namespace MinRankToLPN.Pads
open Complexity Module

variable {K I B S : Type} [Field K] [Algebra F2 K] [Fintype I] {g r copies v w : ℕ}

/-- The difference between a tensor and its products, at one position. -/
def defect (T : Table K g r I B S) (c : (Fin (g + 1) → B) × S) (i : Fin (g + 1) → I) : K :=
  T.tensor i c + ∑ ι, ∏ u, T.factor u ι (c.1 u) c.2 (i u)

omit [Algebra F2 K] in
theorem contract_defect {k : Type} [Field k] [Algebra k K] (y : Fin (g + 1) → I → k) (T : Table K g r I B S) (c) :
    contract y (defect T c) = contract y (T.tensor · c) + ∑ ι, ∏ u, ∑ i, y u i • T.factor u ι (c.1 u) c.2 i := by
  unfold defect
  rw [contract_add, contract_sum]
  exact congrArg _ (Finset.sum_congr rfl fun ι _ => contract_prod y fun u => T.factor u ι (c.1 u) c.2)

/-- The remainder is linear over `K` in the first vector. -/
theorem contract_defect_of_mem_span {T : Table K g r I B S} {V₀ : Set (I → F2)} {y : Fin g → I → F2} {c} {z y₀ : I → K}
    (h : ∀ y₀ ∈ V₀, T.remainder (Fin.cons y₀ y) c = ∑ i, y₀ i • z i)
    (mem : y₀ ∈ Submodule.span K ((fun y i => algebraMap F2 K (y i)) '' V₀)) : contract (secret y₀ y) (defect T c) = y₀ ⬝ᵥ z := by
  simp only [contract, Fin.prod_univ_succ, secret_zero, secret_succ, smul_eq_mul, dotProduct]
  induction mem using Submodule.span_induction with
  | mem _ mem =>
    obtain ⟨y₀, mem, rfl⟩ := mem
    simpa only [Table.remainder, defect, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, Algebra.smul_def, map_mul, map_prod]
      using h y₀ mem
  | zero => simp
  | add _ _ _ _ h h' => simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, h, h']
  | smul a _ _ h => simpa only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc] using congrArg (a * ·) h

/-- On a slightly smaller first subspace, the tensors contract to exactly their products, and to zero on the slice `none`. -/
theorem exists_exact [Fintype B] {T : Fin copies → Table K g r I B (Option S)} (share : ShareSecrets T v w) :
    ∃ (W₀ : Submodule K (I → K)) (W : Fin g → Submodule F2 (I → F2)),
      v ≤ finrank K W₀ + (w + copies * (r * Fintype.card B)) ∧ (∀ u, v ≤ finrank F2 (W u)) ∧
      ∀ y₀ ∈ W₀, ∀ y : Fin g → I → F2, (∀ u, y u ∈ W u) → ∀ j a ℓ, contract (secret y₀ y) ((T j).tensor · (a, ℓ)) =
        ℓ.elim 0 fun ℓ => ∑ ι, ∏ u, ∑ i, secret y₀ y u i • (T j).factor u ι (a u) (some ℓ) i := by
  obtain ⟨V₀, V, J, large₀, large, remainder⟩ := share
  let conditions : Fin w ⊕ Fin copies × Fin r × B → I → K := Sum.elim J fun p => (T p.1).factor 0 p.2.1 p.2.2 none
  let Z := Submodule.span K (Set.range conditions)
  let U := Submodule.span K ((fun y i => algebraMap F2 K (y i)) '' (V₀ : Set (I → F2)))
  refine ⟨U ⊓ Z.perp, V, ?_, large, fun y₀ mem₀ y mem j a ℓ => ?_⟩
  · have few : finrank K Z ≤ _ := finrank_range_le_card (R := K) conditions
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin] at few
    have : _ ≤ finrank K U := finrank_le_finrank_extension K V₀
    have := U.finrank_add_finrank_le_finrank_inf_add Z.perp
    have := Z.finrank_add_finrank_perp
    have : finrank K (I → K) = Fintype.card I := by simp
    omega
  have orthogonal := Submodule.mem_perp'.1 (Submodule.mem_inf.1 mem₀).2
  obtain ⟨z, memJ, eq⟩ := remainder j (a, ℓ) y mem
  have zero := (contract_defect_of_mem_span eq (Submodule.mem_inf.1 mem₀).1).trans
    (orthogonal z (Submodule.span_mono (by rintro _ ⟨i, rfl⟩; exact ⟨.inl i, rfl⟩) memJ))
  rw [contract_defect, ← ZModModule.sub_eq_add, sub_eq_zero] at zero
  rw [zero]
  cases ℓ with
  | some ℓ => rfl
  | none =>
    refine Finset.sum_eq_zero fun ι _ => Finset.prod_eq_zero (Finset.mem_univ 0) ?_
    rw [secret_zero]
    exact orthogonal _ (Submodule.subset_span ⟨.inr (j, ι, a 0), rfl⟩)

end MinRankToLPN.Pads
