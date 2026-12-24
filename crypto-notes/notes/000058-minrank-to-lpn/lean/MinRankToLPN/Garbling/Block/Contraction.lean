import MinRankToLPN.Conventions

/-! # The contraction of a tensor with one vector for each mode -/

noncomputable section
namespace MinRankToLPN.Pads
open Complexity

variable {k I V : Type} [Field k] [Fintype I] [AddCommGroup V] [Module k V] {n g : ℕ}

/-- The contraction of each mode `u` of a tensor with the vector `y u`. -/
def contract (y : Fin n → I → k) (T : (Fin n → I) → V) : V := ∑ i : Fin n → I, (∏ u, y u (i u)) • T i

theorem contract_add (y : Fin n → I → k) (T T' : (Fin n → I) → V) :
    (contract y fun i => T i + T' i) = contract y T + contract y T' := by
  simp only [contract, smul_add, Finset.sum_add_distrib]

theorem contract_sum {ι : Type} [Fintype ι] (y : Fin n → I → k) (T : ι → (Fin n → I) → V) :
    (contract y fun i => ∑ j, T j i) = ∑ j, contract y (T j) := by
  simp only [contract, Finset.smul_sum]
  exact Finset.sum_comm

theorem contract_smul [Module F2 V] (y : Fin n → I → k) (b : F2) (T : (Fin n → I) → V) :
    (contract y fun i => b • T i) = b • contract y T := by
  rcases F2.eq_zero_or_one b with rfl | rfl <;> simp [contract]

theorem contract_apply {X : Type} (y : Fin n → I → k) (T : (Fin n → I) → X → V) (x : X) :
    contract y T x = contract y fun i => T i x := by
  simp only [contract, Finset.sum_apply, Pi.smul_apply]

/-- A product is contracted factor by factor. -/
theorem contract_prod {R : Type} [CommRing R] [Algebra k R] (y : Fin n → I → k) (f : Fin n → I → R) :
    (contract y fun i => ∏ u, f u (i u)) = ∏ u, ∑ i, y u i • f u i := by
  simp only [contract, Fintype.prod_sum, Algebra.smul_def, map_prod, Finset.prod_mul_distrib]

variable [Algebra F2 k]

/-- A secret: one vector over the field `k`, for the first mode, and binary vectors for the others. -/
def secret (y₀ : I → k) (y : Fin g → I → F2) : Fin (g + 1) → I → k := Fin.cons y₀ fun u i => algebraMap F2 k (y u i)

omit [Fintype I] in
@[simp] theorem secret_zero (y₀ : I → k) (y : Fin g → I → F2) : secret y₀ y 0 = y₀ := Fin.cons_zero ..

omit [Fintype I] in
@[simp] theorem secret_succ (y₀ : I → k) (y : Fin g → I → F2) (u : Fin g) :
    secret y₀ y u.succ = fun i => algebraMap F2 k (y u i) := Fin.cons_succ ..

end MinRankToLPN.Pads
