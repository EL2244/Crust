import QuantumSponge.Worlds.Purification

/-! # Running a distinguisher against a party -/

noncomputable section
namespace QuantumSponge
open Matrix Finset Shared.Quantum
open scoped Kronecker
variable {K K' I Q Kind W : Type} {R : Kind → Type} [Fintype Q] [∀ κ, Fintype (R κ)]

theorem onMemory_eq [Fintype W] [DecidableEq W] {M M' : Type} [Fintype M] (J : Matrix M' M ℂ) (ψ : Ket (W × M)) :
    onMemory J ψ = (1 : Op W) ⊗ₖ J *ᵥ ψ := funext fun x => (one_kronecker_mulVec J ψ x).symm

namespace Distinguisher
variable {S : Party K Q} {k : K} {O : ∀ κ, Op (R κ)}

theorem probFrom_nonneg (b : Bool) [Fintype W] (D : Distinguisher Q R W) : ∀ t ψ, 0 ≤ D.probFrom S k O b t ψ := by
  induction D with
  | output b' => exact fun t ψ => ite_nonneg (normSq_nonneg ψ) le_rfl
  | measure M _ next ih => exact fun t ψ => sum_nonneg fun i _ => ih i _ _
  | call next ih => exact fun t ψ => ih _ _
  | hash κ next ih => exact fun t ψ => ih _ _

theorem probFrom_true_add_false [DecidableEq Q] [∀ κ, DecidableEq (R κ)] (hS : ∀ t, IsIsometry (S.call k t))
    (hO : ∀ κ, IsUnitary (O κ)) [Fintype W] (D : Distinguisher Q R W) :
    ∀ t ψ, D.probFrom S k O true t ψ + D.probFrom S k O false t ψ = normSq ψ := by
  induction D with
  | output b' => intro t ψ; cases b'; exacts [zero_add _, add_zero _]
  | measure M complete next ih =>
    exact fun t ψ => (sum_add_distrib.symm.trans (sum_congr rfl fun i _ => ih i _ _)).trans (sum_normSq_kronecker complete ψ)
  | call next ih => exact fun t ψ => (ih _ _).trans (normSq_applyOuter (hS t).normSq_mulVec ψ)
  | hash κ next ih => exact fun t ψ => (ih _ _).trans (normSq_applyOuter ((hO κ).kronecker isUnitary_one).normSq_mulVec ψ)

variable [DecidableEq Q] [Fintype I] {S' : Party K' Q} {k' : I → K'} {O' : I → ∀ κ, Op (R κ)} {n : ℕ} {price : Kind → ℕ}

/-- Suppose that measuring the memory of `S`, by the operators `J i`, turns each of its first `n` calls into that of `S'` with the
oracle `k' i`. Then `S` behaves as the mixture of these. -/
theorem probFrom_eq_sum (J : I → ∀ t, Matrix (S'.Memory t) (S.Memory t) ℂ)
    (complete : ∀ t ≤ n, ∀ ψ, ∑ i, normSq (J i t *ᵥ ψ) = normSq ψ)
    (calls : ∀ i, ∀ t < n, (1 : Op Q) ⊗ₖ J i (t + 1) * S.call k t = S'.call (k' i) t * (1 : Op Q) ⊗ₖ J i t)
    (hashes : ∀ i κ, price κ ≤ n → O' i κ = O κ) (b : Bool) [Fintype W] (D : Distinguisher Q R W) :
    ∀ t ψ, t + D.cost 1 price ≤ n → D.probFrom S k O b t ψ = ∑ i, D.probFrom S' (k' i) (O' i) b t (onMemory (J i t) ψ) := by
  have outer {F W M N M' N' : Type} [Fintype F] [Fintype M] [Fintype N] [Fintype M'] {A : Matrix (F × N) (F × M) ℂ}
      {B : Matrix (F × N') (F × M') ℂ} {J₀ : Matrix M' M ℂ} {J₁ : Matrix N' N ℂ}
      (h : ∀ ψ, onMemory J₁ (A *ᵥ ψ) = B *ᵥ onMemory J₀ ψ) (ψ : Ket ((F × W) × M)) :
      onMemory J₁ (applyOuter A ψ) = applyOuter B (onMemory J₀ ψ) := funext fun x => congrFun (h (workSlice x.1.2 ψ)) (x.1.1, x.2)
  induction D with
  | output b' =>
    intro t ψ le
    show (if b' = b then normSq ψ else 0) = ∑ i, if b' = b then normSq (onMemory (J i t) ψ) else 0
    split_ifs
    · rw [normSq_eq_sum_fst ψ, sum_congr rfl fun i _ => normSq_eq_sum_fst (onMemory (J i t) ψ), sum_comm]
      exact sum_congr rfl fun w _ => (complete t (by omega) (memoryAt ψ w)).symm
    · simp
  | measure A _ next ih =>
    intro t ψ le
    have each (o) : t + (next o).cost 1 price ≤ n :=
      (Nat.add_le_add_left (le_sup (f := fun o => (next o).cost 1 price) (mem_univ o)) t).trans le
    refine ((sum_congr rfl fun o _ => ih o t _ (each o)).trans sum_comm).trans (sum_congr rfl fun i _ => sum_congr rfl fun o _ => ?_)
    exact congrArg ((next o).probFrom S' (k' i) (O' i) b t) (onMemory_kronecker _ _ _).symm
  | call next ih =>
    intro t ψ (le : t + (1 + next.cost 1 price) ≤ n)
    refine (ih (t + 1) _ (by omega)).trans (sum_congr rfl fun i _ => ?_)
    refine congrArg (next.probFrom S' (k' i) (O' i) b (t + 1)) (outer (fun χ => ?_) ψ)
    simp only [onMemory_eq, mulVec_mulVec, calls i t (by omega)]
  | hash κ next ih =>
    intro t ψ (le : t + (price κ + next.cost 1 price) ≤ n)
    refine (ih t _ (by omega)).trans (sum_congr rfl fun i _ => ?_)
    refine congrArg (next.probFrom S' (k' i) (O' i) b t) (outer (fun χ => ?_) ψ)
    rw [hashes i κ (by omega), onMemory_kronecker]

/-- The same for a whole run, if at the start the outcome `i` has the amplitude `c i`. -/
theorem acceptance_eq_sum (J : I → ∀ t, Matrix (S'.Memory t) (S.Memory t) ℂ) (c : I → ℂ)
    (start : ∀ i m, J i 0 m S.start = if m = S'.start then c i else 0)
    (complete : ∀ t ≤ n, ∀ ψ, ∑ i, normSq (J i t *ᵥ ψ) = normSq ψ)
    (calls : ∀ i, ∀ t < n, (1 : Op Q) ⊗ₖ J i (t + 1) * S.call k t = S'.call (k' i) t * (1 : Op Q) ⊗ₖ J i t)
    (hashes : ∀ i κ, price κ ≤ n → O' i κ = O κ) (D : Distinguisher Q R Unit) (cost : D.cost 1 price ≤ n) :
    D.acceptance S k O = ∑ i, ‖c i‖ ^ 2 * D.acceptance S' (k' i) (O' i) := by
  refine (probFrom_eq_sum J complete calls hashes true D 0 _ (by omega)).trans (sum_congr rfl fun i _ => ?_)
  rw [acceptance, ← D.probFrom_smul]
  congr 1
  funext ⟨⟨⟩, m⟩
  rw [onMemory, show memoryAt (ket ((), S.start)) () = ket S.start from funext fun _ => by simp [memoryAt, ket_def], mulVec_ket]
  simp [start, ket_def]

end Distinguisher

end QuantumSponge
