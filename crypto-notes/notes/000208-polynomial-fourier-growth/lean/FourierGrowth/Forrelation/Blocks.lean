import Shared.Probability.Product
import Shared.Quantum.Circuits.Parallel
import Shared.Quantum.Circuits.Uniform
import Shared.Quantum.Queries.Basic
/-!
# One quantum circuit on many blocks of qubits

A circuit is written as a list of gates, each with the numbers of its qubits. Writing the same circuit once for each
block gives a tensor power (`codeOp_blocks`), and measuring it gives independent samples (`outcomeProb_blocks`).
-/
namespace FourierGrowth.Forrelation
open Finset Function Shared.Quantum
open scoped Matrix

variable {N ι : Type} [Fintype ι] [DecidableEq ι] {gate : N → QGate} {m n R : ℕ}

/-- The numbers of the qubits `w`. -/
def numbers (w : Fin m ↪ Fin n) : List ℕ := List.ofFn fun i => (w i).val

/-- If `code r` applies `U` to block number `r`, then all of them together apply `U` to every block. -/
theorem codeOp_blocks (w : Fin R × ι ↪ Fin n) (U : Op (ι → Bool)) (code : Fin R → List (N × List ℕ))
    (each : ∀ r, codeOp gate n (code r) = onWires ((Embedding.sectR r ι).trans w) U) :
    codeOp gate n ((List.finRange R).flatMap code) = onWires w (blockwise fun _ => U) := by
  suffices listed : ∀ l : List (Fin R), l.Nodup →
      codeOp gate n (l.flatMap code) = onWires w (blockwise fun r => if r ∈ l then U else 1) by
    simpa only [List.mem_finRange, ite_true] using listed _ (List.nodup_finRange R)
  intro l distinct
  induction l with
  | nil => simp [codeOp, blockwise_one]
  | cons r l ih =>
    rw [List.nodup_cons] at distinct
    rw [List.flatMap_cons, codeOp_append, ih distinct.2, each, ← onWires_onWires, ← onWires_mul, onWires_block,
      blockwise_mul]
    refine congrArg _ (congrArg _ (funext fun s => ?_))
    by_cases h : s = r <;> simp [h, distinct.1]

theorem pr_outcome {α : Type} [Fintype α] {ψ : Ket α} (unit : IsState ψ) (a : α) : unit.law.pr (· = a) = ‖ψ a‖ ^ 2 :=
  (unit.pr_law _).trans ((Fintype.sum_eq_single a fun _ other => ite_eq_right other).trans (ite_eq_left rfl))

/-- The outcomes in the blocks are independent. -/
theorem outcomeProb_blocks (e : Fin R × ι ≃ Fin n) {U : Op (ι → Bool)} (one : IsState (U *ᵥ zeros))
    (E : (Fin R → ι → Bool) → Prop) :
    (outcomeProb (onWires e.toEmbedding (blockwise fun _ => U) *ᵥ zeros) fun z => E (curry (z ∘ e))) =
      (one.law.iid (Fin R)).pr E := by
  classical
  have mass (a : ι → Bool) : one.law.mass a = ‖U a fun _ => false‖ ^ 2 := by
    simpa [Law.pr_eq_sum, sum_filter, zeros, -IsState.pr_law] using pr_outcome one a
  let cut : (Fin n → Bool) ≃ (Fin R → ι → Bool) := (e.symm.arrowCongr (.refl _)).trans (.curry _ _ _)
  rw [Law.pr_eq_sum, sum_filter, ← cut.sum_comp]
  refine sum_congr rfl fun z _ => if_congr Iff.rfl ?_ rfl
  simp only [Law.iid, Law.mass_pi, mass]
  rw [prod_pow, ← norm_prod, zeros, mulVec_ket]
  exact congrArg (‖·‖ ^ 2) (onWires_equiv_apply _ e z _)

end FourierGrowth.Forrelation
