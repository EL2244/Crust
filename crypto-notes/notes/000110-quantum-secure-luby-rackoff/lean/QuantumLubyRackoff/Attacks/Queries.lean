import QuantumLubyRackoff.Xor
import Shared.Quantum.Algorithms.Oracles
import Shared.Quantum.Algorithms.Realization

/-! # Putting an attacker together

`Converts` is the shared library's notion that some number of queries take one family of states to another, for every oracle
at once. `Prepares.exists_attacker` turns it back into an attacker in the sense of the theorems. -/

noncomputable section
namespace QuantumLubyRackoff.Simon
open Matrix Finset Shared.Quantum
variable {X Y α β κ : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [AddCommGroup Y] [Fintype κ] {q : ℕ}

/-- With `q` queries to any oracle `O`, one can prepare the state `ψ O` and leave nothing else behind. -/
def Prepares (q : ℕ) (ψ : (X → Y) → Ket κ) : Prop := Converts standardOracle q (fun _ => ket ()) ψ

theorem Prepares.exists_attacker [Nonempty X] [Nonempty κ] {ψ : (X → Y) → Ket κ} (h : Prepares q ψ) (test : κ → Prop) :
    ∃ A : Attacker X Y, A.queries = q ∧ ∀ O, A.acceptance (standardOracle O) = outcomeProb (ψ O) test := by
  classical
  obtain ⟨A, queries, same⟩ := Converts.exists_algorithm h (isState_ket ()) fun z => decide (test z)
  exact ⟨A, queries, fun O => (same O _).trans (by simp)⟩

/-- `m` independent copies of a state. -/
def copies (m : ℕ) (ψ : Ket κ) : Ket (Fin m → κ) := fun z => ∏ i, ψ (z i)

theorem braket_copies (m : ℕ) (φ ψ : Ket κ) : braket (copies m φ) (copies m ψ) = braket φ ψ ^ m := by
  rw [braket_def, braket_def, Fintype.sum_pow]
  simp [copies, prod_mul_distrib]

theorem outcomeProb_copies (m : ℕ) (ψ : Ket κ) (E : κ → Prop) :
    outcomeProb (copies m ψ) (fun z => ∀ i, E (z i)) = outcomeProb ψ E ^ m := by
  classical
  rw [outcomeProb_eq, outcomeProb_eq, Fintype.sum_pow]
  refine sum_congr rfl fun z _ => ?_
  rw [Fintype.prod_ite_zero, copies, norm_prod, prod_pow]
  congr

theorem Prepares.copies {ψ : (X → Y) → Ket κ} (h : Prepares q ψ) : ∀ m, Prepares (m * q) fun O => copies m (ψ O)
  | 0 => (Converts.of_braket_eq fun _ _ => by simp [braket_copies]).cast (zero_mul q).symm
  | m + 1 => (Converts.trans (h.copies m) ((Converts.tensor_left h fun O => Simon.copies m (ψ O)).congr
      (fun _ _ => by simp [braket_tensor]) fun _ _ => by simp [braket_tensor, braket_copies, pow_succ])).cast (by ring)

variable [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] {a : (X → Y) → α}

/-- With `q` queries one can compute the value `a O` and leave nothing else behind. -/
def Computes (q : ℕ) (a : (X → Y) → α) : Prop := Prepares q fun O => ket (a O)

theorem Computes.nothing : Computes 0 fun _ : X → Y => () := rfl

/-- The next query may depend on what is known. -/
theorem Computes.ask (h : Computes q a) (x : α → X) : Computes (q + 1) fun O => (a O, O (x (a O))) := by
  refine Converts.trans h (((Converts.query standardOracle fun O => ket (x (a O), 0)).tensor_left fun O => ket (a O)).congr ?_ ?_)
  all_goals
    intro O O'
    simp only [standardOracle, basisMap_mulVec_ket, tensor_ket, braket_ket_left, ket_apply]
    by_cases same : a O = a O' <;> simp [same]

/-- To keep only `f (a O)`, copy it and run the computation backwards. -/
theorem Computes.keep [Module (ZMod 2) Y] (h : Computes q a) (f : α → β) : Computes (q + q) fun O => f (a O) := by
  have backwards := Converts.symm isUnitary_standardOracle h
  simp only [standardOracle_conjTranspose, ZModModule.neg_eq_self] at backwards
  refine Converts.trans h ((backwards.tensor_left fun O => ket (f (a O))).congr ?_ ?_)
  all_goals
    intro O O'
    simp only [tensor_ket, braket_ket_left, ket_apply]
    by_cases same : a O = a O' <;> simp [same]

end QuantumLubyRackoff.Simon
