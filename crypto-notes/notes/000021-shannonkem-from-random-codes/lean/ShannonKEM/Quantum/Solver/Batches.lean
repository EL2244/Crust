import ShannonKEM.Quantum.Solver.Tests
/-!
# Runs in batches

The solver is a classical circuit that runs a test many times, and nothing in it depends on how the test
works. It orders its runs in batches. All runs of a batch have the same input, which lets them share one
table. Each of them then recombines the rows of that input in its own way.
-/
noncomputable section
namespace ShannonKEM.KEM
open Classical Sum
variable {B κ Block : Type} {ν width : ℕ}

/-- A Boolean circuit with the wires `ι`, which may call for `ν` runs of a test on some of its wires. -/
inductive BatchCircuit (B κ : Type) (ν : ℕ) : Type → Type 1
  | out {ι : Type} (σ : κ → ι) : BatchCircuit B κ ν ι
  | gate {ι : Type} (op : Bit → Bit → Bit) (a b : ι) (rest : BatchCircuit B κ ν (Option ι)) :
    BatchCircuit B κ ν ι
  | call {ι : Type} (σ : B → ι) (rest : BatchCircuit B κ ν (ι ⊕ Fin ν)) : BatchCircuit B κ ν ι

/-- A run counts as 2^66 gates. -/
def BatchCircuit.cost : {ι : Type} → BatchCircuit B κ ν ι → ℕ
  | _, .out _ => 0
  | _, .gate _ _ _ C => C.cost + 1
  | _, .call _ C => C.cost + 2 ^ 66 * ν

/-- The probability of the output `y`, if all runs are independent. -/
def BatchCircuit.outputs (test : Bits B → ℝ) (y : Bits κ) : {ι : Type} → BatchCircuit B κ ν ι → Bits ι → ℝ
  | _, .out σ, x => if x ∘ σ = y then 1 else 0
  | _, .gate op a b C, x => C.outputs test y fun o => o.elim (op (x a) (x b)) x
  | _, .call σ C, x => ∑ outcomes : Bits (Fin ν),
    (∏ i, if outcomes i = 1 then test (x ∘ σ) else 1 - test (x ∘ σ)) * C.outputs test y (x ⧺ outcomes)

/-- The problem stays hard for a circuit that may make `N` runs of the test, in batches of `ν`. -/
def SD.IsHardInBatches (p : SD) (test : Bits B → ℝ) (ν : ℕ) (N : ℝ) : Prop :=
  ∀ C : BatchCircuit B (Fin p.n) ν p.Instance, (C.cost : ℝ) ≤ N * 2 ^ 66 →
    p.success (fun x e => C.outputs test e x) < 1 / 2

/-- **A run that recombines its input.** The input is cut into blocks of `width` bits, and `cell` says where
each bit lies. Every block comes with `w` spare bits. The run draws one matrix `Θ`, and adds to each block
the product of `Θ` and its spare bits. -/
def mixed (cell : B → Block × Fin width) (w : ℕ) (test : Bits B → ℝ) (x : Bits (B ⊕ Block × Fin w)) : ℝ :=
  (unif (Fin width → Bits (Fin w))).ex fun Θ =>
    test fun b => x (inl b) + Θ (cell b).2 ⬝ᵥ (fun g => x (inr ((cell b).1, g)))

/-- The block of a vector in which its bit `i` lies, and the place in that block. -/
def cellOf {V : Type} (width : ℕ) [NeZero width] (vector : V) (i : ℕ) : (V × Fin 256) × Fin width :=
  ((vector, Fin.ofNat 256 (i / width)), Fin.ofNat width i)

namespace Params
variable (P : Params)

/-- The vectors of a key step are the columns of `A` and the vectors of the public key. The attacker asks
for rows, so nothing is gained by cutting a column, and each is a single block. -/
def keyCell : P.KeyData → ((Fin P.k ⊕ Fin P.ℓA) × Fin 256) × Fin 262144
  | inl (row, column) => cellOf 262144 (inl column) row
  | inr (i, row) => cellOf 262144 (inr i) row

/-- The vectors of a slot step are the columns of `Â` and the vectors for the slots. -/
def slotCell : P.SlotData → ((Fin P.k ⊕ Fin P.slots) × Fin 256) × Fin 1088
  | inl (row, column) => cellOf 1088 (inl column) (finSumFinEquiv row)
  | inr (s, row) => cellOf 1088 (inr s) (finSumFinEquiv row)

end Params
end ShannonKEM.KEM
