import EKEX.Quantum.Basic
import EKEX.Quantum.Entry

/-! # Eve's own circuit as a test -/

noncomputable section
namespace EKEX
open Complexity Matrix Shared.Quantum
variable {G : GateSet} {I J W : Type} [Fintype I] [Fintype J] [Fintype W] [DecidableEq W]

/-- A circuit on the qubits `W` that queries the hash function. -/
abbrev HashCircuit (G : GateSet) (W : Type) : Type := QOracleCircuit G.gates (fun _ : Unit => Fin 1088 ⊕ Fin 1088) W

def HashCircuit.gates (C : HashCircuit G W) : ℕ := (C.map fun | .gate _ => 1 | .query _ _ => 2 ^ 10).sum

/-- The final state, from `x` on the qubits `input` and zeros on the others. -/
def HashCircuit.final (C : HashCircuit G W) (input : I ↪ W) (H : Hash) (x : I → Bool) : Ket (W → Bool) :=
  QOracleCircuit.op C (fun _ => xorOracle H) *ᵥ ket (Function.extend input x fun _ => false)

theorem HashCircuit.runs (C : HashCircuit G W) : letI := shortModel G
    Runs C.gates fun H => QOracleCircuit.op C fun _ => xorOracle H :=
  letI := shortModel G
  (runs_circuit C).mono (Nat.cast_le.2 (congrArg List.sum (List.map_congr_left fun g _ => by cases g <;> rfl)).le)

/-- **A quantum circuit** is a test, and all its qubits count. -/
theorem tests_quantum (C : HashCircuit G W) (input : I ↪ W) (output : J → W) {K : Hash → (I → Bool) → Law (J → Bool)}
    (law : ∀ H x E, (K H x).pr E = outcomeProb (C.final input H x) fun z => E (z ∘ output)) :
    Tests G K (C.gates + 2 ^ 12 * (Fintype.card I + Fintype.card J + 1)) (Fintype.card W) :=
  letI := shortModel G
  (draws_quantum C.runs input output law).mono
    (by linarith [(Fintype.card I).cast_nonneg (α := ℝ), (Fintype.card J).cast_nonneg (α := ℝ)]) le_rfl

/-- **A classical circuit** is a test, and its garbage does not count, since running it backwards restores it. -/
theorem tests_classical (C : HashCircuit G W) (input : I ↪ W) (output : J → W) {z : Hash → (I → Bool) → W → Bool}
    (basis : ∀ H x, C.final input H x = ket (z H x)) :
    Tests G (fun H x => .pure (z H x ∘ output)) (C.gates + 2 ^ 12 * (Fintype.card I + Fintype.card J + 1)) 0 :=
  letI := shortModel G
  (draws_classical C.runs input output basis).mono
    (by linarith [(Fintype.card I).cast_nonneg (α := ℝ), (Fintype.card J).cast_nonneg (α := ℝ)]) le_rfl

/-- Classical queries, side by side. -/
theorem tests_queries {J : Type} [Fintype J] :
    Tests G (fun H (x : J → Block) => .pure fun j => H (x j)) (2 ^ 22 * Fintype.card J) 0 := by
  letI := shortModel G
  have one : Draws (fun (H : Hash) (x : Block) => .pure (H x)) (2 ^ 22) 0 := draws_query.mono (by
    change 44 * (Fintype.card (Fin 1088) : ℝ) + (2 ^ 10 : ℕ) + 2 ^ 11 * (Fintype.card (Fin 1088) : ℝ) ≤ _
    rw [Fintype.card_fin]; norm_num) le_rfl
  have all := Draws.pi fun j : J => one.ignore (f := fun x : J → Block => x j)
    ⟨fun i => ⟨j, i⟩, fun _ _ same => by cases same; rfl, fun _ _ => rfl⟩
  exact (all.mono (by simp [mul_comm]) (by simp)).congr fun _ _ => Law.pi_pure _

end EKEX
