import EkexMemory.Statements.Memory
import EKEX.Memory.Classical
import EKEX.Memory.Quantum
import EKEX.Sessions.Quantum.Compile

/-! # Memory squares the gates and adds no query

The simulations are in EKEX/Memory. Here we put in the numbers. -/

noncomputable section
namespace EkexMemory
open EKEX
open Complexity (Bits)

theorem countP_eq_sum {α : Type} {p : α → Bool} (f : α → ℕ) (h : ∀ a, f a = if p a then 1 else 0) (l : List α) :
    l.countP p = (l.map f).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.countP_cons, List.map_cons, List.sum_cons, ih, h, add_comm]

theorem quantumQueries_eq {G : GateSet} {In : Type} [Bits In] {n : ℕ} (E : QuantumEve G In n) : quantumQueries E = E.queries :=
  countP_eq_sum QuantumStep.queries (fun s => by cases s <;> rfl) _

theorem classicalMemoryIsSquared : ClassicalMemoryIsSquared := by
  intro In _ n T M steps
  obtain ⟨E, same, queries, gates⟩ := M.exists_circuit
  have square := Nat.pow_le_pow_left (by omega : M.table.used + M.accesses ≤ T) 2
  have few : M.accesses ≤ M.steps.length ∧ M.queries ≤ M.steps.length ∧ M.requests ≤ M.steps.length :=
    ⟨List.countP_le_length, List.countP_le_length, List.countP_le_length⟩
  exact ⟨E, same, (countP_eq_sum ClassicalStep.hashes (fun s => by cases s <;> rfl) _).trans queries, by rw [Machine.size]; omega⟩

/-- The queries and gates of a circuit that has the steps of a machine and `extra` more gates. -/
theorem counts {G : GateSet} {In : Type} [Bits In] {k n extra : ℕ} {M : QuantumMachine G k In n} {E : QuantumEve G In n}
    (weights : ∀ g q r, (E.steps.map (QuantumStep.weigh g q r)).sum = g * extra + (M.steps.map (QuantumOperation.weigh g q r)).sum) :
    quantumQueries E = M.queries ∧ E.gates ≤ extra + 2 ^ 11 * M.size := by
  constructor
  · rw [quantumQueries, countP_eq_sum (QuantumStep.weigh 0 1 0) fun s => by cases s <;> rfl, weights, zero_mul, zero_add]
    exact (countP_eq_sum (QuantumOperation.weigh 0 1 0) (fun op => by rcases op with (_ | _ | _) | _ <;> rfl) _).symm
  · have gates : E.gates = (E.steps.map (QuantumStep.weigh 1 (2 ^ 10) (2 ^ 11))).sum :=
      congrArg List.sum (List.map_congr_left fun s _ => by cases s <;> rfl)
    have own := List.sum_le_length_nsmul (M.steps.map (QuantumOperation.weigh 1 (2 ^ 10) (2 ^ 11))) (2 ^ 11) <|
      List.forall_mem_map.2 fun op _ => by rcases op with (_ | _ | _) | _ <;> simp [QuantumOperation.weigh, QuantumStep.weigh]
    rw [List.length_map, smul_eq_mul] at own
    rw [gates, weights, Machine.size]; omega

theorem quantumMemoryIsSquared : QuantumMemoryIsSquared := by
  intro G In _ n T M steps
  letI := shortModel G
  obtain ⟨seen, covers⟩ := RAM.exists_covers M.table
  obtain ⟨E, extra, same, -, few, weights⟩ := RAM.exists_circuit (N := 2 * M.wires + 2 ^ 13 * T + 2 ^ 24)
    (RAM.logged 260 423 le_rfl) M covers (by omega) fun s hs => by
      have : (s : ℝ) ≤ T := by exact_mod_cast (by omega : s ≤ T)
      push_cast; linarith only [this, s.cast_nonneg (α := ℝ)]
  obtain ⟨queries, gates⟩ := counts weights
  have square := Nat.pow_le_pow_left (by omega : M.table.used + M.accesses ≤ T) 2
  exact ⟨E, same, queries, by omega⟩

theorem quantumAddressCost : QuantumAddressCost := by
  intro G In _ n M
  letI := shortModel G
  obtain ⟨E, extra, same, -, few, weights⟩ := RAM.exists_circuit (N := 2 * M.wires + 2 ^ 140) (t := 0) (seen := Fin.elim0)
    (RAM.whole 130) M (fun i => i.elim0) (by omega) fun s _ => by push_cast; linarith
  obtain ⟨queries, gates⟩ := counts weights
  have accesses : M.accesses ≤ M.size := List.countP_le_length.trans (Nat.le_add_left _ _)
  exact ⟨E, same, queries, by omega⟩

end EkexMemory
