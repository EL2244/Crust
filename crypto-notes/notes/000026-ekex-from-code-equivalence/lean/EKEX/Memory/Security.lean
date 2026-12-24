import EKEX.Memory.Quantum
import EKEX.Memory.Classical
import EKEX.Sessions.Security

/-! # What memory squares

The circuit that simulates a machine has far more gates than the machine, but no more queries. In the bound on its advantage the two
enter in different places: the gates set the size of the tests that a batch must withstand, and the queries set how many guesses at
Bob's string they stand for. -/

noncomputable section
namespace EKEX
open Complexity
variable {G : EKEX.GateSet} {n k T : ℕ} {In : Type} [Bits In]

namespace QuantumMachine

theorem requests_le (M : QuantumMachine G k In n) : M.requests ≤ M.size := List.countP_le_length.trans (Nat.le_add_left _ _)

theorem _root_.EKEX.ClassicalMachine.requests_le (M : ClassicalMachine k In n) : M.requests ≤ M.size :=
  List.countP_le_length.trans (Nat.le_add_left _ _)

/-- The machine is a circuit with the same queries and the given size. -/
def Simulated (M : QuantumMachine G k In n) (addressing : Addressing) (bound : ℕ) : Prop :=
  ∃ size ≤ bound, Nonempty ((M.strategy addressing).Circuit G M.queries size) ∧
    ∃ asked, (M.strategy addressing).Ordinary (M.queries + 1) asked

theorem Simulated.mono {M : QuantumMachine G k In n} {addressing : Addressing} {bound bound' : ℕ} (h : M.Simulated addressing bound)
    (le : bound ≤ bound') : M.Simulated addressing bound' := h.imp fun _ h => ⟨h.1.trans le, h.2⟩

theorem simulated_of (M : QuantumMachine G k In n) (E : QuantumEve G In n) {addressing : Addressing} {extra bound : ℕ}
    (same : E.strategy = M.strategy addressing)
    (weights : ∀ g q r, (E.steps.map (QuantumStep.weigh g q r)).sum = g * extra + (M.steps.map (QuantumOperation.weigh g q r)).sum)
    (fits : 2 * extra + 2 * E.wires + 2 * M.steps.length + 2 ^ 16 * (M.queries + M.requests + n + 1) ≤ bound) :
    M.Simulated addressing bound := by
  have own : (M.steps.map (QuantumOperation.weigh 0 1 0)).sum = M.queries ∧
      (M.steps.map (QuantumOperation.weigh 1 (2 ^ 15) (2 ^ 15))).sum ≤ M.steps.length + 2 ^ 15 * (M.queries + M.requests) := by
    rw [queries, requests]
    induction M.steps with
    | nil => simp
    | cons op ops ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, List.countP_cons]
      rcases op with (_ | _ | _) | _ <;> simp only [QuantumOperation.weigh, QuantumStep.weigh, ite_true, Bool.false_eq_true, ite_false] <;>
        omega
  have watched : (E.steps.map QuantumStep.watchedCost).sum ≤ (E.steps.map (QuantumStep.weigh 1 (2 ^ 15) (2 ^ 15))).sum :=
    List.sum_le_sum fun s _ => by cases s <;> simp [QuantumStep.watchedCost, QuantumStep.weigh]
  have queries : E.queries = (E.steps.map (QuantumStep.weigh 0 1 0)).sum :=
    congrArg List.sum (List.map_congr_left fun s _ => by cases s <;> rfl)
  rw [weights] at watched queries
  have queries : E.queries = M.queries := by omega
  obtain ⟨circuit⟩ := E.compiled
  obtain ⟨asked, -, asks⟩ := E.asks
  rw [Simulated, ← same, ← queries]
  refine ⟨E.watchedSize, ?_, ⟨circuit⟩, asked, circuit.ordinary asks⟩
  unfold QuantumEve.watchedSize
  linarith [own.2, min_le_left E.wires (3 * E.gates + 1), n.zero_le]

/-- **Classical addresses:** the size is squared. -/
theorem simulated_logged (M : QuantumMachine G k In n) {c : ℕ} (bits : k ≤ 261) (enough : 3 * k + 66 ≤ 2 * c) (small : c ≤ 425)
    (steps : M.accesses + M.table.used ≤ T) :
    M.Simulated .classical (2 * (c * T ^ 2) + 2 * (M.size + M.wires) + 2 ^ 26 * (M.queries + M.requests + n + T + 1)) := by
  letI := shortModel G
  obtain ⟨seen, covers⟩ := RAM.exists_covers M.table
  have table : M.table.used * (k + 64) ≤ T * 325 := Nat.mul_le_mul (by omega) (by omega)
  obtain ⟨E, extra, same, wires, few, weights⟩ := RAM.exists_circuit (N := 2 * M.wires + 2 ^ 13 * T + 2 ^ 24)
    (RAM.logged k c enough) M covers (by omega) fun s hs => by
      have : (s : ℝ) ≤ T := by exact_mod_cast (by omega : s ≤ T)
      have bits : (k : ℝ) ≤ 261 := by exact_mod_cast bits
      have small : (c : ℝ) ≤ 425 := by exact_mod_cast small
      have nonneg := s.cast_nonneg (α := ℝ)
      push_cast; linarith [mul_le_mul_of_nonneg_left bits nonneg, mul_le_mul_of_nonneg_left small nonneg]
  have square := Nat.mul_le_mul_left c (Nat.pow_le_pow_left (by omega : M.table.used + M.accesses ≤ T) 2)
  have linear : 2 ^ 13 * (k + 1) * (M.table.used + M.accesses) ≤ 2 ^ 22 * T := Nat.mul_le_mul (by omega) (by omega)
  exact M.simulated_of E same weights (by rw [Machine.size]; omega)

theorem simulated_classical (M : QuantumMachine G 260 In n) (steps : M.accesses + M.table.used ≤ T) :
    M.Simulated .classical (846 * T ^ 2 + 2 * (M.size + M.wires) + 2 ^ 26 * (M.queries + M.requests + n + T + 1)) :=
  (M.simulated_logged (c := 423) (by norm_num) le_rfl (by norm_num) steps).mono (by omega)

/-- **Quantum addresses:** the size is multiplied by that of the memory, which has 2¹³⁶ qubits. -/
theorem simulated_quantum (M : QuantumMachine G 130 In n) (steps : M.accesses ≤ T) :
    M.Simulated .quantum (2 ^ 138 * T + 2 * (M.size + M.wires) + 2 ^ 16 * (M.queries + M.requests + n + T) + 2 ^ 142) := by
  letI := shortModel G
  obtain ⟨E, extra, same, wires, few, weights⟩ := RAM.exists_circuit (N := 2 * M.wires + 2 ^ 140) (t := 0) (seen := Fin.elim0)
    (RAM.whole 130) M (fun i => i.elim0) (by omega) fun s _ => by push_cast; linarith
  exact M.simulated_of E same weights (by rw [Machine.size]; omega)

end QuantumMachine

theorem ClassicalMachine.ordinary (M : ClassicalMachine k In n) : ∃ q asked, M.strategy.Ordinary q asked :=
  have ⟨E, same, _⟩ := M.exists_circuit
  have ⟨_, _, _, _, _, ordinary, _⟩ := E.listed
  ⟨_, _, same ▸ ordinary⟩

variable {P : Protocol} (hW : P.runs ≤ 696) (short : len P.Messages ≤ 2 ^ 60) {f U V Q a e S : ℝ} {slack : ℕ}
  (fails : (P.batch.pr fun B => ¬P.Accepts B) ≤ f) (hf : f < 1) (I : Implementation P) (admissible : I.Admissible) (hn : n ≤ 2 ^ 32)
  (hS : n ≤ S)
include hW short fails hf admissible hn hS

/-- A quantum machine, through the circuit that simulates it. -/
theorem QuantumMachine.Simulated.advantage_le {M : QuantumMachine G k (Fin n → I.Transcript) n} {addressing : Addressing} {bound : ℕ}
    (simulated : M.Simulated addressing bound) (hard : P.HardToDetect (observers G) U V (20 * Q ^ 2) a e) (few : M.queries ≤ Q)
    (many : 1000 ≤ Q) (ha : 0 ≤ a) (he : 0 ≤ e) (hU : bound + 2 ^ 91 ≤ U) (hV : 2 ^ 11 * bound + 2 ^ 100 ≤ V) :
    I.advantage (M.strategy addressing) ≤
      S * ((a * (20 * Q ^ 2) + 114 * e + 2 * Q / 2 ^ 160) / (1 - f)) + (Q + 1) / 2 ^ 237 + 1 / 2 ^ 185 := by
  obtain ⟨size, small, ⟨circuit⟩, asked, ordinary⟩ := simulated
  have small : (size : ℝ) ≤ bound := by exact_mod_cast small
  have sessions : asked.card ≤ S := (Nat.cast_le.2 (asked.card_le_univ.trans_eq (Fintype.card_fin n))).trans hS
  have : 0 ≤ Q := by linarith
  have : 0 < 1 - f := by linarith
  refine (I.advantage_le ordinary hn hW admissible fails hf (by positivity)
    fun C => quantum_gain_le hW short C circuit hard few many ha he (by push_cast; linarith) (by push_cast; linarith)).trans ?_
  gcongr

/-- A classical machine with `T` accesses. -/
theorem ClassicalMachine.advantage_le_of_bits {bits c : ℕ} (M : ClassicalMachine bits (Fin n → I.Transcript) n) (narrow : bits ≤ 261)
    (enough : 49 * (bits + 64) ≤ 32 * c) (steps : M.accesses + M.table.used ≤ T)
    (hard : P.HardToGuess (observers G) k U V Q e slack) (few : M.queries ≤ Q) (he : 0 ≤ e)
    (hU : c * T ^ 2 + 2 * M.steps.length + 2 ^ 12 * (T + M.queries + M.requests) + Q * (2 * k + 12) + 2 ^ 87 * (10 * slack + 6) ≤ U)
    (hV : 2 ^ 98 * (slack + 1) ≤ V) :
    I.advantage M.strategy ≤ S * (e / (1 - f)) + Q / 2 ^ 237 + 1 / 2 ^ 185 := by
  obtain ⟨E, same, hashes, gates⟩ := M.exists_circuit
  obtain ⟨N, s, _, asked, lists, ordinary, circuit, queries, size, -⟩ := E.listed
  obtain rfl : N = M.queries := queries.trans ((congrArg List.sum (List.map_congr_left fun s _ => by cases s <;> rfl)).trans hashes)
  have size : 32 * s ≤ 49 * E.gates := size ▸ (ClassicalStep.sums_le E.steps).2
  have square := Nat.mul_le_mul enough (Nat.pow_le_pow_left (by omega : M.table.used + M.accesses ≤ T) 2)
  rw [Nat.mul_assoc, Nat.mul_assoc] at square
  have linear : (bits + 2 ^ 11) * (M.accesses + M.queries + M.requests) ≤ 2400 * (T + M.queries + M.requests) :=
    Nat.mul_le_mul (by omega) (by omega)
  have size : (s : ℝ) ≤ c * T ^ 2 + 2 * M.steps.length + 2 ^ 12 * (T + M.queries + M.requests) := by
    exact_mod_cast (by omega : s ≤ c * T ^ 2 + 2 * M.steps.length + 2 ^ 12 * (T + M.queries + M.requests))
  have sessions : asked.card ≤ S := (Nat.cast_le.2 (asked.card_le_univ.trans_eq (Fintype.card_fin n))).trans hS
  have : 0 < 1 - f := by linarith
  have counting := mul_le_mul_of_nonneg_right few (by positivity : (0 : ℝ) ≤ 2 * k + 12)
  rw [← same]
  refine (I.advantage_le ordinary hn hW admissible fails hf he
    fun C => classical_gain_le hW short C lists ordinary circuit hard few (by linarith) hV).trans ?_
  gcongr

theorem ClassicalMachine.advantage_le (M : ClassicalMachine 260 (Fin n → I.Transcript) n) (steps : M.accesses + M.table.used ≤ T)
    (hard : P.HardToGuess (observers G) k U V Q e slack) (few : M.queries ≤ Q) (he : 0 ≤ e)
    (hU : 497 * T ^ 2 + 2 * M.size + 2 ^ 12 * (T + M.queries + M.requests) + Q * (2 * k + 12) + 2 ^ 87 * (10 * slack + 6) ≤ U)
    (hV : 2 ^ 98 * (slack + 1) ≤ V) : I.advantage M.strategy ≤ S * (e / (1 - f)) + Q / 2 ^ 237 + 1 / 2 ^ 185 :=
  M.advantage_le_of_bits hW short fails hf I admissible hn hS (c := 497) (by norm_num) (by norm_num) steps hard few he
    (by push_cast [Machine.size] at hU ⊢; linarith [M.wires.cast_nonneg (α := ℝ)]) hV

end EKEX
