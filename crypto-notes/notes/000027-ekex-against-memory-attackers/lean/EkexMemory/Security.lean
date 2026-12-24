import EkexMemory.Levels.Quantum
import EkexMemory.Levels.Classical
import EkexMemory.Unrolled
import EKEX.Memory.Security

/-! # From one batch to all sessions

Eve learns nothing about a key until she queries the hash function at Bob's string. By Levels/, an Eve with few queries is unlikely to do so,
even if she has far more gates than queries. A machine is such an Eve: simulating its memory multiplies its gates and leaves its queries alone.
Its bound has a little to spare, which pays for the differences between a processor and the machine into which it is unrolled. -/

noncomputable section
namespace EkexMemory
open EKEX Finset Unrolling
set_option exponentiation.threshold 3000
set_option synthInstance.maxSize 2000
variable {P : Protocol} {R : RunModel P} {G : GateSet} {n k T : ℕ}

/-- Beyond `2 ^ l` steps there is nothing to prove. -/
theorem le_div_of_small {x : ℝ} {l : ℕ} (one : x ≤ 1) (small : T ≤ 2 ^ l → x ≤ 0.995 * T / 2 ^ l) : x ≤ T / 2 ^ l := by
  rcases le_total T (2 ^ l) with below | above
  · exact (small below).trans (div_le_div_of_nonneg_right (by linarith [Nat.cast_nonneg (α := ℝ) T]) (by positivity))
  · exact one.trans ((one_le_div (by positivity)).2 (by exact_mod_cast above))

/-- A table takes one more step for each of its cells. -/
theorem WithinSteps.add {accesses queries size : ℕ} (cells : ℕ) :
    WithinSteps T accesses queries size n → WithinSteps (T + cells) (accesses + cells) queries size n
  | ⟨_, _, _, _⟩ => by constructor <;> omega

namespace Of402
variable (N : Of402 R (observers G)) (I : Implementation P) (admissible : I.Admissible)
include N

theorem few_runs : P.runs ≤ 696 := by rw [N.runs]; decide

include admissible

/-! ## Circuits -/

theorem quantum_circuit (hn : n ≤ 2 ^ 32) (eve : QuantumEve G (Fin n → I.Transcript) n) : I.advantage eve.strategy ≤ eve.gates / 2 ^ 128 := by
  obtain ⟨circuit⟩ := eve.compiled
  obtain ⟨asked, requests, asks⟩ := eve.asks
  have queries : (2 : ℝ) ^ 10 * eve.queries ≤ eve.gates := by exact_mod_cast eve.queries_le
  have size : (eve.watchedSize : ℝ) ≤ 39 * eve.gates + 2 ^ 44 := by exact_mod_cast eve.watchedSize_le hn
  exact I.advantage_le_div (circuit.ordinary asks) hn N.few_runs admissible N.fails (by linarith [eve.queries.cast_nonneg (α := ℝ)])
    (by exact_mod_cast requests) (by norm_num) (by norm_num) fun T above low high => N.quantum circuit (by linarith) high (by linarith) (by linarith)

theorem classical_circuit (hn : n ≤ 2 ^ 32) (eve : ClassicalEve (Fin n → I.Transcript) n) : I.advantage eve.strategy ≤ eve.gates / 2 ^ 143 := by
  obtain ⟨q, s, _, asked, lists, ordinary, circuit, queries, size, requests⟩ := eve.listed
  have queries : (2 : ℝ) ^ 10 * q ≤ eve.gates := by exact_mod_cast (queries ▸ (ClassicalStep.sums_le eve.steps).1 : 2 ^ 10 * q ≤ eve.gates)
  have size : (32 : ℝ) * s ≤ 49 * eve.gates := by exact_mod_cast (size ▸ (ClassicalStep.sums_le eve.steps).2 : 32 * s ≤ 49 * eve.gates)
  refine I.advantage_le_div ordinary hn N.few_runs admissible N.fails (by linarith [q.cast_nonneg (α := ℝ)])
    (by exact_mod_cast requests) (by norm_num) (by norm_num) fun T above low high C => ?_
  exact (classical_gain_le N.few_runs N.short C lists ordinary circuit (N.hardToGuess (q := T / 2 ^ 10) (by linarith) (by linarith) le_rfl (by linarith))
    (by linarith) (by push_cast; linarith) (by norm_num)).trans (by linarith)

/-- **Few queries and many gates.** Eve may have a size of about 2¹³⁸ for each step. -/
theorem few_queries (pos : 1 ≤ T) (small : T ≤ 2 ^ 128) (sessions : n ≤ min T (2 ^ 32)) {eve : EKEX.Strategy (Fin n → I.Transcript) n}
    {q size : ℕ} {asked : Finset (Fin n)} (circuit : eve.Circuit G q size) (ordinary : eve.Ordinary (q + 1) asked) (queries : 2 ^ 10 * q ≤ T)
    (fits : size ≤ (2 ^ 138 + 2 ^ 117) * T + 2 ^ 142) : I.advantage eve ≤ 0.995 * T / 2 ^ 128 := by
  obtain ⟨few, hn⟩ := le_min_iff.1 sessions
  have fits : (size : ℝ) ≤ (2 ^ 138 + 2 ^ 117) * T + 2 ^ 142 := by exact_mod_cast fits
  have facts : (1 : ℝ) ≤ T ∧ (T : ℝ) ≤ 2 ^ 128 ∧ (2 : ℝ) ^ 10 * q ≤ T := by exact_mod_cast And.intro pos (And.intro small queries)
  have count := asked.card_le_univ.trans_eq (Fintype.card_fin n)
  have count : (#asked : ℝ) ≤ T ∧ (#asked : ℝ) ≤ 2 ^ 32 := by exact_mod_cast And.intro (count.trans few) (count.trans hn)
  obtain ⟨pos, small, queries⟩ := facts
  -- An Eve of fewer than 2³² steps sees fewer sessions.
  have as (T' : ℝ) (above : T ≤ T') (low : 2 ^ 32 ≤ T') (high : T' ≤ 2 ^ 128) := I.advantage_le ordinary hn N.few_runs admissible N.fails (by norm_num)
    (by linarith only [low]) (N.quantum circuit low high (by linarith only [queries, above]) (by linarith only [fits, above, low]))
  rcases le_total (T : ℝ) (2 ^ 32) with short | long
  · linarith only [as _ short le_rfl (by norm_num), count.1, pos, queries]
  · exact (as _ le_rfl long small).trans (by ring_nf; linarith only [mul_le_mul_of_nonneg_right count.2 (Nat.cast_nonneg T), pos, queries])

/-! ## Machines -/

/-- With classical addresses the simulation has about 846 `T²` gates. -/
theorem quantum_machine (pos : 1 ≤ T) (small : T ≤ 2 ^ 128) (M : QuantumMachine G 260 (Fin n → I.Transcript) n)
    (within : WithinSteps T (M.accesses + M.table.used) M.queries M.size n) : I.advantage (M.strategy .classical) ≤ 0.995 * T / 2 ^ 128 := by
  obtain ⟨steps, queries, size, sessions⟩ := within
  have square : T ^ 2 ≤ 2 ^ 128 * T := sq T ▸ Nat.mul_le_mul_right T small
  have requests := M.requests_le
  have wires : M.wires ≤ M.size := Nat.le_add_right _ _
  obtain ⟨_, fits, ⟨circuit⟩, _, ordinary⟩ := M.simulated_classical steps
  exact N.few_queries I admissible pos small sessions circuit ordinary queries (fits.trans (by omega))

/-- With addresses in superposition it visits all 2¹³⁶ qubits in every step. -/
theorem quantum_address_machine (pos : 1 ≤ T) (small : T ≤ 2 ^ 128) (M : QuantumMachine G 130 (Fin n → I.Transcript) n)
    (within : WithinSteps T M.accesses M.queries M.size n) : I.advantage (M.strategy .quantum) ≤ 0.995 * T / 2 ^ 128 := by
  obtain ⟨steps, queries, size, sessions⟩ := within
  have requests := M.requests_le
  have wires : M.wires ≤ M.size := Nat.le_add_right _ _
  obtain ⟨_, fits, ⟨circuit⟩, _, ordinary⟩ := M.simulated_quantum steps
  exact N.few_queries I admissible pos small sessions circuit ordinary queries (fits.trans (by omega))

/-- The simulation of a classical machine has about 498 `T²` gates. -/
theorem classical_machine (pos : 1 ≤ T) (small : T ≤ 2 ^ 132) (M : ClassicalMachine 260 (Fin n → I.Transcript) n)
    (within : WithinSteps T (M.accesses + M.table.used) M.queries M.size n) : I.advantage M.strategy ≤ 0.995 * T / 2 ^ 132 := by
  obtain ⟨steps, queries, size, sessions⟩ := within
  obtain ⟨few, hn⟩ := le_min_iff.1 sessions
  have rest : (2 : ℝ) * M.size + 2 ^ 12 * (T + M.queries + M.requests) ≤ 2 ^ 114 * T := by
    have := M.requests_le
    exact_mod_cast (by omega : 2 * M.size + 2 ^ 12 * (T + M.queries + M.requests) ≤ 2 ^ 114 * T)
  obtain ⟨pos, small, queries, few, hn'⟩ : (1 : ℝ) ≤ T ∧ (T : ℝ) ≤ 2 ^ 132 ∧ (2 : ℝ) ^ 10 * M.queries ≤ T ∧ (n : ℝ) ≤ T ∧ (n : ℝ) ≤ 2 ^ 32 := by
    exact_mod_cast And.intro pos (And.intro small (And.intro queries (And.intro few hn)))
  have T0 := Nat.cast_nonneg (α := ℝ) T
  rcases le_total (T : ℝ) (2 ^ 122) with below | above
  · have square := mul_le_mul_of_nonneg_left below T0
    have hard := N.hardToGuess (q := T / 2 ^ 10) (U := 498 * 2 ^ 122 * T + 2 ^ 150) (by linarith only [T0]) (by linarith only [below])
      (by linarith only [T0]) (by linarith only [square, pos])
    refine (M.advantage_le N.few_runs N.short N.fails (by norm_num) I admissible hn hn' steps hard (by linarith only [queries]) (by positivity)
      (by push_cast; linarith only [square, rest, pos]) (by norm_num)).trans (by ring_nf; linarith only [pos])
  · have hard := N.hardToGuess_large (scale := T / 2 ^ 132) (by linarith only [above]) (by linarith only [small])
    refine (M.advantage_le N.few_runs N.short N.fails (by norm_num) I admissible hn hn' steps hard (by linarith only [queries]) (by positivity)
      (by push_cast; linarith only [mul_le_mul_of_nonneg_left small T0, rest, pos]) (by norm_num)).trans (by ring_nf; linarith only [pos])

/-! ## Processors -/

theorem classical_processor (E : ClassicalProcessor 260 (I.Transcript × Option Key)) (pos : 1 ≤ T) (few : n ≤ 2 ^ 32) :
    sessionAdvantage I (E.strategy T n) ≤ (T + E.table.used) / 2 ^ 132 := by
  rw [← Nat.cast_add]
  exact sessionAdvantage_le_div (classical_chance E) (by omega) le_rfl fun some small =>
    classical_advantage_le I N.few_runs admissible le_rfl ⟨pos, by omega⟩ ⟨some, few⟩ E fun _ M table within =>
      N.classical_machine I admissible (by omega) small M (by rw [table]; exact within.add _)

theorem quantum_processor (E : QuantumProcessor G 260 (I.Transcript × Option Key)) (pos : 1 ≤ T) (few : n ≤ 2 ^ 32) :
    sessionAdvantage I (E.strategy .classical T n) ≤ (T + E.table.used) / 2 ^ 128 := by
  rw [← Nat.cast_add]
  exact sessionAdvantage_le_div (quantum_chance E _) (by omega) (by decide) fun some small =>
    quantum_advantage_le I N.few_runs admissible le_rfl ⟨pos, by omega⟩ ⟨some, few⟩ E _ fun _ M table within =>
      N.quantum_machine I admissible (by omega) small M (by rw [table]; exact within.add _)

theorem quantum_address_processor (E : QuantumProcessor G 130 (I.Transcript × Option Key)) (pos : 1 ≤ T) (few : n ≤ 2 ^ 32) :
    sessionAdvantage I (E.strategy .quantum T n) ≤ T / 2 ^ 128 :=
  sessionAdvantage_le_div (quantum_chance E _) pos (by decide) fun some small =>
    quantum_advantage_le I N.few_runs admissible (by decide) ⟨pos, by omega⟩ ⟨some, few⟩ E _ fun _ M _ =>
      N.quantum_address_machine I admissible pos small M

end Of402
end EkexMemory
