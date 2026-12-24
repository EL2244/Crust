import EKEX.Memory.Compact
import EKEX.DirectProduct.ClassicalLevel

/-! # 67 and 62 bits (Theorem 22.3)

A processor of `T` steps becomes a circuit with few queries, whose size is some hundreds of `T²` for its memory and a few times `2⁷² T` for the
sessions. The advantage grows with the square of that size. A processor with fewer than 2³² steps is treated as if it had 2³², but it sees
fewer sessions. -/

noncomputable section
namespace EKEX.RunModel.OfEKEX
open Complexity Unrolling
variable {G : EKEX.GateSet} {P : Protocol} {R : RunModel P} {k n T : ℕ} (N : R.OfEKEX (observers G))
include N

theorem hardToDetect {T : ℝ} (large : 2 ^ 32 ≤ T) (small : T ≤ 2 ^ 62) :
    P.HardToDetect (observers G) (57 * 2 ^ 69 * T + 2 ^ 120) (2 ^ 150) (20 * T ^ 2) (1 / 2 ^ 190) (2.2 * T / 2 ^ 102) := by
  intro K A Γ nonneg few total
  have square := mul_le_mul_of_nonneg_left small (by linarith : 0 ≤ T)
  have root : √Γ ≤ 5 * T := Real.sqrt_le_iff.2 ⟨by linarith, by linarith [sq_nonneg T]⟩
  exact (N.test_le_of_few_queries A ⟨by linarith, by linarith⟩ ⟨by norm_num, by norm_num⟩ nonneg total).trans (by linarith)

theorem hardToGuess {T : ℝ} (large : 2 ^ 32 ≤ T) (small : T ≤ 2 ^ 67) :
    P.HardToGuess (observers G) 280 (2 ^ 77 * T + 2 ^ 117) (2 ^ 135) T (0.98 * (T / 2 ^ 67) / 2 ^ 32) := by
  intro guesses A length
  have above : 1 / 2 ^ 18 ≤ √(T / 2 ^ 67) := Real.le_sqrt_of_sq_le (by linarith)
  have under {x : ℝ} (hx : 0 ≤ x) (h : T / 2 ^ 67 ≤ x ^ 2) : T / 2 ^ 67 ≤ x * √(T / 2 ^ 67) :=
    (Real.mul_self_sqrt (by linarith)).ge.trans (mul_le_mul_of_nonneg_right (Real.sqrt_le_iff.2 ⟨hx, h⟩) (Real.sqrt_nonneg _))
  have short (m l mem) : (List.length l : ℝ) ≤ T / 2 ^ 67 * 2 ^ 133 := (length m l mem).trans (by linarith)
  rcases le_total (2 ^ 59) T with long | brief
  · have := under zero_le_one (by linarith)
    apply N.guesses_le_of_table A (by linarith) le_rfl short (by linarith) (by linarith) Table.large_suffices <;> push_cast [leak] <;> linarith
  · have := under (x := 1 / 16) (by norm_num) (by linarith)
    apply N.guesses_le_of_table A (by linarith) le_rfl short (by linarith) (by linarith) Table.small_suffices <;> push_cast [leak] <;> linarith

variable (runs : P.runs ≤ 696) (short : len P.Messages ≤ 2 ^ 60) (fails : (P.batch.pr fun B => ¬P.Accepts B) ≤ 1 / 250) {I : Implementation P}
  (admissible : I.Admissible)
include runs short fails admissible

/-! ## The unrolled machines -/

theorem quantum_machine (bits : k ≤ 261) (pos : 1 ≤ T) (small : T ≤ 2 ^ 62) (sessions : n ≤ min T (2 ^ 32))
    (M : QuantumMachine G k (Fin n → I.Transcript) n) (table : M.accesses + M.table.used ≤ T)
    (bounded : M.Bounded T T (25 * 2 ^ 69 * T + 6 * 2 ^ 113) (2 ^ 45 * T + 23 * 2 ^ 113)) :
    I.advantage (M.strategy .classical) ≤ 0.99 * T / 2 ^ 62 := by
  obtain ⟨-, queries, gates, wires⟩ := bounded
  obtain ⟨few, hn⟩ := le_min_iff.1 sessions
  have square : T ^ 2 ≤ 2 ^ 62 * T := sq T ▸ Nat.mul_le_mul_right T small
  have simulated := (M.simulated_logged (c := 425) bits (by omega) le_rfl table).mono (bound' := 57 * 2 ^ 69 * T + 105 * 2 ^ 113)
    (by rw [Machine.size]; omega)
  obtain ⟨pos, small, queries, square⟩ : (1 : ℝ) ≤ T ∧ (T : ℝ) ≤ 2 ^ 62 ∧ (M.queries : ℝ) ≤ T ∧ (T : ℝ) ^ 2 ≤ 2 ^ 62 * T := by
    exact_mod_cast And.intro pos (And.intro small (And.intro queries square))
  have as (T' S : ℝ) (above : T ≤ T') (low : 2 ^ 32 ≤ T') (high : T' ≤ 2 ^ 62) (seen : n ≤ S) :=
    simulated.advantage_le runs short fails (by norm_num) I admissible hn seen (N.hardToDetect low high) (queries.trans above) (by linarith)
      (by positivity) (by linarith) (by push_cast; linarith) (by push_cast; linarith)
  rcases le_total (T : ℝ) (2 ^ 32) with brief | long
  · linarith only [as _ T brief le_rfl (by norm_num) (Nat.cast_le.2 few), pos]
  · exact (as _ (2 ^ 32) le_rfl long small (by exact_mod_cast hn)).trans (by ring_nf; linarith only [pos, square])

theorem classical_machine (bits : k ≤ 261) (pos : 1 ≤ T) (small : T ≤ 2 ^ 67) (sessions : n ≤ min T (2 ^ 32))
    (M : ClassicalMachine k (Fin n → I.Transcript) n) (table : M.accesses + M.table.used ≤ T)
    (bounded : M.Bounded T T (6 * 2 ^ 72 * T + 2 ^ 115) M.wires) : I.advantage M.strategy ≤ 0.99 * T / 2 ^ 67 := by
  obtain ⟨-, queries, gates, -⟩ := bounded
  obtain ⟨few, hn⟩ := le_min_iff.1 sessions
  have square : T ^ 2 ≤ 2 ^ 67 * T := sq T ▸ Nat.mul_le_mul_right T small
  have size : (498 : ℝ) * T ^ 2 + 2 * M.steps.length + 2 ^ 12 * (T + M.queries + M.requests) ≤ 28 * 2 ^ 72 * T + 2 ^ 116 := by
    exact_mod_cast (by omega : 498 * T ^ 2 + 2 * M.steps.length + 2 ^ 12 * (T + M.queries + M.requests) ≤ 28 * 2 ^ 72 * T + 2 ^ 116)
  obtain ⟨pos, small, queries⟩ : (1 : ℝ) ≤ T ∧ (T : ℝ) ≤ 2 ^ 67 ∧ (M.queries : ℝ) ≤ T := by exact_mod_cast And.intro pos (And.intro small queries)
  have as (T' S : ℝ) (above : T ≤ T') (low : 2 ^ 32 ≤ T') (high : T' ≤ 2 ^ 67) (seen : n ≤ S) :=
    M.advantage_le_of_bits runs short fails (by norm_num) I admissible hn seen (c := 498) bits (by omega) table (N.hardToGuess low high)
      (queries.trans above) (by linarith) (by push_cast; linarith) (by norm_num)
  rcases le_total (T : ℝ) (2 ^ 32) with brief | long
  · linarith only [as _ T brief le_rfl (by norm_num) (Nat.cast_le.2 few), pos]
  · exact (as _ (2 ^ 32) le_rfl long small (by exact_mod_cast hn)).trans (by ring_nf; linarith only [pos])

/-! ## The processors -/

theorem quantum_processor (E : QuantumProcessor G 260 (I.Transcript × Option Key)) (compact : I.Compact E.format) (pos : 1 ≤ T)
    (few : n ≤ 2 ^ 32) : sessionAdvantage I (E.strategy .classical T n) ≤ (T + E.table.used) / 2 ^ 62 := by
  obtain ⟨total, sum⟩ : ∃ total, T + E.table.used = total := ⟨_, rfl⟩
  have least : (1 : ℝ) ≤ total := by exact_mod_cast (by omega : 1 ≤ total)
  rw [← Nat.cast_add, sum]
  refine sessionAdvantage_le_div (quantum_chance E _) (by omega) (by decide) fun some small => ?_
  refine (compact.quantum_advantage_le (b := 202) (ε := 0.99 * total / 2 ^ 62) runs fails admissible (by decide) ⟨pos, by omega⟩ ⟨some, few⟩
    fun m sessions M (table : _ ≤ E.table.used) ⟨_, _, _, _⟩ => ?_).trans (by linarith only [least])
  exact N.quantum_machine runs short fails admissible (by decide) (by omega) small (by omega) M (by omega) (by unfold QuantumMachine.Bounded; omega)

theorem classical_processor (E : ClassicalProcessor 260 (I.Transcript × Option Key)) (compact : I.Compact E.format) (pos : 1 ≤ T)
    (few : n ≤ 2 ^ 32) : sessionAdvantage I (E.strategy T n) ≤ (T + E.table.used) / 2 ^ 67 := by
  obtain ⟨total, sum⟩ : ∃ total, T + E.table.used = total := ⟨_, rfl⟩
  have least : (1 : ℝ) ≤ total := by exact_mod_cast (by omega : 1 ≤ total)
  rw [← Nat.cast_add, sum]
  refine sessionAdvantage_le_div (classical_chance E) (by omega) (by decide) fun some small => ?_
  refine (compact.classical_advantage_le (b := 202) (ε := 0.99 * total / 2 ^ 67) runs fails admissible (by decide) ⟨pos, by omega⟩ ⟨some, few⟩
    fun m sessions M (table : _ ≤ E.table.used) ⟨_, _, _, _⟩ => ?_).trans (by linarith only [least])
  exact N.classical_machine runs short fails admissible (by decide) (by omega) small (by omega) M (by omega) (by unfold ClassicalMachine.Bounded; omega)

end EKEX.RunModel.OfEKEX
