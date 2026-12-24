import AnyHardCode.LargeField.Shapes
import AnyHardCode.LargeField.Solver.Circuit
import AnyHardCode.LargeField.Solver.Counters
import AnyHardCode.Protocol.Sessions
import AnyHardCode.Statements

/-! # The reduction as a circuit

We write the solver, the eavesdropper and the circuit for graph isomorphism out as one circuit, with the code and the
number of steps built in. If that number is enormous, a table of all the answers is small enough instead. -/

noncomputable section
namespace AnyHardCode
open Complexity Cryptography

namespace LargeField

/-- The size of a table that has an answer for every code. -/
def tableSize (s : Shape) : ℕ := (3 * (s.p ^ s.n) ^ s.n + 2) * (s.n ^ 2 * Nat.clog 2 s.p)

/-- No code is harder than that. -/
theorem exists_table (K : CircuitModel) {s : Shape} (x : s.Code) : ∃ f, K.HasSize f (tableSize s) ∧ Solves x f := by
  refine ⟨fun x' => .pure (Classical.epsilon (Unmasks x x')), K.mono (K.classical (.pure (.table _))) (le_of_eq ?_),
    fun x' copy => le_trans (by norm_num) (ite_eq_left (Classical.epsilon_spec copy)).ge⟩
  simp [tableSize, Fintype.card_congr Matrix.of.symm]
  ring

/-- The input of the solver: the code, the copy and the number of steps. -/
abbrev Challenge : Type := Σ s : Shape, s.Code × s.Code × Binary ℕ

/-- What is built into the circuit: the code and the number of steps. -/
abbrev BuiltIn : Type := Σ s : Shape, s.Code × Counter (tableSize s)

/-- It has polynomial length. -/
theorem BuiltIn.exists_le_pow {b : BuiltIn → ℕ} (h : PBound enc b) : ∃ C, ∀ a, b a ≤ a.1.p ^ C := by
  have hn : PTime enc Shape.n := Shape.ptime_n .self
  have hp : PTime enc Shape.p := Shape.ptime_p .self
  have table : BTime enc tableSize :=
    (((BTime.const 3).mulNat ((hp.btime.powNat hn).powNat hn)).addNat (.const 2)).mulNat (PTime.btime (by ptime))
  obtain ⟨b', hb', le⟩ := PBound.exists_forall_le (e := enc) h (Bounded.prod (by ptime) (Counter.bounded table))
  exact (Shape.exists_le_pow hb').imp fun C le' a => (le a).trans (le' a.1)

/-- The solver as a circuit: Eve and a polynomial for each step, and the circuit for graphs once. -/
theorem exists_circuit (K : CircuitModel) {M : ∀ i : Challenge, Solver i.1.Code} (uniform : Solver.IsUniform M)
    (few : ∀ i, (M i).vertices ≤ 3 * (i.1.n * i.1.p) ^ 2) :
    ∃ C : ℕ, ∀ (s : Shape) (x : s.Code) E S G, ∀ N ≤ tableSize s, K.Runs E S → IsoCircuit (3 * (s.n * s.p) ^ 2) G →
      ∃ iso, K.HasSize (Y := s.Code) (fun x' : s.Code => (M ⟨s, x, x', ⟨N⟩⟩).run E iso N) ((N + 1) * (S + s.p ^ C) + G) := by
  have input := uniform.comp (fun p : Σ a : BuiltIn, a.1.Code => ⟨p.1.1, p.1.2.1, p.2, p.1.2.2.1⟩) (by polytime)
  obtain ⟨size, polynomial, circuit⟩ := Solver.IsUniform.exists_circuit (O := fun a : BuiltIn => a.1.Code)
    (M := fun a (x' : a.1.Code) => M ⟨a.1, a.2.1, x', a.2.2.1⟩) (V := fun a => 3 * (a.1.n * a.1.p) ^ 2) input K
    (by polytime) (by polytime) (by polytime) fun _ _ => few _
  obtain ⟨C, le⟩ := BuiltIn.exists_le_pow polynomial
  exact ⟨C, fun s x E S G N short runs graph =>
    (circuit ⟨s, x, ⟨N⟩, short⟩ E S G N runs graph).imp fun _ whole => K.mono whole (by grw [le])⟩

end LargeField

namespace Statements.MachineReduction
variable {P : (Σ s : Shape, s.Code) → BitAgreement}

/-- An eavesdropper who is any kind of circuit gives a circuit of the same kind that solves the code. -/
theorem exists_circuit (reduction : MachineReduction P) (K : CircuitModel) :
    ∃ C : ℕ, ∀ (s : Shape) (x : s.Code) (E : Eve) (S G : ℕ) (η : ℝ), 1 ≤ S → 0 < η → K.Runs E S → η ≤ E.advantage (P ⟨s, x⟩) →
      IsoCircuit (3 * (s.n * s.p) ^ 2) G → ∃ f T, K.HasSize f T ∧ Solves x f ∧ T ≤ S * s.p ^ C / η ^ 2 + G := by
  obtain ⟨C, M, uniform, few, solves⟩ := reduction
  obtain ⟨C', circuit⟩ := LargeField.exists_circuit K uniform few
  refine ⟨C + C' + 2, fun s x E S G η gates pos runs advantage graph => ?_⟩
  set N := ⌈s.p ^ C / η ^ 2⌉₊
  have three := s.three_le_p
  have steps : (N + 1 : ℝ) ≤ s.p * (s.p ^ C / η ^ 2) := by
    have one : 1 ≤ s.p ^ C / η ^ 2 := (one_le_div (by positivity)).2 <|
      (pow_le_one₀ pos.le (advantage.trans (E.advantage_le _))).trans (mod_cast Nat.one_le_pow _ _ (by omega))
    have : (3 : ℝ) ≤ s.p := mod_cast three
    nlinarith [Nat.ceil_lt_add_one (zero_le_one.trans one)]
  have step : S + s.p ^ C' ≤ s.p * (S * s.p ^ C') := by
    have := Nat.one_le_pow C' s.p (by omega)
    exact le_trans (by nlinarith) (Nat.mul_le_mul_right _ three)
  suffices ∃ f, K.HasSize f ((N + 1) * (S + s.p ^ C') + G) ∧ Solves x f by
    refine this.imp fun f ⟨size, solves⟩ => ⟨_, size, solves, ?_⟩
    grw [step]
    push_cast
    grw [steps]
    exact le_of_eq (by ring)
  rcases le_total N (LargeField.tableSize s) with short | long
  · obtain ⟨iso, size⟩ := circuit s x E S G N short runs graph
    exact ⟨_, size, solves s x E η pos advantage iso N (Nat.le_ceil _)⟩
  · obtain ⟨f, size, solves⟩ := LargeField.exists_table K x
    exact ⟨f, K.mono size (by linarith [Nat.le_mul_of_pos_right (N + 1) (Nat.add_pos_left gates (s.p ^ C'))]), solves⟩

/-- So the reduction for circuits follows from the reduction by a machine. -/
theorem circuitReduction (reduction : MachineReduction P) : CircuitReduction P :=
  (reduction.exists_circuit .randomized).imp fun _ circuit s x S G η ⟨gates, pos, E, size, advantage⟩ graphs hard =>
    let ⟨f, T, size, solves, small⟩ := circuit s x E S G η gates pos size.runs advantage (graphs _ le_rfl)
    (hard f T size solves).not_ge small

end Statements.MachineReduction
end AnyHardCode
