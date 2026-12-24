import PermutablePRP.Quantum.LazySampling.Rules
import PermutablePRP.Quantum.Tests

/-! # A quantum circuit can play a random oracle to a quantum attacker whose queries are classical -/

noncomputable section
namespace PermutablePRP
open Complexity Cryptography Matrix Shared.Quantum Shared.Quantum.Interactive

/-- A quantum circuit is played step by step. At a query, the question is measured, the Boolean circuit `T` works out the answer
with `t` queries of its own, and the answer is written back. -/
theorem LazySampling.plays_steps {gates : Set QGate} (contains : toffoliHadamard ⊆ gates) {Q R Y Z : Type} [DecidableEq Q] [Bits Q]
    [Finite Q] [Faithful Q] [Bits R] [Bits Y] [Bits Z] {n q t w : ℕ} {T : Str q → QueryAlg Q R Y} (hT : Stepwise w t (Str q) T)
    {read : Y → Z} (wires : IsProj read) (room : n + len Y + q + t * len R < w) (out : Fin n)
    (steps : List (OracleStep gates q Z n)) : ∃ samples ≤ steps.length * t, Plays gates w
      (fun O (_ : Unit) ψ => runSteps (fun x => read ((T x).run O)) steps ψ fun φ => outcomeProb φ fun z => z out = true)
      samples (steps.length * (t + 4)) := by
  induction steps with
  | nil => exact ⟨0, Nat.zero_le _, (Plays.qubit out).mono (Nat.zero_le _)⟩
  | cons step steps ih =>
    obtain ⟨samples, few, rest⟩ := ih
    simp only [List.length_cons, Nat.succ_mul steps.length]
    cases step with
    | gate g => exact ⟨samples, by omega, (rest.gate (by omega) g).mono (by omega)⟩
    | query question answer =>
      have written := (rest.compute contains (by simp) (IsProj.const (α := Y) ()).hasCirc).write contains (by omega) answer wires
      have answered := written.stepwise contains (by omega) hT (by simp; omega)
      exact ⟨samples + t, by omega, (answered.measure contains (by omega) question).mono (by omega)⟩

/-- A circuit `sim` answers the queries of the attacker `A`, with the help of a second oracle. That oracle can be sampled
lazily, at a polynomial cost. -/
theorem QuantumAttacker.playsLazily {gates : Set QGate} (universal : Universal gates) (advice : Advice) :
    ∃ e : ℕ, ∀ {q r c z : ℕ} {Q R : Type} [Bits Q] [Finite Q] [Faithful Q] [Bits R]
      (A : QuantumAttacker gates advice q (Str r) Unit 1) {sim : (Q → R) → Str q → Str r}, HasOracleCirc sim c →
      A.size + c + q + r + len Q + len R + 2 ≤ z →
      (Tests.quantum universal advice).PlaysLazily (fun O => A.prob (sim O) () 1) (z ^ e) (z ^ e) := by
  classical
  refine ⟨13, fun {q r c z Q R} _ _ _ _ A sim circ large => ?_⟩
  obtain ⟨t, ht, T, hT, run⟩ := circ.exists_stepwise
  have width : len (Idx Q → F2) = len Q := by simp [card_idx]
  have width' : len (Idx (Str r) → F2) = r := by simp [card_idx]
  rw [size] at large
  have product {a b : ℕ} (ha : a ≤ z) (hb : b ≤ z) : a * b ≤ z ^ 2 := (Nat.mul_le_mul ha hb).trans_eq (sq z).symm
  have : z ≤ z ^ 2 := Nat.le_self_pow two_ne_zero z
  have : z ^ 2 ≤ z ^ 3 := Nat.pow_le_pow_right (by omega) (by omega)
  have : t * len R ≤ z ^ 2 := product (by omega) (by omega)
  obtain ⟨samples, few, plays⟩ := LazySampling.plays_steps universal.contains (hT.mono (by omega : c ≤ 3 * z ^ 3))
    (read := fun (v : Idx (Str r) → F2) (i : Fin r) => v ⟨i, ()⟩) (.pi fun i => .apply (ι := Idx (Str r)) ⟨i, ()⟩) (by omega)
    (A.output 0) A.steps
  have few : samples ≤ z ^ 2 := few.trans (product (by omega) (by omega))
  -- The play starts from the empty log.
  obtain ⟨F, test, same⟩ := plays.write universal.contains (by omega) A.input .id 0
    ((Nat.mul_le_mul (by omega : _ ≤ z ^ 2) (by omega : _ ≤ 3 * z)).trans_eq (by ring))
  obtain ⟨D, small, accepts⟩ := (test.comp universal.contains (f := fun ρ : Fin samples → R => ((), Fin.elim0, ρ))
    (((IsProj.const _).prodMk ((IsProj.const _).prodMk .id)).hasCirc (s := 0))).exists_hasQCirc universal.unitary A.allowed
  refine ⟨samples, few.trans (Nat.pow_le_pow_right (by omega) (by omega)), _, ⟨D, small.mono ?_, rfl⟩, fun μ => ?_⟩
  · have : A.steps.length * (t + 4) ≤ 2 * z ^ 2 := (Nat.mul_le_mul (by omega : _ ≤ z) (by omega : _ ≤ 2 * z)).trans_eq (by ring)
    have : 22 * (3 * z ^ 3) * (A.steps.length * (t + 4) + 1) ≤ 198 * z ^ 5 :=
      (Nat.mul_le_mul_left _ (by omega : _ ≤ 3 * z ^ 2)).trans_eq (by ring)
    have : samples * len R ≤ z ^ 3 := Nat.mul_le_mul few (by omega)
    have : z ^ 3 ≤ z ^ 5 := Nat.pow_le_pow_right (by omega) (by omega)
    have : 2 ^ 8 * z ^ 5 ≤ z ^ 13 := (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega : 2 ≤ z) 8)).trans_eq (by ring)
    simp only [len_prod, len_fun, len_unit, Fintype.card_fin]
    omega
  · have accepted (ψ : Fin A.qubits → Bool) : (∀ j, ψ (A.output j) = decide ((1 : Str 1) j = 1)) ↔ ψ (A.output 0) = true := by
      simp [Fin.forall_fin_one]
    simp only [accepts, ← same, LazySampling.replay, run, prob, accepted]
    rw [Law.iid, ← Law.pi_map_comp (fun _ : Idx Q → F2 => μ) Faithful.inj]
    rfl

end PermutablePRP
