import ThreeXors.Statements.PostQuantumInFull
import ThreeXors.PostQuantum.TwoDefinitionsOfGates
import ThreeXors.PostQuantum.FixingAnswers.WorstCase

/-! # The hint problem as a game

A case of the hint problem consists of a circuit and its hidden bits. If the problem has no quantum solver, then some
distribution of cases is a hard game. Gates that keep this game hard do not solve the problem either. -/

noncomputable section
namespace ThreeXors.PostQuantum.FixingAnswers
open Complexity Cryptography Shared.Quantum Bridges

/-- The description of a circuit with n inputs and t inner wires, and n hidden bits. -/
abbrev HintCase (n t : ℕ) : Type := Str (4 * (n + t + n * n) ^ 2) × Str n

/-- An instance: the description, and two labels of n bits for each hidden bit. -/
abbrev HintInput (n t : ℕ) : Type := Fin (4 * (n + t + n * n) ^ 2) ⊕ Fin n × Fin 2 × Fin n → F2

variable {n t : ℕ}

/-- The random instance of a case. The label that a hidden bit selects is computed by the circuit, and the other is
uniform. -/
def hintSample (i : HintCase n t) : Law (HintInput n t) :=
  law (α := HintInput n t) fun z : Fin n → Fin 2 → Str n => InFull.hintInstance (n := n) (s := t) i.1 i.2 z

/-- The solver has to find the first hidden bit. -/
def hintAnswer (i : HintCase n t) : F2 := nth (k := n) i.2 0

/-- The hint problem on a distribution of cases that is hard for quantum circuits, if there is one. -/
def hintGame (Q : Set QGate) (advice : Advice) (n t s : ℕ) : Law (HintInput n t × Set F2) :=
  averageCase hintSample hintAnswer <| Classical.epsilon fun π : Law (HintCase n t) =>
    QHard Q advice (averageCase hintSample hintAnswer π) ((s + 1) ^ 26) (1 / 2 + 2 * (1 / s))

/-- Instances and cases are written in polynomially many bits. -/
theorem hint_problem_is_small {B : ℕ} (small : n + t < B) :
    len (HintInput n t) ≤ 9 * B ^ 4 ∧ Few (HintCase n t) (9 * B ^ 4) := by
  have wires : n + t + n * n ≤ B * B := by nlinarith
  have description : (n + t + n * n) ^ 2 ≤ B ^ 4 := (Nat.pow_le_pow_left wires 2).trans_eq (by ring)
  have rest : n + t + n * n ≤ (n + t + n * n) ^ 2 := Nat.le_self_pow two_ne_zero _
  have input : len (HintInput n t) = 4 * (n + t + n * n) ^ 2 + n * (2 * n) := by simp
  have bit : Few F2 1 := .of_card_le (Nat.card_zmod 2).le
  exact ⟨by linarith, ((bit.pi _).prod (bit.pi _)).mono (by rw [Nat.card_fin, Nat.card_fin]; omega)⟩

/-- If the hint problem has no quantum solver of size S and the gates keep its game hard, then it has no solver of cost
Z with these gates. -/
theorem not_hintSolved {G : GateSet} {Q : Set QGate} {advice : Advice} (hQ : toffoliHadamard ⊆ Q) {s S Z : ℕ}
    (input : len (HintInput n t) ≤ s) (cases : Few (HintCase n t) s) (pos : 0 < Z) (finer : 3 * Z < s)
    (large : (s + 1) ^ 37 ≤ S) (keeps : KeepsGameHard G Q advice (hintGame Q advice n t s) ((s + 1) ^ 26) s)
    (unsolved : ¬HintHasSolver Q advice n t S) :
    ¬ExtraGates.HintSolved G n t Z := by
  have spos : (0 : ℝ) < s := Nat.cast_pos.2 (by omega)
  -- Without a quantum solver, the problem is hard in the worst case.
  have worst : HardInWorstCase (hintSample (n := n) (t := t)) hintAnswer Q advice ((s + 1) ^ 37) (1 / s) := by
    intro A small
    have le : s ≤ S := s.le_succ.trans ((Nat.le_self_pow (by omega) _).trans large)
    have weaker : (1 : ℝ) / 2 + 1 / S ≤ 1 / 2 + 1 / s := by linarith [one_div_le_one_div_of_le spos (Nat.cast_le.2 le)]
    by_contra solves
    exact unsolved ⟨A, small.mono large, fun g x => weaker.trans (not_lt.1 fun fails => solves ⟨(g, x), fails⟩)⟩
  -- So its game is hard for quantum circuits, and stays hard with the gates.
  have stays := keeps _ (Classical.epsilon_spec (exists_hard_average hQ (by omega) cases input worst))
  -- Then a solver with these gates has a case in which its advantage is at most 3/s, which is below 1/Z.
  rintro ⟨r, A, small, solves⟩
  obtain ⟨i, fails⟩ := exists_hard_case stays (unif (Fin (r + 1))) (A := fun ω (y : HintInput n t) => (A ω y () : F2))
    fun ω => ((hasCircuit_unit_iff_hasCircWith fun y : HintInput n t => (A ω y () : F2)).1 (small ω)).mono (by omega)
  have coins := (describes_finRange (r + 1)).pairs (((describes_bits n).tuples_unif 2).tuples_unif n)
  have wins : ((1 / 2 + 1 / (Z : ℚ) : ℚ) : ℝ) ≤ 1 / 2 + 2 * (1 / s) + 1 / s :=
    (Rat.cast_le.2 (solves i.1 i.2)).trans ((coins.prob_eq _).trans_le fails)
  have gap : (3 : ℝ) * (1 / s) < 1 / Z := by
    rw [mul_one_div, div_lt_div_iff₀ spos (Nat.cast_pos.2 pos), one_mul]
    exact_mod_cast finer
  push_cast at wins
  linarith

end ThreeXors.PostQuantum.FixingAnswers
