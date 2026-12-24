import AnyHardCode.Definitions.Quantum
import AnyHardCode.LargeField.Solver.Models
import Shared.Cryptography.Spaces
import Shared.Quantum.Circuits.Attackers

/-! # Quantum attacks

They include the classical ones, and yet a code can be hard for them. -/

namespace AnyHardCode.Examples
open Complexity Cryptography Finset Matrix Shared.Quantum

variable (advice : Advice)

/-- What is broken classically is broken by a quantum circuit, which also has to hold the transcript of `L` bits. -/
theorem quantumBroken_of_broken {P : BitAgreement} {S L : ℕ} {η : ℝ} (broken : Broken P S η) (short : SendsAtMost P L) :
    QuantumBroken advice P (15 * S + 4 * L) η := by
  obtain ⟨gates, pos, E, size, advantage⟩ := broken
  obtain ⟨C, circuit, same⟩ := size.runs L
  refine ⟨by omega, pos, L, by omega, C, (HasRandomCirc.hasQCirc Set.subset_union_left circuit).mono (by simp; omega),
    advantage.trans_eq (congrArg (· - _) (Law.ex_congr_support _ fun a ha => Law.ex_congr_support _ fun b hb => ?_))⟩
  rw [← same _ (mod_cast short a ha b hb)]
  rfl

/-- What is hard for quantum circuits is hard classically. -/
theorem hard_of_quantumHard {F : Type} [Field F] [Bits F] {n : ℕ} {x : Mat F n} {T : ℝ}
    (hard : QuantumHard advice x (13 * T + 6 * len (Mat F n))) : Hard x T := fun f S circuit solves => by
  have := hard f _ (circuit.hasQCirc Set.subset_union_left) solves
  push_cast at this
  linarith

/-- Each gate sets at most three more bits to 1. -/
theorem few_ones {ι : Type} [Fintype ι] [DecidableEq ι] (C : QCircuit standardGates ι) {ψ : Ket (ι → Bool)} {y : ι → Bool}
    (possible : (C.op *ᵥ ψ) y ≠ 0) : ∃ x, ψ x ≠ 0 ∧ #{i | y i} ≤ #{i | x i} + 3 * C.length := by
  induction C generalizing ψ with
  | nil => exact ⟨y, by simpa using possible, le_rfl⟩
  | cons g C ih =>
    obtain ⟨z, after, few⟩ := ih (ψ := g.op *ᵥ ψ) (by rwa [mulVec_mulVec])
    obtain ⟨x, -, term⟩ := exists_ne_zero_of_sum_ne_zero after
    have same : ∀ i ∉ Set.range g.wires, z i = x i := by_contra fun differ => left_ne_zero_of_mul term (ite_eq_right differ)
    have arity : ∀ g ∈ standardGates, g.arity ≤ 3 := by rintro _ ((rfl | rfl | rfl | rfl) | ⟨_, rfl⟩) <;> simp
    have one : #{i | z i} ≤ #{i | x i} + #(univ.map g.wires) :=
      (card_le_card fun i => by have := same i; grind).trans (card_union_le ..)
    exact ⟨x, right_ne_zero_of_mul term, by grw [few, one, card_map, card_fin, arity _ g.mem, List.length_cons]; omega⟩

/-- A long code can be hard for a dull reason, even with quantum advice: a small circuit cannot write down any mask. -/
theorem zero_quantumHard (s : Shape) {T : ℕ} (long : 3 * T < s.n) : QuantumHard advice (0 : s.Code) T := by
  classical
  intro f S circuit solves
  obtain ⟨g, ⟨A, σ, size, -, probability⟩, bits⟩ := hasQCirc_iff.1 circuit
  obtain ⟨h, drawn, ⟨π, mask⟩, -⟩ :=
    Law.pr_pos_iff.1 ((solves 0 ⟨1, ⟨1, by simp [one_apply, eq_comm]⟩, by simp⟩).trans_lt' (by norm_num))
  have possible : 0 < A.probWithAdvice σ (toBools 0) (· = toBools h) := by
    rw [← probability, bits, Law.pr_map]
    exact Law.pr_pos_iff.2 ⟨h, drawn, rfl⟩
  rw [CircuitAlgorithm.probWithAdvice, outcomeProb_eq] at possible
  obtain ⟨y, -, term⟩ := exists_ne_zero_of_sum_ne_zero possible.ne'
  obtain ⟨output, amplitude⟩ := ite_ne_right_iff.1 term
  obtain ⟨x, start, few⟩ := few_ones A.circuit (y := y) (by simpa using amplitude)
  -- At the start only the ancillas can hold a 1.
  have zero (j) : bit j (0 : ZMod s.p) = 0 := by simp [bit]
  have blank : x ∘ Sum.inl = toBools 0 := by_contra fun differ => left_ne_zero_of_mul start (ket_of_ne differ)
  have before : #{i | x i} ≤ #(univ : Finset (Fin A.ancillas)) := card_le_card_of_surjOn .inr fun
    | .inl i, one =>
      absurd ((zero _).symm.trans (of_decide_eq_true ((congrFun blank i).symm.trans (mem_filter.1 one).2))) zero_ne_one
    | .inr j, _ => ⟨j, mem_univ j, rfl⟩
  -- At the end there is a 1 in each row of the mask.
  choose j entry using fun i => Function.ne_iff.1 (Faithful.inj.ne ((mask i _).2 rfl))
  have after : #(univ : Finset (Fin s.n)) ≤ #{i | y i} := card_le_card_of_injOn (fun i => A.output ⟨i, π i, j i⟩)
    (fun i _ => mem_filter.2 ⟨mem_univ _, (congrFun output _).trans
      (decide_eq_true (Fin.eq_one_of_ne_zero _ ((entry i).trans_eq (zero _))))⟩)
    fun i _ j _ same => congrArg Sigma.fst (A.output.injective same)
  simp only [card_fin, CircuitAlgorithm.size] at before after size
  exact Nat.cast_lt.2 (by omega)

end AnyHardCode.Examples
