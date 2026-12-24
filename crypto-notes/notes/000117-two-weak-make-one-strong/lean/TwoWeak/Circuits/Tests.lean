import TwoWeak.Circuits.Access
import Shared.Quantum.Circuits.Oracles
import Shared.Quantum.Queries.PolynomialMethod

/-! # Acceptance probabilities of circuits: range, mixtures, continuity and degree -/

noncomputable section
namespace TwoWeak.Access
open Equiv Matrix Shared.Quantum
variable {Name G α ι : Type} [Fintype ι] [DecidableEq ι] {A : Access Name G} {s s' Q Q' n ℓ : ℕ} {p : G → ℝ}

/-- A circuit of two-qubit gates and oracle gates on the qubits `ι`. -/
abbrev Circuit (A : Access Name G) (ι : Type) : Type := QOracleCircuit (gatesOn 2) (fun a => Fin (A.arity a)) ι

theorem Circuit.isUnitary (unitary : A.HasUnitaryOracles) (C : A.Circuit ι) (g : G) : IsUnitary (C.op (A.oracle g)) :=
  QOracleCircuit.isUnitary_op (invertibleGates_gatesOn 2).unitary (unitary g) C

/-- The qubits of a distinguisher may have any names. -/
theorem isTest_circuit (C : A.Circuit ι) {σ : Ket (ι → Bool)} (unit : IsState σ) (i : ι) (size : C.length + Fintype.card ι ≤ s)
    (few : C.queries ≤ Q) : A.IsTest s Q fun g => outcomeProb (C.op (A.oracle g) *ᵥ σ) (· i = true) := by
  let number := Fintype.equivFin ι
  let e := number.trans (Equiv.emptySum Empty _).symm
  let D : AdvisedCircuit A.arity := ⟨⟨_, C.relabel e.toEmbedding, ⟨fun _ => e i, fun _ _ _ => rfl⟩⟩, σ ∘ renameBits number,
    (normSq_comp_equiv σ _).trans unit⟩
  have start : inputState Empty.elim D.advice = fun y => σ (y ∘ e) := funext fun y => by
    rw [inputState, Subsingleton.elim (y ∘ Sum.inl) Empty.elim, ket_self, one_mul]
    rfl
  refine ⟨.pure D, fun D' mem => ?_, fun g => ?_⟩
  · obtain rfl : D' = D := by simpa using mem
    simpa [D, OracleCircuitAlgorithm.size] using ⟨size, few⟩
  · rw [Law.ex_pure, AdvisedCircuit.acceptance, OracleCircuitAlgorithm.probWithAdvice, start, QOracleCircuit.op_relabel,
      onWires_equiv_mulVec]
    exact (outcomeProb_comp_equiv _ _ (renameBits e)).symm

theorem isTest_zero (pos : 0 < s) : A.IsTest s Q fun _ => 0 := by
  simpa [QOracleCircuit.op, zeros, outcomeProb_ket] using
    isTest_circuit (A := A) (s := s) (Q := Q) [] isState_zeros () (by simp; omega) (Nat.zero_le _)

namespace IsTest

/-- What holds for single circuits and is kept by mixtures holds for all distinguishers. -/
protected theorem induction {P : (G → ℝ) → Prop} (h : A.IsTest s Q p)
    (circuit : ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (C : A.Circuit ι) (σ : Ket (ι → Bool)) (i : ι), IsState σ →
      C.length + Fintype.card ι ≤ s → C.queries ≤ Q → P fun g => outcomeProb (C.op (A.oracle g) *ᵥ σ) (· i = true))
    (mixture : ∀ (α : Type) (μ : Law α) (f : α → G → ℝ), (∀ a ∈ μ.support, P (f a)) → P fun g => μ.ex (f · g)) : P p := by
  obtain ⟨choice, small, accepts⟩ := h
  rw [funext accepts]
  exact mixture _ choice (fun D g => D.acceptance (A.oracle g)) fun D hD =>
    circuit _ D.circuit (inputState Empty.elim D.advice) (D.output ()) ((isState_ket _).sideBySide D.advice_isState)
      (by simpa [OracleCircuitAlgorithm.size] using (small D hD).1) (small D hD).2

theorem mono (h : A.IsTest s Q p) (size : s ≤ s') (few : Q ≤ Q') : A.IsTest s' Q' p :=
  h.imp fun _ h => ⟨fun D hD => ⟨(h.1 D hD).1.trans size, (h.1 D hD).2.trans few⟩, h.2⟩

protected theorem congr {p' : G → ℝ} (h : A.IsTest s Q p) (same : ∀ g, p g = p' g) : A.IsTest s Q p' := funext same ▸ h

protected theorem ex (μ : Law α) {f : α → G → ℝ} (h : ∀ a ∈ μ.support, A.IsTest s Q (f a)) :
    A.IsTest s Q fun g => μ.ex (f · g) := by
  have : Nonempty (Law (AdvisedCircuit A.arity)) := let ⟨a, ha⟩ := μ.support_nonempty; let ⟨ρ, _⟩ := h a ha; ⟨ρ⟩
  choose! choice small accepts using h
  exact ⟨μ.bind choice, fun D hD => let ⟨a, ha, hD⟩ := Law.mem_support_bind.1 hD; small a ha D hD,
    fun g => μ.ex_congr_support fun a ha => accepts a ha g⟩

theorem size_pos (h : A.IsTest s Q p) : 0 < s :=
  h.induction (P := fun _ => 0 < s) (fun _ _ _ _ _ i _ size _ => (Fintype.card_pos_iff.2 ⟨i⟩).trans_le (le_of_add_le_right size))
    fun _ μ _ each => μ.support_nonempty.elim each

theorem mem_Icc (h : A.IsTest s Q p) (unitary : A.HasUnitaryOracles) (g : G) : p g ∈ Set.Icc 0 1 :=
  h.induction (P := fun p => p g ∈ Set.Icc 0 1)
    (fun _ _ _ C _ _ unit _ _ => ⟨outcomeProb_nonneg _ _,
      ((Circuit.isUnitary unitary C g).isState_mulVec unit).outcomeProb_le_one _⟩)
    fun _ μ _ each => ⟨μ.const_le_ex_support fun a ha => (each a ha).1, μ.ex_le_const_support fun a ha => (each a ha).2⟩

theorem one_sub (h : A.IsTest s Q p) (unitary : A.HasUnitaryOracles) : A.IsTest (s + 1) Q fun g => 1 - p g := by
  refine h.induction (P := fun p => A.IsTest (s + 1) Q fun g => 1 - p g) (fun ι _ _ C σ i unit size few => ?_)
    fun _ μ _ each => by simpa only [Law.ex_sub, Law.ex_const] using IsTest.ex μ each
  have flip : Function.Involutive fun y : ι → Bool => Function.update y i (!y i) := fun y => by simp
  let not : PlacedGate (gatesOn 2) ι :=
    ⟨.not, ⟨by decide, invertibleGates_reversibleGates.unitary _ not_mem_reversibleGates⟩, wire₁ i⟩
  refine (isTest_circuit (C ++ [.gate not]) unit i (by simp; omega) (by simpa using few)).congr fun g => ?_
  rw [← ((Circuit.isUnitary unitary C g).isState_mulVec unit).outcomeProb_not, ← outcomeProb_comp_equiv _ _ flip.toPerm]
  have flips : not.op = basisMap fun y => Function.update y i (!y i) := onWires_not (wire₁ i)
  rw [QOracleCircuit.op_append, ← mulVec_mulVec, QOracleCircuit.op, QOracleCircuit.op, Matrix.one_mul, flips,
    basisMap_mulVec_of_involutive flip]
  simp [Function.comp_def]

protected theorem continuous [Group G] [TopologicalSpace G] (h : A.IsTest s Q p) (lawful : A.IsLawful) : Continuous p := by
  refine h.induction (P := Continuous) (fun ι _ _ C σ i _ _ _ => ?_) fun _ μ _ each => ?_
  · have operator (C : A.Circuit ι) : Continuous fun g => C.op (A.oracle g) := by
      induction C with
      | nil => exact continuous_const
      | cons gate C ih =>
        rcases gate with gate | ⟨a, w⟩
        · exact ih.matrix_mul continuous_const
        · refine ih.matrix_mul (continuous_matrix fun y x => ?_)
          simp only [onWires, of_apply]
          exact .if_const _ ((lawful.continuous a).matrix_elem _ _) continuous_const
    refine continuous_finsetSum _ fun y _ => ?_
    split_ifs
    exacts [(((continuous_apply y).comp ((operator C).matrix_mulVec continuous_const)).norm.pow 2 :), continuous_const]
  · simp only [Law.ex_eq_sum_support]
    exact continuous_finsetSum _ fun a mem => continuous_const.mul (each a mem)

protected theorem degreeIn {X : Type} {Y : X → Type} {table : G → ∀ x, Y x} (h : A.IsTest s Q p)
    (oracles : ∀ a, DegreeIn table 1 fun g => A.oracle g a) : DegreeIn table (2 * Q) p := by
  refine h.induction (P := DegreeIn table (2 * Q)) (fun ι _ _ C σ i _ _ few => ?_) fun _ μ _ => .ex μ
  have entries (C : A.Circuit ι) : DegreeIn table C.queries fun g => C.op (A.oracle g) := by
    induction C with
    | nil => exact .const _
    | cons gate C ih =>
      rcases gate with gate | ⟨a, w⟩
      · exact (ih.matrix_mul (.const (d := 0) _)).mono (by simp)
      · exact (ih.matrix_mul ((oracles a).map (onWires w) (onWires_add w))).mono (by simp)
  exact (((entries C).mulVec (.const (d := 0) σ)).mono few).outcomeProb _

theorem degreeIn_function {p} (h : (functionAccess n ℓ).IsTest s Q p) : DegreeIn (fun f : Block n → Block ℓ => f) (2 * Q) p :=
  h.degreeIn fun _ => (degreeIn_standardOracle fun f : Block n → Block ℓ => f).map onQubits fun _ _ => rfl

theorem degreeIn_permutation {sides p} (h : (permutationAccess sides n).IsTest s Q p) :
    DegreeIn (fun π : Perm (Block n) => ⇑π) (2 * Q) p := by
  refine h.degreeIn fun _ => ?_
  cases sides
  · exact (degreeIn_standardOracle fun π : Perm (Block n) => ⇑π).map onQubits fun _ _ => rfl
  · let split (z : Block (n + 1) × Block n) : (Bool × Block n) × Block n := ((z.1 0, Fin.tail z.1), z.2)
    refine DegreeIn.map (.matrix fun y x => ?_) onQubits fun _ _ => rfl
    refine ((degreeIn_bothWays fun π : Perm (Block n) => π).matrix_apply (split y) (split x)).congr fun π => if_congr ?_ rfl rfl
    simp [split, Prod.ext_iff, funext_iff (f := y.1), Fin.forall_fin_succ, funext_iff (f := Fin.tail y.1), Fin.tail]

end IsTest

end TwoWeak.Access
