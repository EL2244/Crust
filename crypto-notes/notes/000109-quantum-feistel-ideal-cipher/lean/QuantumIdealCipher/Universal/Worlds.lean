import QuantumIdealCipher.Universal.Measuring
import QuantumIdealCipher.Square.AllQueries
import QuantumIdealCipher.Worlds.Realizations

/-! # The four worlds, when the interface is measured

As in `Worlds.Realizations`, each of the two worlds of the theorem is close to its version with a compressed oracle. Now
the distinguisher measures her interfaces, and the simulator runs a different circuit in each call. -/

noncomputable section
namespace QuantumIdealCipher
open Matrix Shared.Quantum Compressed
open scoped Kronecker
set_option synthInstance.maxSize 2048
variable {σ : Shape} {s n t : ℕ} {Q Q' Z Z' P P' C W : Type} [Fintype Q] [DecidableEq Q] [Fintype Q'] [DecidableEq Q']
  [Fintype Z] [DecidableEq Z] [Fintype Z'] [DecidableEq Z'] [Fintype P] [DecidableEq P] [Fintype P'] [DecidableEq P']
  [Fintype C] [DecidableEq C] [Fintype W] [DecidableEq W]

/-! ## Any world of circuits -/

section
variable (T : ℕ → Z → OracleCircuit σ (C × σ.Request) (P ⊕ W)) (T' : Z' → OracleCircuit σ (C × σ.Request) (P' ⊕ W))
  (start : Ket (OwnRegisters σ C W n)) (e : Q ≃ Registers Z P n) (e' : Q' ≃ Registers Z' P' n)

/-- Up to the names of the registers, `S` and `U` are the two interfaces that run the circuits `T j` and `T'` with the
oracle `O`. -/
inductive RunsCircuits (O : Oracle σ (Word n)) (S : StatefulOracle Q) (U : Op Q') : Prop
  | intro (ι : S.Memory → OwnRegisters σ C W n) (injective : ι.Injective) (valid : S.IsValid) (unitary : IsUnitary U)
      (starts : ∀ m, start (ι m) = S.start m)
      (first : ∀ j, ActsOn (callWith O (T j)) (Prod.map e fun m => blankRequest (ι m)) (S.call j))
      (second : ActsOn (callWith O T') (Prod.map e' fun m => blankRequest (ι m)) (U ⊗ₖ 1))

variable {T T' start e e'} (state : IsState start) (D : QueryAlgorithm (Q ⊕ Q') Bool)
include state

theorem RunsCircuits.measuredAcceptance_eq {O S U} (h : RunsCircuits T T' start e e' O S U) :
    measuredAcceptance D S U = measuredProb (renamed D (e.sumCongr e')) (basisMap blankRequest *ᵥ start)
      fun j => eitherCall (callWith O (T j)) (callWith O T') := by
  obtain ⟨ι, injective, valid, unitary, starts, first, second⟩ := h
  have label : (Sum.isLeft : Q ⊕ Q' → Bool) = Sum.isLeft ∘ e.sumCongr e' := funext fun q => by cases q <;> rfl
  rw [measuredProb_eq_acceptance, measuredAcceptance_eq_acceptance, label]
  symm
  refine Experiment.Renames.acceptance_eq D Sum.isLeft (ι := fun m => blankRequest (ι m)) ⟨?_, ?_, ?_⟩ ?_ ⟨?_, ?_⟩
  · exact blankRequest_injective.comp injective
  · exact fun m => (basisMap_mulVec_image blankRequest_injective _ _).trans (starts m)
  · exact fun l => ((first (l.count true)).eitherCall second :)
  · exact Experiment.isValid_counting (valid.beside unitary)
  · exact (isIsometry_basisMap blankRequest_injective).isState_mulVec state
  · exact fun l => isUnitary_eitherCall (isUnitary_callWith O (T (l.count true))) (isUnitary_callWith O T')

/-- For a random oracle, such a world is close to the one that runs the circuits with the compressed oracle. -/
theorem measured_served_le {S : Oracle σ (Word n) → StatefulOracle Q} {U : Oracle σ (Word n) → Op Q'}
    (runs : ∀ O, RunsCircuits T T' start e e' O (S O) (U O)) (queries : ∀ j z, (T j z).queries ≤ t)
    (queries' : ∀ z, (T' z).queries ≤ t) (room : 2 * (D.queries * t) ≤ s) :
    |(unif (Oracle σ (Word n))).ex (fun O => measuredAcceptance D (S O) (U O)) -
      (Experiment.ofWorlds (serverStart s start) fun l =>
        ⟨fun z => (T (l.count true) z).serve s, fun z => (T' z).serve s⟩).acceptance
          (renamed D (e.sumCongr e')) Sum.isLeft| ≤ s * queryError σ s n := by
  have sound := Serves.sound_measured (renamed D (e.sumCongr e'))
    (U := fun O j => eitherCall (callWith O (T j)) (callWith O T'))
    (fun j _ => (serves_serve s n (T j) (queries j)).either (serves_serve s n T' queries')) room
    ((isIsometry_basisMap blankRequest_injective).isState_mulVec state)
  rw [← serverStart_eq_tensor, measuredProb_eq_acceptance] at sound
  rw [Law.ex_congr _ fun O => (runs O).measuredAcceptance_eq state D, Experiment.ofWorlds]
  exact sound

end

/-- The simulator that answers its call number `j` with the circuits `sim j`. -/
@[reducible] def sequenceOracle (e : Q ≃ Registers Z P n) (sim : ℕ → Z → OracleCircuit σ C (P ⊕ W))
    (start : Ket (OwnRegisters σ C W n)) (O : Oracle σ (Word n)) : StatefulOracle Q where
  Memory := OwnRegisters σ C W n
  start := start
  call j := (callWith O (sim j)).submatrix (e.prodCongr (.refl _)) (e.prodCongr (.refl _))

theorem isValid_sequenceOracle (e : Q ≃ Registers Z P n) (sim : ℕ → Z → OracleCircuit σ C (P ⊕ W))
    {start : Ket (OwnRegisters σ C W n)} (state : IsState start) (O : Oracle σ (Word n)) :
    (sequenceOracle e sim start O).IsValid :=
  ⟨state, fun j => isUnitary_reindex (isUnitary_callWith O (sim j)) _⟩

/-! ## The worlds of the theorem -/

namespace Network.Realization
variable {net : Network} (R : net.Realization n)
  (answer : ℕ → net.roundShape.Request → OracleCircuit net.cipherShape C (net.roundShape.Port ⊕ W))
  (start : Ket (OwnRegisters net.cipherShape C W n)) (D : R.Distinguisher)

/-- The real world. -/
def measuredReal : ℝ :=
  R.con.primitive.ex fun F => measuredAcceptance D (memoryless (standardOracle F)) (standardOracle (R.con.build F))

variable (s) in
/-- The real world, with the rounds kept by a compressed oracle of `s` cells. -/
def measuredCompressedReal : ℝ :=
  (realExperiment n Bool s R.request).acceptance (renamed D (R.rounds.registers.sumCongr R.cipher.registers)) Sum.isLeft

variable (s) in
/-- The ideal world, with the cipher kept by a compressed oracle of `s` cells. -/
def measuredCompressedIdeal : ℝ :=
  (idealExperiment s (fun l z => answer (l.count true) (R.request z)) start).acceptance
    (renamed D (R.rounds.registers.sumCongr R.cipher.registers)) Sum.isLeft

/-- The ideal world, with the simulator whose call number `j` runs the circuits `answer j`. -/
def measuredIdeal : ℝ :=
  (unif (Oracle net.cipherShape (Word n))).ex fun O =>
    measuredAcceptance D (sequenceOracle R.rounds.registers (fun j z => answer j (R.request z)) start O)
      (standardOracle (R.cipher.function O))

/-- **The first step.** -/
theorem measuredReal_close (room : 2 * (D.queries * (2 * net.r)) ≤ s) :
    |R.measuredReal D - R.measuredCompressedReal s D| ≤ s * queryError net.roundShape s n := by
  let idle (_ : Unit) : OwnRegisters net.roundShape (Unit × net.roundShape.Request) (Fin net.r) n :=
    blankRequest (default, 0)
  have runs (F) : RunsCircuits (C := Unit) (W := Fin net.r) (fun _ z => .relay (R.request z)) Evaluation.circuit
      (ket (default, 0)) R.rounds.registers R.cipher.registers F (memoryless (standardOracle (R.rounds.function F)))
      (standardOracle (R.cipher.function F.cipher)) := by
    have relays := R.rounds.actsOn (ι := idle) fun z x _ => OracleCircuit.relay_computes F (R.request z) x (default, 0)
    have evaluates := R.cipher.actsOn (ι := idle) fun z x _ => Evaluation.circuit_computes F z x
    exact ⟨fun _ => (default, 0), fun _ _ _ => rfl, isValid_memoryless (isUnitary_standardOracle _),
      isUnitary_standardOracle _, fun _ => by simp, fun _ => relays, evaluates⟩
  have sound := measured_served_le (isState_ket _) D runs (fun _ _ => Nat.mul_pos two_pos (NeZero.pos net.r))
    (fun z => (Evaluation.queries_circuit z).le) room
  rw [measuredReal, R.rounds.law_eq]
  simp only [R.builds]
  unfold measuredCompressedReal realExperiment realWorld
  exact sound

variable {answer start}

/-- **The last step**, for a simulator that makes at most `t` queries in a call. -/
theorem measuredIdeal_close (state : IsState start) (queries : ∀ j request, (answer j request).queries ≤ t)
    (pos : 1 ≤ t) (room : 2 * (D.queries * t) ≤ s) :
    |R.measuredCompressedIdeal s answer start D - R.measuredIdeal answer start D| ≤
      s * queryError net.cipherShape s n := by
  have runs (O) : RunsCircuits (fun j z => (answer j (R.request z)).place (besideRequest _ C _)) .relay start
      R.rounds.registers R.cipher.registers O
      (sequenceOracle R.rounds.registers (fun j z => answer j (R.request z)) start O)
      (standardOracle (R.cipher.function O)) := by
    have simulates (j) := (actsOn_callWith_besideRequest O fun z => answer j (R.request z)).trans
      (.submatrix _ (R.rounds.registers.prodCongr (.refl _)))
    exact ⟨id, Function.injective_id, isValid_sequenceOracle _ _ state O, isUnitary_standardOracle _, fun _ => rfl,
      simulates, R.cipher.actsOn fun _ _ _ => OracleCircuit.relay_computes ..⟩
  have sound := measured_served_le state D runs (fun j z => (OracleCircuit.queries_place ..).trans_le (queries j _))
    (fun _ => pos) room
  rw [abs_sub_comm]
  unfold measuredIdeal measuredCompressedIdeal idealExperiment idealWorld
  exact sound

theorem abs_measuredReal_sub_le_one (state : IsState start) :
    |R.measuredReal D - R.measuredIdeal answer start D| ≤ 1 := by
  have real : R.measuredReal D ∈ Set.Icc 0 1 :=
    ex_measuredAcceptance_mem D _ (fun F => isValid_memoryless (isUnitary_standardOracle F))
      fun _ => isUnitary_standardOracle _
  have ideal : R.measuredIdeal answer start D ∈ Set.Icc 0 1 :=
    ex_measuredAcceptance_mem D _ (isValid_sequenceOracle _ _ state) fun _ => isUnitary_standardOracle _
  exact abs_sub_le_of_nonneg_of_le real.1 real.2 ideal.1 ideal.2

theorem measuredReal_of_no_queries (state : IsState start) (none : D.queries = 0) :
    R.measuredReal D = R.measuredIdeal answer start D := by
  rw [measuredReal, measuredIdeal,
    Law.ex_congr _ fun F => measuredAcceptance_of_no_queries D (memoryless _) _ (isState_ket ()) none,
    Law.ex_congr (unif _) fun O => measuredAcceptance_of_no_queries D (sequenceOracle _ _ start O) _ state none,
    Law.ex_const, Law.ex_const]

end Network.Realization
end QuantumIdealCipher
