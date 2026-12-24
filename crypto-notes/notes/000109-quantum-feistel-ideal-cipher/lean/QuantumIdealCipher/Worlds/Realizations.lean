import QuantumIdealCipher.Worlds.Interfaces

/-! # Four worlds

Between the real world and the ideal world of the theorems there are two more, in which a compressed oracle stands in
for the random one. This file defines the probability that a distinguisher accepts in each of the four, and proves the
two outer steps: `real` is close to `compressedReal`, and `compressedIdeal` is close to `ideal`. Both are cases of
`abs_sub_served_le`, so all that has to be checked is that the circuits of a world do what its interfaces should. -/

noncomputable section
namespace QuantumIdealCipher
open Matrix Shared.Quantum Compressed
open scoped Kronecker
set_option synthInstance.maxSize 2048

/-- A construction of the theorems, seen as the network `net` on words of `n` bits. -/
structure Network.Realization (net : Network) (n : ℕ) : Type 1 where
  /-- The points and answers of the primitive, and those of the cipher. -/
  {X Y X' Y' : Type}
  /-- The part of a query to the primitive that is not a word. -/
  {Z : Type}
  [fintypeX : Fintype X] [decidableEqX : DecidableEq X]
  [fintypeY : Fintype Y] [decidableEqY : DecidableEq Y] [groupY : AddCommGroup Y]
  [fintypeX' : Fintype X'] [decidableEqX' : DecidableEq X']
  [fintypeY' : Fintype Y'] [decidableEqY' : DecidableEq Y'] [groupY' : AddCommGroup Y']
  [fintypeZ : Fintype Z] [decidableEqZ : DecidableEq Z]
  con : Construction X Y X' Y'
  request : Z → net.roundShape.Request
  /-- The primitive is a random choice of the network's rounds. -/
  rounds : Interface net.roundShape n request con.primitive
  /-- The target is an ideal cipher with the network's keys and blocks. -/
  cipher : Interface net.cipherShape n id con.target
  /-- The construction computes the network. -/
  builds : ∀ F, con.build (rounds.function F) = cipher.function F.cipher

namespace Network.Realization

attribute [instance] fintypeX decidableEqX fintypeY decidableEqY groupY fintypeX' decidableEqX' fintypeY' decidableEqY'
  groupY' fintypeZ decidableEqZ

variable {net : Network} {n s t : ℕ} (R : net.Realization n)

/-- An algorithm with one interface for the rounds and one for the cipher. -/
abbrev Distinguisher : Type 1 := QueryAlgorithm ((R.X × R.Y) ⊕ (R.X' × R.Y')) Bool

variable {C W : Type} [Fintype C] [DecidableEq C] [Fintype W] [DecidableEq W]
  (answer : net.roundShape.Request → OracleCircuit net.cipherShape C (net.roundShape.Port ⊕ W))
  (start : Ket (OwnRegisters net.cipherShape C W n)) (D : R.Distinguisher)

/-- The real world: random rounds, and the network built from them. -/
def real : ℝ :=
  R.con.primitive.ex fun F => D.acceptance (either (standardOracle F) (standardOracle (R.con.build F)))

variable (s) in
/-- The real world, with the rounds kept by a compressed oracle of `s` cells. -/
def compressedReal : ℝ :=
  (renamed D (R.rounds.registers.sumCongr R.cipher.registers)).probAgainst
    ((realWorld net s R.request id).oracle (serverStart s (ket (default, 0)))) (· = true)

variable (s) in
/-- The ideal world, with the cipher kept by a compressed oracle of `s` cells. -/
def compressedIdeal : ℝ :=
  (renamed D (R.rounds.registers.sumCongr R.cipher.registers)).probAgainst
    ((idealWorld s (fun z => answer (R.request z)) id).oracle (serverStart s start)) (· = true)

/-- The simulator whose calls are the circuits `answer`, beside the cipher `O` that it queries. -/
abbrev simulated (O : Oracle net.cipherShape (Word n)) : StatefulOracle ((R.X × R.Y) ⊕ (R.X' × R.Y')) :=
  (circuitOracle R.rounds.registers (fun z => answer (R.request z)) start O).beside
    (standardOracle (R.cipher.function O))

/-- The ideal world: an ideal cipher, and the simulator whose calls are the circuits `answer`. -/
def ideal : ℝ :=
  (unif (Oracle net.cipherShape (Word n))).ex fun O => D.probAgainst (R.simulated answer start O) (· = true)

/-! ## Compressing the rounds -/

/-- The rounds `F` beside their network. -/
abbrev honest (F : Oracle net.roundShape (Word n)) : StatefulOracle ((R.X × R.Y) ⊕ (R.X' × R.Y')) :=
  (memoryless (standardOracle (R.rounds.function F))).beside (standardOracle (R.cipher.function F.cipher))

theorem isValid_honest (F : Oracle net.roundShape (Word n)) : (R.honest F).IsValid :=
  (isValid_memoryless (isUnitary_standardOracle (R.rounds.function F))).beside
    (isUnitary_standardOracle (R.cipher.function F.cipher))

theorem real_eq :
    R.real D = (unif (Oracle net.roundShape (Word n))).ex fun F => D.probAgainst (R.honest F) (· = true) := by
  rw [real, R.rounds.law_eq]
  simp only [R.builds, acceptance_either_eq_probAgainst]

/-- **The first step.** A query to the network makes `2r` queries to the rounds, and the table needs two cells for each
of these. -/
theorem real_close (room : 2 * (D.queries * (2 * net.r)) ≤ s) :
    |R.real D - R.compressedReal s D| ≤ s * queryError net.roundShape s n := by
  let idle (_ : Unit) : OwnRegisters net.roundShape (Unit × net.roundShape.Request) (Fin net.r) n :=
    blankRequest (default, 0)
  have relays (F) := R.rounds.actsOn (ι := idle) fun z x _ =>
    OracleCircuit.relay_computes F (R.request z) x (default, 0)
  have evaluates (F) := R.cipher.actsOn (ι := idle) fun z x _ => Evaluation.circuit_computes F z x
  have one_le : 1 ≤ 2 * net.r := by
    have := net.bounds
    omega
  rw [real_eq]
  refine abs_sub_served_le (T := fun z => .relay (R.request z)) (T' := Evaluation.circuit) (fun _ => one_le)
    (fun z => (Evaluation.queries_circuit z).le) (isState_ket (default, 0)) _ R.isValid_honest (fun F => ?_) D room
  refine ⟨fun _ => (default, 0), fun _ _ _ => rfl, fun _ => by simp, fun _ => ?_⟩
  exact (relays F).eitherCall (evaluates F)

/-! ## Compressing the cipher -/

variable {answer start}

theorem isValid_simulated (state : IsState start) (O : Oracle net.cipherShape (Word n)) :
    (R.simulated answer start O).IsValid :=
  (isValid_circuitOracle _ _ state O).beside (isUnitary_standardOracle _)

/-- **The last step**, for a simulator that makes at most `t` queries in a call. -/
theorem ideal_close (state : IsState start) (queries : ∀ request, (answer request).queries ≤ t) (pos : 1 ≤ t)
    (room : 2 * (D.queries * t) ≤ s) :
    |R.compressedIdeal s answer start D - R.ideal answer start D| ≤ s * queryError net.cipherShape s n := by
  rw [abs_sub_comm]
  refine abs_sub_served_le (t := t) (T := fun z => (answer (R.request z)).place (besideRequest _ C _)) (T' := .relay)
    (fun z => (OracleCircuit.queries_place ..).trans_le (queries _)) (fun _ => pos) state _
    (R.isValid_simulated state) (fun O => ?_) D room
  refine ⟨id, Function.injective_id, fun _ => rfl, fun _ => ?_⟩
  have simulates := (actsOn_callWith_besideRequest O fun z => answer (R.request z)).trans
    (.submatrix _ (R.rounds.registers.prodCongr (.refl _)))
  exact ActsOn.eitherCall simulates (R.cipher.actsOn fun _ _ _ => OracleCircuit.relay_computes ..)

/-! ## The advantage -/

theorem abs_real_sub_ideal_le_one (state : IsState start) : |R.real D - R.ideal answer start D| ≤ 1 := by
  have mean {T : Type} (μ : Law T) {S : T → StatefulOracle _} (valid : ∀ t, (S t).IsValid) :
      0 ≤ μ.ex (fun t => D.probAgainst (S t) (· = true)) ∧ μ.ex (fun t => D.probAgainst (S t) (· = true)) ≤ 1 :=
    ⟨μ.ex_nonneg _ fun _ => D.probAgainst_nonneg ..,
      (μ.ex_mono fun t => D.probAgainst_le_one (valid t) _).trans (μ.ex_const 1).le⟩
  have real_mem : 0 ≤ R.real D ∧ R.real D ≤ 1 := R.real_eq D ▸ mean _ R.isValid_honest
  have ideal_mem : 0 ≤ R.ideal answer start D ∧ R.ideal answer start D ≤ 1 := mean _ (R.isValid_simulated state)
  exact abs_sub_le_of_nonneg_of_le real_mem.1 real_mem.2 ideal_mem.1 ideal_mem.2

/-- If a simulator behaves like the circuits `answer` up to an error `η`, then the advantage against it is larger by at
most `η`. -/
theorem advantage_le_of_near {simulator : (R.X' → R.Y') → StatefulOracle (R.X × R.Y)} {D : R.Distinguisher} {η : ℝ}
    (near : ∀ O,
      |D.probAgainst ((simulator (R.cipher.function O)).beside (standardOracle (R.cipher.function O))) (· = true) -
        D.probAgainst (R.simulated answer start O) (· = true)| ≤ η) :
    R.con.advantage simulator D ≤ |R.real D - R.ideal answer start D| + η := by
  refine (abs_sub_le (R.real D) (R.ideal answer start D) _).trans (add_le_add le_rfl ?_)
  rw [R.cipher.law_eq, abs_sub_comm]
  exact Law.abs_ex_sub_le_const _ near

/-- Circuits whose queries come at fixed times are a simulator in the sense of the theorems. -/
theorem exists_simulator (T : CircuitFamily net.cipherShape C (net.roundShape.Port ⊕ W) net.roundShape.Request)
    (state : IsState start) : ∃ S : Simulator (R.X × R.Y) (R.X' × R.Y'), S.queries = T.queries ∧
      ∀ D, R.con.advantage (fun E => S.withOracle (standardOracle E)) D = |R.real D - R.ideal T.given start D| := by
  let T' : CircuitFamily net.cipherShape C (net.roundShape.Port ⊕ W) R.Z := T.map (Option.map (· ∘ R.request))
  have given : T'.given = fun z => T.given (R.request z) := by
    funext z
    simp [T', CircuitFamily.given, Function.comp_def]
  obtain ⟨S, count, same⟩ := R.cipher.exists_simulator R.rounds.registers T' state
  refine ⟨S, ?_, fun D => ?_⟩
  · simp [count, T', CircuitFamily.queries, List.countP_map, Function.comp_def]
  · rw [Construction.advantage, R.cipher.law_eq]
    simp only [same]
    rw [given]
    rfl

end Network.Realization

/-! ## No queries at all -/

namespace Construction
variable {X Y X' Y' : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [AddCommGroup Y]
  [Fintype X'] [DecidableEq X'] [Fintype Y'] [DecidableEq Y'] [AddCommGroup Y'] (con : Construction X Y X' Y')

/-- A distinguisher who makes no queries has no advantage. -/
theorem advantage_eq_zero {simulator : (X' → Y') → StatefulOracle (X × Y)} (state : ∀ E, IsState (simulator E).start)
    {D : QueryAlgorithm ((X × Y) ⊕ (X' × Y')) Bool} (none : D.queries = 0) : con.advantage simulator D = 0 := by
  have blind (S : StatefulOracle _) (state : IsState S.start) :
      D.probAgainst S (· = true) = outcomeProb D.start (D.output · = true) := by
    rw [QueryAlgorithm.probAgainst, none, D.jointState_zero]
    simpa only [and_true, outcomeProb_true, state.normSq_eq, mul_one] using
      outcomeProb_tensor D.start S.start (D.output · = true) fun _ => True
  rw [advantage, Law.ex_congr _ fun F => (acceptance_either_eq_probAgainst ..).trans (blind _ (isState_ket ())),
    con.target.ex_congr fun E => blind ((simulator E).beside _) (state E)]
  simp only [Law.ex_const, sub_self, abs_zero]

theorem indifferentiable_zero (blank : X' × Y') (perCall : ℕ) {ε : ℝ} (nonneg : 0 ≤ ε) :
    con.Indifferentiable 0 perCall ε := by
  obtain ⟨idle, none⟩ : ∃ S : Simulator (X × Y) (X' × Y'), S.queries = 0 :=
    ⟨{ Memory := Unit, start := ket (blank, ()), start_isState := isState_ket _, queries := 0
       step := fun _ => 1, step_isUnitary := fun _ => isUnitary_one }, rfl⟩
  refine ⟨idle, by omega, fun D few => le_of_eq_of_le ?_ nonneg⟩
  exact con.advantage_eq_zero (fun _ => idle.start_isState) (Nat.le_zero.1 few)

end Construction
end QuantumIdealCipher
