import Shared.Cryptography.Ideal.RandomOracle
import OneQuantumParty.NormalForm.Queries
import OneQuantumParty.Examples.BlackBox

/-!
# Checks on the definition of a quantum machine

Remark 7.2 shows that a machine is no stronger than a party of Definition 7.1. Here we check that it is not too weak. It
can run any quantum query algorithm, and a classical query gives it a value that Eve cannot find without a query.
-/

noncomputable section
namespace OneQuantumParty
open Matrix Shared.Quantum Cryptography Announce
open scoped Kronecker
variable {X Y M K : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [AddCommGroup Y] [Fintype M]
  [Fintype K]

/-! ## Quantum queries -/

/-- Apply `U`, and then carry out the `r` queries of `A` that follow the first `t`. -/
theorem exists_computation (A : QueryAlgorithm (X × Y) K) (r t : ℕ) {U : Op (Memory X Y A.Work)} (hU : IsUnitary U) :
    ∃ c : Computation (Memory X Y A.Work) K, c.queries = r ∧ ∀ H ψ a, U *ᵥ ψ = A.state (standardOracle H) t →
      (c.run (quantumQuery H) a (ketbra ψ ψ)).trace.re =
        outcomeProb (A.state (standardOracle H) (t + r)) (A.output · = a) := by
  induction r generalizing t U with
  | zero =>
    refine ⟨.last _ ((isInstrument_observe A.output).comp_channel hU.isChannel), rfl, fun H ψ a same => ?_⟩
    simp only [Computation.run, observe, conj_ketbra, same, trace_ketbra_self, outcomeProb_eq_normSq, Complex.ofReal_re,
      add_zero]
  | succ r ih =>
    obtain ⟨c, queries, run⟩ := ih (t + 1) (A.step_isUnitary t)
    have valid := isInstrument_kraus (K := fun o : Option K => o.elim U fun _ => 0) (by simpa [IsIsometry] using hU)
    refine ⟨.step _ valid c, congrArg (· + 1) queries, fun H ψ a same => ?_⟩
    simp only [Computation.run, Option.elim, Matrix.zero_mul, zero_add, quantumQuery, conj_ketbra, same]
    rw [run H _ a (A.state_succ _ t).symm, add_assoc, add_comm 1]

/-- A machine can compute its key by any quantum query algorithm, with the same number of queries. -/
theorem Machine.exists_of_queryAlgorithm [Nonempty M] (A : QueryAlgorithm (X × Y) K) :
    ∃ B : Machine X Y M K, B.AtMost A.queries ∧
      ∀ H t a, ((B.key t).run (B.query H) a B.start).trace.re = A.prob (standardOracle H) (· = a) := by
  obtain ⟨c, queries, run⟩ := exists_computation A A.queries 0 isUnitary_one
  refine ⟨{ Work := A.Work
            start := ketbra A.start A.start
            start_isDensity := A.start_isState.isDensity
            queriesClassically := false
            message := fun _ => .last _ (isInstrument_observe fun _ => Classical.arbitrary M)
            key := fun _ => c }, fun _ => ⟨Nat.zero_le _, queries.le⟩, fun H _ a => ?_⟩
  exact (run H A.start a (by simp)).trans (by rw [zero_add]; rfl)

/-! ## Classical queries -/

theorem classicalQuery_mixture {ι : Type} [Fintype ι] (H : X → Y) (w : ι → ℝ) (x : ι → X) :
    classicalQuery H (mixture w fun i => ((x i, 0), ())) = mixture w fun i => ((x i, H (x i)), ()) := by
  have measured (ρ : Op (Memory X Y Unit)) (y : X) : proj (fun z : Memory X Y Unit => z.1.1 = y) * ρ *
      proj (fun z : Memory X Y Unit => z.1.1 = y) = observe (·.1.1) y ρ := by rw [observe, conjTranspose_proj]
  rw [classicalQuery, ← quantumQuery_mixture]
  simp only [measured, observe_mixture]
  simp only [mixture]
  rw [Finset.sum_comm]
  simp [← Finset.sum_smul]

/-- The key is the value at the point `x`, which is read by a classical query. -/
@[reducible] def reader [Nonempty M] (x : X) : Machine X Y M Y where
  Work := Unit
  start := mixture (fun _ : Unit => 1) fun _ => ((x, 0), ())
  start_isDensity := by simpa [mixture] using (isState_ket _).isDensity
  queriesClassically := true
  message _ := .last _ (isInstrument_observe fun _ => Classical.arbitrary M)
  key _ := .step _ (isInstrument_observe fun _ => none) (.last _ (isInstrument_observe fun z => z.1.2))

open Classical in
theorem prob_readers [Nonempty M] (x : X) (H : X → Y) (E : Event M Y) :
    (⟨reader x, reader x, 0, fun _ => .alice⟩ : QuantumProtocol X Y M Y).prob H E =
      if E [] (H x) (H x) then 1 else 0 := by
  simp only [QuantumProtocol.prob, QuantumProtocol.probFrom, Computation.run, Machine.query, ite_true, observe_mixture,
    classicalQuery_mixture, reduceCtorEq, ite_false, mixture_zero, zero_add, trace_mixture]
  rw [Finset.sum_eq_single (H x) (fun a _ other => by simp [other.symm]) (by simp),
    Finset.sum_eq_single (H x) (fun b _ other => by simp [other.symm]) (by simp)]
  simp

/-- Both parties read the same point. Their keys always agree. One query breaks this protocol, and none does not. -/
theorem exists_broken_iff_query [Nonempty M] (hY : 2 ≤ Fintype.card Y) (x : X) :
    ∃ P : QuantumProtocol X Y M Y, P.HasClassicalParty ∧ P.AtMost 1 ∧ P.queries = 2 ∧
      agreement P.prob = 1 ∧ Broken P.prob 1 0 ∧ ¬Broken P.prob 0 (1 / 4) := by
  have agree : agreement (⟨reader x, reader x, 0, fun _ => .alice⟩ : QuantumProtocol X Y M Y).prob = 1 := by
    simp [agreement, prob_readers]
  refine ⟨_, .inl rfl, ⟨fun _ => ⟨Nat.zero_le _, le_rfl⟩, fun _ => ⟨Nat.zero_le _, le_rfl⟩⟩, rfl, agree,
    fun party => ⟨fun _ => .query x, fun _ => by simp [QueryAlg.query, QueryAlg.AtMost], ?_⟩, fun broken => ?_⟩
  · cases party <;> simp [agree, success, prob_readers, Party.key, QueryAlg.query, QueryAlg.run]
  · obtain ⟨eve, idle, wins⟩ := broken .alice
    obtain ⟨k, guess⟩ : ∃ k, eve [] = .ret k := by
      cases h : eve [] with
      | ret k => exact ⟨k, rfl⟩
      | ask => simpa [h, QueryAlg.AtMost] using idle []
    have lucky := pr_randomOracle_forall_eq (Q := X) {()} (x := fun _ => x) (by simp) fun _ => k
    have two : (2 : ℝ) ≤ Fintype.card Y := by exact_mod_cast hY
    have half : 1 / (Fintype.card Y : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le two_pos two
    simp only [agree, success, prob_readers, Party.key, guess, QueryAlg.run, ← Law.pr_eq, eq_comm (a := k)] at wins
    simp only [Finset.mem_singleton, forall_const, Finset.card_singleton, pow_one] at lucky
    linarith

/-- Condition (a) of Definition 11.1 can hold with `c = 1` and a classical party. So it is condition (b) that fails in
Corollary 11.2. -/
theorem exists_correct : ∃ P : ProtocolFamily, (∀ κ, (P.protocol κ).HasClassicalParty) ∧
    ∀ f κ, (P.prob f κ fun _ a b => a = b) = 1 :=
  ⟨{ size κ := κ + 1
     size_poly := by fun_prop
     protocol κ := ⟨reader ⟨Fin.last _, 0⟩, reader ⟨Fin.last _, 0⟩, 0, fun _ => .alice⟩
     queries_le κ := ⟨fun _ => ⟨Nat.zero_le _, Nat.le_add_left 1 κ⟩, fun _ => ⟨Nat.zero_le _, Nat.le_add_left 1 κ⟩⟩
     messages_le _ := Nat.zero_le _ },
    fun _ => .inl rfl, fun _ _ => (prob_readers ..).trans (ite_eq_left rfl)⟩

end OneQuantumParty
