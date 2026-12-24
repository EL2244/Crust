import EkexMemory.Statements.Sanity
import EkexMemory.Statements.Fingerprints
import EkexMemory.Dialogue.Main
import EkexMemory.Program
import EkexMemory.Program.Walk
import EkexMemory.Run.Numbers
import EkexMemory.Run.Efficient
import EKEX.Sanity.AnyOrder
import EKEX.Sanity.BlindSolver
import EKEX.Sanity.PlainEncoding
import EKEX.Sanity.ProcessorGame
import EKEX.Sessions.Quantum.Programs
import EKEX.Size.Messages
import Shared.Quantum.Circuits.Measuring

/-! # Tests of the definitions -/

namespace EkexMemory
open Complexity EKEX Shared.Quantum
set_option synthInstance.maxSize 2000

/-- The bits of a batch determine its messages. -/
theorem Parameters.faithful_messages (P : Parameters) : Faithful P.protocol.Messages :=
  have := P.schedule.faithful_past 53 P.last
  have : Faithful (Cosets (P.n P.last)) := faithful_writtenAs fun ⟨_, _⟩ ⟨_, _⟩ h => by simpa using h
  (inferInstance : Faithful (Fin P.runs → P.View))

theorem plainEncodingAdmissible : PlainEncodingAdmissible :=
  @exists_plain_implementation _ eKEX402.faithful_messages (eKEX402_valid.few.trans (by decide)) eKEX402_valid.len_messages

theorem instancesExist : InstancesExist := fun N k P mem _ =>
  have all : ∀ t ∈ triples, 2 * t.2.1 ≤ t.1 := by decide +kernel
  (Geometry.mem_support_randomCode ((all (N, k, P) mem).trans (Fintype.card_fin N).ge)).1

theorem echelonIsCanonical : EchelonIsCanonical := fun _ _ C _ => ⟨fun h => h.2 ▸ h.1.echelon_eq.symm, fun h => h ▸ echelon_spec C⟩

/-- The assumption is not false for a silly reason: at each of the 88 sizes, a solver that does not look at its instance fails. -/
theorem blind_solver_fails {G : GateSet} {N k P : ℕ} (listed : (N, k, P) ∈ triples) (A : Solver G 53 N) (blind : A.Blind) :
    A.success k < 1 / 2 :=
  blind.success_lt ((by decide +kernel : ∀ t ∈ triples, 2 * t.2.1 ≤ t.1 ∧ 1000 ≤ t.1 ∧ t.1 ≤ 2 ^ 14 ∧ 305 ≤ t.2.1) _ listed)

/-- With enough gates, a solver looks the permutation up in a table. -/
theorem exists_perfect_solver (G : GateSet) (N : ℕ) : ∃ A : Solver G 53 N, ∀ H X π, solves A H X π = 1 := by
  classical
  letI := Fintype.ofFinite (Idx (Code 53 (Fin N) × Code 53 (Fin N)))
  let answer (x : Idx (Code 53 (Fin N) × Code 53 (Fin N)) → Bool) : Equiv.Perm (Fin N) :=
    Classical.epsilon fun π => ∃ X : Code 53 (Fin N), x = wiresOf (X, X.restrict π)
  obtain ⟨A, _, -, rfl, runs⟩ := hasQCircuit_pure (advice := .classical) (Watching.universal G) (HasCirc.table fun x => wiresOf ⇑(answer x))
  refine ⟨⟨A.ancillas, A.circuit.map .gate, A.output⟩, fun H X π => ?_⟩
  obtain ⟨Y, same⟩ := Classical.epsilon_spec (p := fun π' : Equiv.Perm (Fin N) =>
    ∃ Y : Code 53 (Fin N), wiresOf (X, X.restrict π) = wiresOf (Y, Y.restrict π')) ⟨π, X, rfl⟩
  obtain ⟨rfl, right⟩ := Prod.mk.inj (wiresOf_injective same)
  simp only [solves, OracleCircuitAlgorithm.prob, OracleCircuitAlgorithm.probWithAdvice, QOracleCircuit.op_map_gate]
  refine (runs _ fun output => ∃ π' : Equiv.Perm (Fin N), output = wiresOf (⇑π') ∧ X.restrict π' = X.restrict π).symm.trans ?_
  rw [Law.pr_pure]
  exact ite_eq_left ⟨_, rfl, right.symm⟩

/-- The hypothesis of `FingerprintsWork` can be met, apart from the bound on the gates. -/
theorem exists_inverter (G : GateSet) (N k c : ℕ) : ∃ A : Solver G 53 N, IsInverter A k c fun _ => True :=
  (exists_perfect_solver G N).imp fun _ wins =>
    ⟨(Law.pr_eq_zero _ fun _ => not_not.2 trivial).trans_le (by norm_num), fun _ _ _ _ => trivial, fun H X π _ _ => by rw [wins]; norm_num⟩

/-- The assumption is about the number of gates: it fails if there are enough of them. -/
theorem large_solver_wins (G : GateSet) (N k : ℕ) : ∃ P, ¬PCE G 53 N k P := by
  obtain ⟨A, wins⟩ := exists_perfect_solver G N
  refine ⟨A.gates, fun hard => absurd (hard A Nat.lt_two_pow_self.le) (not_lt.2 ?_)⟩
  have : A.success k = 1 :=
    (Law.ex_congr _ fun H => (Law.ex_congr _ fun X => (Law.ex_congr _ (wins H X)).trans (Law.ex_const _ _)).trans (Law.ex_const _ _)).trans
      (Law.ex_const _ _)
  rw [this]; norm_num

/-- How often the first dialogue comes out open although Bob asked. -/
theorem pr_first_opened (M : ℕ) (a : Bool) :
    ((valuesOfRun (ZMod 53) strategy M a).pr fun r => (r.1.2 0).map (·.2) = some (.opened true)) =
      1494 / 4096 * if a then 2469 / 4096 else 1 - 1 / 53 * (1 - 1876 / 4096) := by
  classical
  obtain ⟨ask, c, o₁, o₀, same, asks⟩ : ∃ ask c o₁ o₀, strategy = .node ⟨false, 1876, 2469⟩ ask c o₁ o₀ ∧ ask .nothing = 1494 :=
    ⟨_, _, _, _, rfl, rfl⟩
  have values : Chance.value 1494 = 1494 / 4096 ∧ Chance.value 1876 = 1876 / 4096 ∧ Chance.value 2469 = 2469 / 4096 := by decide +kernel
  simp only [valuesOfRun_eq, Law.pr_eq, Law.ex_bind, Law.ex_map, script, same, Strategy.ex_play_node, recite, Fin.cons_zero, Option.map_some,
    Law.ex_const, lineTalk, Topic.ex_endings _ _ _ (accident_mem _), ex_coin_rat (Chance.nonneg _) (Chance.le_one _)]
  cases a <;> simp [Topic.opens, Topic.force, accident_eq, asks, values]

/-- What is overheard does depend on Alice's bit. It is only on the runs that end in agreement that it does not. -/
theorem overheard_depends_on_bit (M : ℕ) :
    (valuesOfRun (ZMod 53) strategy M false).map Prod.fst ≠ (valuesOfRun (ZMod 53) strategy M true).map Prod.fst := fun same => by
  have := congrArg (Law.pr · fun o => (o.2 0).map (·.2) = some (.opened true)) same
  simp only [Law.pr_map, pr_first_opened] at this
  norm_num at this

/-- A quantum processor breaks the protocol in which Bob sends his bits, with either kind of address. -/
theorem either_addressing_breaks_leaky (G : GateSet) : ∃ Q : QuantumProcessor G 260 (Leaky.implementation.Transcript × Option Key),
    Q.table.used = 0 ∧ ∀ addressing, sessionAdvantage Leaky.implementation (Q.strategy addressing 1043 1) = 1 / 2 := by
  obtain ⟨E, plain, -, table, wins⟩ := Leaky.exists_breaker
  obtain ⟨Q, same, -, runs⟩ := plain.exists_quantum G
  exact ⟨Q, same ▸ table, fun addressing => (congrArg _ (funext₂ (runs addressing 1043 1))).trans wins⟩

/-- Alice may search for Bob's string in any order. -/
theorem programExists_any_order : ∃ I₀ : Implementation eKEX402.protocol, ∀ first mem,
    let I : Implementation _ := { I₀ with first := first, first_mem := mem }
    I.Admissible ∧ I.TwoParty 834 (2 ^ 97) ∧ I.FewQueries (2 ^ 87) ∧ I.Decodable (2 ^ 87) ∧ I.meanBytes ≤ 402 * 10 ^ 9 := by
  obtain ⟨I, ⟨short, efficient, joint, c⟩, twoParty, few, decodable, bytes⟩ := programExists
  refine ⟨I, fun first mem => ⟨⟨short, efficient, joint, c.played, c.ideal, c.agree, c.stops_rarely⟩, ?_, few, decodable, le_trans (le_of_eq ?_) bytes⟩⟩
  · have same : ({ I with first := first, first_mem := mem } : Implementation _).sent = I.sent := funext fun o => by cases o <;> rfl
    unfold Implementation.TwoParty at twoParty ⊢
    rw [same]
    exact twoParty
  simp only [Implementation.meanBytes, Implementation.randomSession, ex_law]
  exact Law.ex_congr _ fun x => congrArg (fun n : ℕ => (n : ℝ) * len I.Record / 8) (I.length_records_first first mem ..)

end EkexMemory
