import EvaluationWithoutOT.OneOracle.Machines
import EvaluationWithoutOT.OneOracle.Games
import EvaluationWithoutOT.Attacks

/-!
# From a distribution of oracles to one oracle (Section 6.2)

Each separation proves two things by counting queries, on average over the oracle: the honest protocols are secure, and
for every protocol there is a record that makes the views independent. This file turns such results into one fixed
oracle, relative to which they hold for polynomial-time machines, uniform or not. There are two steps.

* `Fixing` goes from the average to all but a tiny fraction of the oracles.
* `Machines` takes a union bound over all machines, and builds their free computation into the oracle.
-/

noncomputable section
namespace EvaluationWithoutOT
open Complexity

variable {Addr Req Ans Z α β ι J : Type} [Coded Z] [Readable Z] [Coded α] [Coded β] [Nonempty β] [Countable ι]
  [Countable J] {S : ℕ → Service Addr Req Ans} {T : ℕ → ℕ}
  {honest : ι → ℕ → QueryProtocol (Query Req) (Answer Ans) Z} {games : J → Game (Query Req) (Answer Ans) α β}

variable (S) in
/-- Relative to `O`, each kind of record rules out what it should. -/
structure RecordsRuleOut (O : Oracle) : Prop where
  noOT : Records S Set.univ HasInsiderRecord → NoOT O
  noKeyAgreement : Records S Set.univ HasFinalRecord → NoKeyAgreement O
  noFairCoin : Records S Set.univ HasGrowingRecord → NoFairCoin O

/-- **One oracle** for protocols and adversaries alike. -/
theorem exists_oracle (size : PolySize S) (runs : ∀ i, (sessionsOracle S).Runs Set.univ (honest i))
    (hard : ∀ j, (games j).HardUnderSources S T) :
    ∃ ω O, Typical S ω ∧ Realizes (oracle S ω) O O honest T games ∧ RecordsRuleOut S O := by
  classical
  let goals := [breakTransfer, breakAgreement, biasCoin].filter (Attackable S Set.univ ·)
  obtain ⟨ω, O₁, O₂, typical, real, reached⟩ :=
    (sessionsOracle S).exists_realizes (goals := goals) true (fun _ => rfl) runs (fun j => (hard j).shortInputs)
      (fun j => (hard j).rarelyWon size)
      fun G hG => Attackable.covered (of_decide_eq_true (List.mem_filter.1 hG).2) size
  exact ⟨ω, join O₁ O₂, typical, real,
    fun h => (reached _ (by simp [goals, h.attack_transfer fun _ => trivial])).noOT,
    fun h => (reached _ (by simp [goals, h.attack_agreement fun _ => trivial])).noKeyAgreement,
    fun h => (reached _ (by simp [goals, h.attack_coin fun _ => trivial])).noFairCoin⟩

/-- **Two oracles,** if an insider can make a record only of the protocols that keep to the `allowed` queries, as the
honest ones do. Protocols have the first oracle, and adversaries have both. -/
theorem exists_two_oracles {allowed : Set (Query Req)} (size : PolySize S)
    (runs : ∀ i, (sessionsOracle S).Runs allowed (honest i)) (hard : ∀ j, (games j).HardUnderSources S T)
    (gen : ∀ k, .gen k ∈ allowed) (records : Records S allowed HasInsiderRecord) :
    ∃ ω O₁ O₂, Typical S ω ∧ Realizes (oracle S ω) O₁ (join O₁ O₂) honest T games ∧
      ∀ m P, Protocol.IsEfficient m O₁ P → ¬IsOT m (join O₁ O₂) P := by
  obtain ⟨ω, O₁, O₂, typical, real, reached⟩ :=
    (sessionsOracle S).exists_realizes (goals := [breakTransfer]) false nofun runs (fun j => (hard j).shortInputs)
      (fun j => (hard j).rarelyWon size) (List.forall_mem_singleton.2 ((records.attack_transfer gen).covered size))
  exact ⟨ω, O₁, O₂, typical, real, (reached _ (by simp)).not_isOT⟩

end EvaluationWithoutOT
