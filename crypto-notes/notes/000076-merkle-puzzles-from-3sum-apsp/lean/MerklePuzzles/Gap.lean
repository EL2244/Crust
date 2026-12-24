import MerklePuzzles.Merkle.BruteForce
import MerklePuzzles.Method.Lists
import MerklePuzzles.Models.KeyExchange
import MerklePuzzles.Models.OneWayFunction
import MerklePuzzles.Setting

/-!
# The three links of the proof (Sections 9 and 10)

The protocol is always Merkle's, with the function `Φ` on the tables of some hypergraph.

1. An eavesdropper gives an inverter for `Φ` (`Suitable.invertible_of_eavesdropper`).
2. An inverter lists the false positives of any table (`Invertible.lists`).
3. Comparing the list with a count of the candidates reveals the solutions (`Lists.decide`).

The first two do not depend on the problem, and are joined here. The third needs a way to cut an instance into pieces
and to count the candidates, which `Sums` and `Graphs` supply. Here it is the hypothesis `ListingSolves`.
-/

noncomputable section
namespace MerklePuzzles
open Filter

-- Instance search finds the sizes of whole messages.
set_option synthInstance.maxSize 2000

variable [Scale] {J P : ℕ → Type} {C : Type}
  [∀ N, AddCommGroup (J N)] [∀ N, Fintype (J N)] [∀ N, Numbered (J N)] [∀ N, Stored (J N)] [∀ N, Written (J N)]
  [∀ N, AddCommGroup (P N)] [∀ N, Fintype (P N)] [∀ N, Numbered (P N)] [∀ N, Stored (P N)]
  [Fintype C] [Inhabited C] [Numbered C] [Stored C]
  (H : ∀ N, Hypergraph (J N) C (P N)) (q : ℕ → ℕ) [∀ N, Fact (q N).Prime]

/-- What a family of problems has to supply. If the false positives of a table on `H`, for fingerprints with `n ^ j`
possible values, could be listed at the cost `n ^ L`, then the problems could be solved at the cost `n ^ t`. -/
def ListingSolves (problems : Set (ℕ → Problem)) (j L t : ℝ) : Prop :=
  ∀ (_ : Model) (κ : ℕ → ℕ) [Param κ] [Small κ] [Grows (fun N => q N ^ κ N) j] (good : Filter ℕ),
    Lists H q κ good L → ∀ Q ∈ problems, Solvable good t Q

/-- What it gets in return. -/
structure Gap (problems : Set (ℕ → Problem)) (τ μ E : ℝ) : Prop where
  merkle : ∃ protocol,
    Implements scale protocol (fun N => (H N).protocol (q N) (scale N)) ∧ HasGap scale protocol problems τ μ E
  keyExchange : GivesKeyExchange scale problems τ E
  oneWayFunction : GivesOneWayFunction scale problems τ E

namespace Affordable
variable {H q} {problems : Set (ℕ → Problem)} {a j e x L t τ μ E : ℝ} (h : Affordable H q a j)
include h

/-- The second and the third link: **an inverter solves the problems.** -/
theorem inverter_solves (solves : ListingSolves H q problems j L t) [model : Model] {good : Filter ℕ}
    (large : good ≤ atTop) (le : a ≤ e) (inverter : Invertible (publicFunction H q) good e x)
    (fits : e + (Fintype.card C + 1) * x ≤ L) : ∀ Q ∈ problems, Solvable good t Q := by
  classical
  cases h.ready model
  have lists := inverter.lists large (h.computable model).isLocal ⟨h.positions.grows.mono le⟩
  exact solves model _ good (lists.mono fits)

/-- All three links: the protocol works, and **an eavesdropper solves the problems.** -/
theorem analysed (solves : ListingSolves H q problems j L t) (le : a ≤ e) (pos : 0 < x)
    (fits : e + 4 * x + (Fintype.card C + 1) * (12 * x) ≤ L) :
    Analysed (fun N => merkle (publicFunction H q N) (listLength J N) (repetitions N)) problems a e x t := by
  let _ := circuitsAndPrograms
  cases h.ready circuitsAndPrograms with | mk _ function
  obtain ⟨alice, bob, aliceBit⟩ := merkle_cost (T := listLength J) function
  refine ⟨alice, bob, aliceBit, .infer, (suitable H q).error, le, fun Q problem model _ eve cost good large wins => ?_⟩
  cases h.ready model with | mk _ function
  have inverter := (suitable H q).invertible_of_eavesdropper function large le pos cost wins
  exact h.inverter_solves solves large (by linarith) inverter fits Q problem

/-- The same with the one-way function in place of the protocol. -/
theorem givesOneWayFunction (solves : ListingSolves H q problems j L t) (le : a ≤ e) (pos : 0 < x)
    (fits : e + (Fintype.card C + 1) * (4 * x) ≤ L) (lt : a < μ) (one : 1 ≤ E) (weaker : μ * E < e)
    (faster : t < τ) : GivesOneWayFunction scale problems τ E := by
  let _ := circuitsAndPrograms
  cases h.ready circuitsAndPrograms with | mk _ function
  obtain ⟨drawing, evaluating⟩ := manyValues_cost function
  refine givesOneWayFunction_of_reduction drawing evaluating .infer
    (fun Q problem model attacker cost good large wins => ?_) lt one weaker faster pos
  cases h.ready model with | mk _ function
  have inverter := (suitable H q).invertible_of_attacker function large le pos cost wins
  exact h.inverter_solves solves large le inverter fits Q problem

/-- **The gap.** If listing at the cost `n ^ L` would solve the problems faster than assumed, then the parties
work at any cost `M` above `n ^ a`, and are safe from attackers of any cost `M ^ E` below `n ^ L`. -/
theorem gap (solves : ListingSolves H q problems j L t) (lt : a < μ) (one : 1 ≤ E) (gap : μ * E < L) (faster : t < τ) :
    Gap H q problems τ μ E := by
  let _ := circuitsAndPrograms
  cases h.ready circuitsAndPrograms with | mk nonneg _
  -- The attacker may cost `n ^ e` and have the success `n ^ (-x)`. Repeating her uses up the room between `e` and `L`.
  obtain ⟨e, weaker, room⟩ := exists_between gap
  have le : a ≤ e := by linarith [le_mul_of_one_le_right (nonneg.trans lt.le) one]
  have classes : (0 : ℝ) ≤ Fintype.card C := Nat.cast_nonneg _
  have calls : (0 : ℝ) < 12 * Fintype.card C + 16 := by linarith
  obtain ⟨x, pos, fits⟩ : ∃ x > 0, x * (12 * Fintype.card C + 16) = L - e :=
    ⟨_, div_pos (sub_pos.2 room) calls, div_mul_cancel₀ _ calls.ne'⟩
  have analysed := h.analysed solves le pos (by linarith)
  exact {
    merkle := analysed.implement .infer .infer .infer lt one weaker faster pos
    keyExchange := analysed.givesKeyExchange .infer .infer .infer lt one weaker faster pos
    oneWayFunction :=
      h.givesOneWayFunction solves le pos (by linarith [mul_nonneg pos.le classes]) lt one weaker faster }

/-- **The limit of the gap.** An eavesdropper who can afford to try all the `n ^ j` hyperedges breaks the protocol. -/
theorem broken (le : a ≤ j) (lt : j < e) :
    BrokenAt scale (fun N => (H N).protocol (q N) (scale N)) fun N => (scale N : ℝ) ^ e := by
  let _ := circuitsAndPrograms
  cases h.ready circuitsAndPrograms with | mk _ function
  have explicit := (bruteForce_cost (T := listLength J) function le).realized.explicit .written .written lt
  exact ⟨_, explicit, fun C => ((suitable H q).bruteForce_wins C).mono fun _ => sub_le_comm.1⟩

end Affordable
end MerklePuzzles
