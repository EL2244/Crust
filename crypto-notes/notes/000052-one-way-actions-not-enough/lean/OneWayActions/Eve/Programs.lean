import OneWayActions.Eve.MadeUpTables
import OneWayActions.Eve.Parameters

/-!
# Eve runs the attack inside voting queries

This is the eavesdropper of Sections 2.4 and 5.5. She pads her queries until their hashes are so long that the whole protocol
takes place in the quotient. Her program makes up a table for that quotient, and runs the attack of Lemma 5.4 on it.

In each *stage* the program votes for a random lookup of the attack, and Eve adds the popular entries to her history. After a
random number of stages she holds a final vote, on the attack's guess.

The bookkeeping differs from the paper's in three ways. Eve's history takes the place of the lists `J` and `R`. One vote
elects both positions and strings, where the paper holds a vote of each type. And Eve draws the number of stages with her own
coins, where the paper leaves that to the last program.
-/

noncomputable section
namespace OneWayActions.Hashing
open Cryptography Classical

/-- All that Eve needs to know about the protocol. -/
structure Eve (H : Hashing) extends Parameters where
  enough : toParameters.Enough
  /-- A finite set that contains every query that the parties can ask. -/
  arena : Finset H.Query
  isArena : IsArena arena q
  /-- The attack in the quotient, given the earlier history, the hash function, the law of the table and the transcript. -/
  attack : H.History → (H.Position → H.Position) → Law (Table H.Query) → List Bool → TableAlg H.Query Bool
  atMost : ∀ h π μ t, (attack h π μ t).AtMost K

/-- One run of Eve's program has a hash function and a fresh table. -/
abbrev Voter (H : Hashing) : Type := (H.Position → H.Position) × Table H.Query

/-- An attack together with a made-up table. -/
structure Simulation (H : Hashing) where
  algorithm : TableAlg H.Query Bool
  table : Table H.Query

variable {H : Hashing}

/-- The lookups that the attack makes in that table. -/
def Simulation.lookups (sim : H.Simulation) : List (Lookup H.Query) := sim.algorithm.asked sim.table.reply

/-- Its guess of the key. -/
def Simulation.output (sim : H.Simulation) : Bool := sim.algorithm.run sim.table.reply

/-- A vote with a constant program. It only serves to put the string `y` into the history, so that later programs are
shown its hash. -/
def mention (y : List Bool) : H.Query := .vote ⟨{y}, fun _ _ => .pure (.inl 0), 1, Nat.one_pos, 0⟩

theorem size_mention (y : List Bool) : (mention y : H.Query).size = y.length + 2 := by
  simp only [mention, Query.size, Ballot.size, Finset.sum_singleton]
  omega

namespace Eve

/-! ## The votes

Below, `h₀` is the history of the earlier trials, `t` is the transcript, and `h` is `h₀` followed by Eve's stages so far. -/

variable (E : H.Eve) (h₀ : H.History) (t : List Bool) (h : H.History)

instance : NeZero E.J := ⟨E.enough.stages.ne'⟩
instance : NeZero E.k := ⟨E.enough.trials.ne'⟩

/-- The procedure `Sim`, given the hash function `π`, the hashes `a` of the strings in the history, and a fresh table `G`. -/
def simulate (π : H.Position → H.Position) (a : H.Decoded) (G : Table H.Query) : H.Simulation where
  algorithm := E.attack h₀ π ((redraw E.arena blank).map (h₀.fill E.arena a)) t
  table := h.fill E.arena a G

/-- A voting query whose program runs the simulation and then casts a `vote`. -/
def poll (precision : ℕ) (pos : 0 < precision) (vote : H.Simulation → Law H.Candidate) : H.Ballot where
  inputs := h.strings
  program π a := (redraw E.arena blank).bind fun G => vote (E.simulate h₀ t h π a G)
  precision := precision
  precision_pos := pos
  padding := E.s

/-- The queries in the arena are numbered, so that one can vote for them. -/
def number (i : H.Query) : ℕ := if mem : i ∈ E.arena then E.arena.equivFin ⟨i, mem⟩ else 0

/-- How to vote for a lookup. The program knows a position only by its hash, and so it votes for the hash. Otherwise it names
a query that Eve should ask. -/
def candidate : Lookup H.Query → H.Candidate
  | .read (.encode u) => if H.length u ≤ E.q then .inr u else .inl 0
  | .read (.vote w) => .inl (E.number (.vote w))
  | .invert y => .inl (E.number (mention y))

/-- The vote for a random lookup of the attack. -/
def lookupPoll : H.Ballot := E.poll h₀ t h E.κ (lt_of_lt_of_le (by omega) E.enough.precision) fun sim =>
  law fun l : Fin (E.K + 1) => E.candidate (sim.lookups.getD l (.invert []))

/-- The vote for the attack's guess. -/
def outputPoll : H.Ballot := E.poll h₀ t h 4 (by omega) fun sim => .pure (.inl sim.output.toNat)

/-- The queries whose numbers were elected. -/
def named (a : Answer) : List H.Query := (E.arena.filter fun i => .inl (E.number i) ∈ a.elected).toList

/-- One stage, which returns the longer history. -/
def stage : H.Alg H.History :=
  .ask (.vote (E.lookupPoll h₀ t h)) fun a => (askAll (E.named a)).map (h ++ [(.vote (E.lookupPoll h₀ t h), a)] ++ ·)

/-- The first `j` stages. -/
def learn : ℕ → H.Alg H.History
  | 0 => .ret h₀
  | j + 1 => (learn j).bind (E.stage h₀ t)

/-- **Eve's guess** after `j` stages. -/
def guess (j : ℕ) : H.Alg Bool :=
  (E.learn h₀ t j).bind fun h => .ask (.vote (E.outputPoll h₀ t h)) fun a => .ret (.inl 1 ∈ a.elected)

/-! ## What the votes count -/

/-- Eve's history after `j` stages. -/
def history (F : Table H.Query) (j : ℕ) : H.History := (E.learn h₀ t j).run (oracle F)

/-- A random voter. -/
def voters : Law H.Voter := (H.voters E.s).prod (redraw E.arena blank)

/-- The simulation that a voter runs, when the oracle has the table `F`. -/
def simulation (F : Table H.Query) (v : H.Voter) : H.Simulation := E.simulate h₀ t h v.1 (hashes F v.1) v.2

/-- The history fits into a query of size `s`. -/
def Fits : Prop := E.κ + ∑ y ∈ h.strings, (y.length + 1) ≤ E.s

variable {E h₀ t h} {F : Table H.Query}

theorem length_hash {v : H.Voter} (mem : v ∈ E.voters.support) (z : H.Position) : H.length (v.1 z) = H.length z :=
  H.length_hash _ _ (Law.mem_support_prod.1 mem).1 z

theorem run_stage : (E.stage h₀ t h).run (oracle F) = h ++ (E.stage h₀ t h).trace (oracle F) := by
  simp [stage, QueryAlg.trace]

theorem history_succ (j : ℕ) : E.history h₀ t F (j + 1) = (E.stage h₀ t (E.history h₀ t F j)).run (oracle F) :=
  QueryAlg.run_bind _ _

theorem history_eq (j : ℕ) : E.history h₀ t F j = h₀ ++ (E.learn h₀ t j).trace (oracle F) := by
  induction j with
  | zero => exact (List.append_nil h₀).symm
  | succ j ih => rw [history_succ, run_stage, learn, QueryAlg.trace_bind, ← List.append_assoc, ← ih, history]

theorem strings_subset_history (j : ℕ) : h₀.strings ⊆ (E.history h₀ t F j).strings := by
  rw [history_eq, History.strings_append]
  exact Finset.subset_union_left

variable {precision : ℕ} {pos : 0 < precision} {vote : H.Simulation → Law H.Candidate}

/-- As long as the history fits, a vote has exactly the padded size. -/
theorem Fits.size_poll (fits : E.Fits h) (le : precision ≤ E.κ) : (E.poll h₀ t h precision pos vote).size = E.s :=
  max_eq_left ((Nat.add_le_add_right le _).trans fits)

/-- So all of Eve's votes have the same voters. -/
theorem Fits.share_poll (fits : E.Fits h) (le : precision ≤ E.κ) (sub : h₀.strings ⊆ h.strings) (c : H.Candidate) :
    (E.poll h₀ t h precision pos vote).share ((E.poll h₀ t h precision pos vote).positions F) c =
      E.voters.ex fun v => (vote (E.simulation h₀ t h F v)).pr (· = c.map id v.1) := by
  rw [Ballot.share, fits.size_poll le, voters, Law.ex_prod]
  refine Law.ex_congr _ fun π => ?_
  have same (y : List Bool) (mem : y ∈ h.strings) :
      ((E.poll h₀ t h precision pos vote).positions F y).map π = hashes F π y := congrArg _ (ite_eq_left mem)
  generalize (E.poll h₀ t h precision pos vote).positions F = p at same
  simp only [poll, simulation, simulate, Law.pr_bind, History.fill_congr same,
    History.fill_congr fun y mem => same y (sub mem)]

/-- The final vote is wrong only if at least a quarter of the voters are. -/
theorem quarter_le_of_guess_ne {j : ℕ} (fits : E.Fits (E.history h₀ t F j)) {key : Bool}
    (wrong : (E.guess h₀ t j).run (oracle F) ≠ key) :
    1 / 4 ≤ E.voters.pr fun v => (E.simulation h₀ t (E.history h₀ t F j) F v).output ≠ key := by
  let w := E.outputPoll h₀ t (E.history h₀ t F j)
  have share : w.share (w.positions F) (.inl 1) =
      E.voters.pr fun v => (E.simulation h₀ t (E.history h₀ t F j) F v).output = true := by
    refine (fits.share_poll E.enough.precision (strings_subset_history j) _).trans (Law.ex_congr _ fun v => ?_)
    simp [Law.pr_pure]
  have result : (E.guess h₀ t j).run (oracle F) = true ↔ w.threshold (F (.vote w)) ≤ w.share (w.positions F) (.inl 1) := by
    rw [guess, QueryAlg.run_bind]
    change decide (.inl 1 ∈ (oracle F (.vote w)).elected) = true ↔ _
    simp [oracle, Ballot.Elects]
  have low : 1 / 4 ≤ w.threshold (F (.vote w)) := by exact_mod_cast w.le_threshold _
  have high : w.threshold (F (.vote w)) < 2 / 4 := by exact_mod_cast w.threshold_lt _
  rw [share] at result
  cases key
  · simpa only [ne_eq, Bool.not_eq_false] using low.trans (result.1 (by simpa using wrong))
  · rw [Law.pr_not]
    linarith [not_le.1 (mt result.2 wrong)]

end Eve
end OneWayActions.Hashing
