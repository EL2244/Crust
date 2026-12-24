import QuantumIdealCipher.Simulator.Memory
import QuantumIdealCipher.Simulator.Closure
import QuantumIdealCipher.Simulator.Complete

/-! # Exploring: the requested entry, and the cycles that it sets off

`explore` fetches the requested answer and then logs, one by one, the cycles that have a window, as `CompleteAll` does
(Procedure 12.12). It reads the two tables and changes neither. Its choices depend on the old table alone, and it looks
in the new table before it draws a word. So once the new table holds everything in the log, running `explore` backwards
erases the log. -/

noncomputable section
namespace QuantumIdealCipher.Sim
open Program Complexity Function Closure
variable {net : Network} {s : ℕ} {V E : Type}

/-! ## The program -/

/-- The old table, the requested entry and the first `n` cycles of the log. -/
def known (n : ℕ) : Slots net.roundShape (Control net s) (Reg net s) (Slot net s) where
  tag c := Sum.elim (Sum.elim c.oldTag fun _ => c.asked.map Prod.snd)
    fun k => if k.1.val < n then (c.logKey k.1).map (k.2, ·) else none
  word c := Sum.elim
    (Sum.elim (fun k p => .reg (.old (k, p)))
      fun _ => ((queryPoint (c.asked.getD default) fun i => Form.reg (.port i)).entry fun _ => .reg .reply).word)
    fun k => ((Trace.ofCoords default fun c => Form.reg (.log k.1 c)).round k.2).word

/-- These slots and the new table. -/
def available (n : ℕ) : Slots net.roundShape (Control net s) (Reg net s) (Slot net s ⊕ Fin s) where
  tag c := Sum.elim ((known n).tag c) c.newTag
  word c := Sum.elim ((known n).word c) fun k p => .reg (.new (k, p))

/-- The entry in a slot, with its words as sums of registers. -/
def knownRound (n : ℕ) (c : Control net s) (i : Slot net s) : Option (net.Round (Form (Reg net s))) :=
  ((known n).tag c i).map fun tag => ⟨tag, (known n).word c i⟩

/-- The cipher point of an outer pair of slots. -/
def knownPoint (n : ℕ) (c : Control net s) (π : Slot net s × Slot net s) :
    Option (Point net.cipherShape (Form (Reg net s))) :=
  outerPoint (knownRound n c π.1) (knownRound n c π.2)

/-- Its cipher entry, once the pair has been checked. -/
def knownCipher (n : ℕ) (c : Control net s) (π : Slot net s × Slot net s) :
    Option (net.Cipher (Form (Reg net s))) :=
  (knownPoint n c π).map (·.entry fun l => .reg (.outer (π, l)))

/-- Asks the cipher about the outer pairs among `pairs`. -/
def check (n : ℕ) (pairs : List (Slot net s × Slot net s)) : Routine net s E :=
  askAll pairs (fun _ => knownPoint n) Reg.outer

/-- The pairs with a member on cycle number `j` of the log. -/
def pairsWith (j : Fin s) : List (Slot net s × Slot net s) :=
  (allOf _).filter fun π => ∃ i, π.1 = .inr (j, i) ∨ π.2 = .inr (j, i)

/-- Finds a window whose cycle is not in the log, and completes it as cycle number `j`. -/
def logNext (j : Fin s) : Routine net s E :=
  let search (_ : E) (c : Control net s) :=
    Search.find Sum.inr (fun i => (knownRound j c i).map Entry.tag) fun π => (knownCipher j c π).map Entry.tag
  .observe .equality (fun _ c => Search.tested (knownRound j c) (knownCipher j c)) search search <|
    .when (fun e _ => e.2.isSome) <|
      xorInto (Reg.log j)
        (fun e c => e.2.elim 0 fun g => (g.1.trace (knownRound j c) (knownCipher j c)).vertex g.1.1) ;;
      ((available j).complete (Reg.log j)).call (fun e => e.2.elim default fun g => (g.2, g.1.1)) ;;
      .control (fun e c => c.setLogKey (update c.logKey j (e.2.map Prod.snd)))
        fun _ c => c.setLogKey (update c.logKey j none)

/-- Looks up the requested answer in the two tables, or draws it. -/
def fetch : Routine net s net.roundShape.Request :=
  (available 0).lookUpOrDraw (fun request => queryPoint request fun i => .reg (.port i)) 0 .reply

/-- Fetches the requested entry, and completes up to `s` cycles. Every outer pair is checked as soon as it exists. -/
def explore : Routine net s net.roundShape.Request :=
  fetch ;; .control (fun request c => c.setAsked (some request)) (fun _ c => c.setAsked none) ;; check 0 (allOf _) ;;
  each (List.finRange s) fun j => logNext j ;; check (j + 1) (pairsWith j)

/-! ## What the slots show -/

variable [AddCommGroup V] [Module F2 V]

namespace Memory
variable (m : Memory net s V) (n : ℕ)

/-- The old entries and the requested entry. -/
def given : Fin s ⊕ Unit → Option (net.Round V) :=
  Sum.elim m.old.cell fun _ => m.asked.map fun request => (queryPoint request m.port).entry fun _ => m.reply

/-- These, and the entries of the first `n` cycles of the log. -/
def round : Slot net s → Option (net.Round V) :=
  Sum.elim m.given fun k =>
    if k.1.val < n then (m.logKey k.1).map fun key => (Trace.ofCoords key (m.logWord k.1)).round k.2 else none

theorem entry_known : (known n).entry m.state = m.round n := by
  funext i
  rcases i with (k | _) | ⟨j, i⟩
  · simp only [Slots.entry, known, Sum.elim_inl, combine_reg]
    rfl
  · simp only [Slots.entry, known, round, given, Sum.elim_inl, Sum.elim_inr, state_asked]
    rcases m.asked with _ | request
    · rfl
    have entry := Point.map_entry (combine m.state.2) (queryPoint request fun i => Form.reg (.port i))
    exact congrArg some ((entry _).trans (by simp [queryPoint, Point.map]))
  · simp only [Slots.entry, known, round, Sum.elim_inr, state_logKey, apply_ite (Option.map _)]
    refine if_congr .rfl ?_ rfl
    rcases m.logKey j with _ | key
    · rfl
    have entry := Trace.map_round (combine m.state.2) (.ofCoords key fun c => Form.reg (.log j c)) i
    exact congrArg some (entry.trans (by simp [Trace.map_ofCoords]))

theorem entry_available : (available n).entry m.state = Sum.elim (m.round n) m.new.cell := by
  funext i
  rcases i with i | k
  · exact congrFun (m.entry_known n) i
  · simp only [Slots.entry, available, Sum.elim_inr, combine_reg]
    rfl

theorem map_knownRound (i : Slot net s) :
    (knownRound n m.state.1 i).map (Entry.map (combine m.state.2)) = m.round n i := by
  rw [← entry_known, knownRound, Option.map_map]
  rfl

theorem map_knownPoint (π : Slot net s × Slot net s) :
    (knownPoint n m.state.1 π).map (Point.map (combine m.state.2)) =
      outerPoint (m.round n π.1) (m.round n π.2) := by
  rw [knownPoint, map_outerPoint, map_knownRound, map_knownRound]

theorem map_knownCipher (π : Slot net s × Slot net s) :
    (knownCipher n m.state.1 π).map (Entry.map (combine m.state.2)) =
      (outerPoint (m.round n π.1) (m.round n π.2)).map (·.entry fun l => m.outer (π, l)) := by
  rw [← map_knownPoint, knownCipher]
  cases knownPoint n m.state.1 π <;> simp [Point.map_entry]

end Memory
end QuantumIdealCipher.Sim
