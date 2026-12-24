import QuantumIdealCipher.Simulator.ListCycles
import QuantumIdealCipher.Chains.Leaves

/-! # The uniformity tests that strip the strong closure

The tests are those of the simulator. A first batch asks which coordinates of the complete cycles are free, and so to
which arcs each cycle may be cut back. A second batch asks which of the entries that survive every cut are useless.

But here the table holds only round entries, which determine the cipher entries. So nothing has to be detached: whether
a test would disturb a cipher entry can be worked out in advance (`Spares`). -/

noncomputable section
namespace QuantumIdealCipher.Convert
open Classical Closure Sim LinearMap
variable {net : Network} {s : ℕ} {V : Type} [AddCommGroup V] [Module F2 V] {F : Oracle net.roundShape V}

/-- A uniformity test on the cells of a table. -/
abbrev CellTest (net : Network) (s : ℕ) : Type := Fin s → net.roundShape.Part → F2

/-! ## The tests, and what is concluded from their outcomes -/

section Control
variable (place : Places net s) (allowed : Arc net → Prop) (passed : Fin s × Fin (net.r + net.d) → Bool)

/-- The test for the coordinate `c` of cycle number `j`. Its outcome is `passed (j, c)`. -/
def pattern (j : Fin s) (c : ℕ) : CellTest net s :=
  fun k p => if ∃ i, place j i = some k ∧ net.occurs c i p = 1 then 1 else 0

/-- Adding a word to the cells that `u` selects does not change the cipher entry of cycle number `j`. -/
def Spares (u : CellTest net s) (j : Fin s) : Prop :=
  ∀ t : Trace net F2, (∀ i, ∃ k, place j i = some k ∧ (t.round i).word = u k) → ∀ p, t.cipher.word p = 0

/-- Cycle number `j` may be cut back to the arc `α`, because all its other coordinates are free. -/
def Cuttable (j : Fin s) (α : Arc net) : Prop :=
  allowed α ∧ ∀ c : Fin (net.r + net.d), ¬ α.Has c → passed (j, c) ∧ ∀ j' ≠ j, Spares place (pattern place j c) j'

/-- Every cut of cycle number `j` keeps its round `i`. -/
def KeepsRound (j : Fin s) (i : ℕ) : Prop := ∀ α, Cuttable place allowed passed j α → α.HasRound i

/-- Every cut of cycle number `j` keeps its cipher entry. -/
def KeepsCipher (j : Fin s) : Prop := ∀ α, Cuttable place allowed passed j α → α.Wraps

/-- Every cut of every cycle keeps the cell `k`. -/
def KeepsCell (k : Fin s) : Prop := ∀ j (i : Fin net.r), place j i = some k → KeepsRound place allowed passed j i

/-- The test for an answer of the entry in cell `k₀`, followed into the cells that are cut. -/
def leaf (k₀ : Fin s) (back : Bool) : CellTest net s := fun k p =>
  if KeepsCell place allowed passed k then if k = k₀ ∧ p = net.roundShape.answered back 0 then 1 else 0
  else if ∃ j i, place j i = some k₀ ∧
    pattern place j (net.leafCoordinate (KeepsRound place allowed passed j) i) k p = 1 then 1
  else 0

/-- The cell is not cut, and its entry is not useless among those that remain. -/
def Remains (useless : Fin s × Bool → Bool) (k : Fin s) : Prop :=
  KeepsCell place allowed passed k ∧ ∀ back, useless (k, back) →
    ¬ ∀ j, KeepsCipher place allowed passed j → Spares place (leaf place allowed passed k back) j

end Control

/-! ## What they mean for the entries -/

/-- The functional shows that the cells pass the test. -/
def Shows (cell : Fin s → Option (net.Round V)) (f : V →ₗ[F2] F2) (u : CellTest net s) : Prop :=
  ∀ k p, f (wordOf (cell k) p) = u k p

variable {cell : Fin s → Option (net.Round V)} {place : Places net s} {cycle : Fin s → Option (Cycle F)}
  {f : V →ₗ[F2] F2} {u : CellTest net s} {j k : Fin s} {Z : Cycle F} {c : ℕ}

theorem Shows.word (shows : Shows cell f u) {w : net.Round V} (holds : cell k = some w) (p : net.roundShape.Part) :
    f (w.word p) = u k p := by
  rw [← shows, holds]
  rfl

theorem spares_iff (h : ListsCycles cell place cycle) (shows : Shows cell f u) :
    Spares place u j ↔ ∀ Z, cycle j = some Z → Z.cipher.In (ker f) := by
  refine ⟨fun spares Z listed p => ?_, fun kills t rounds p => ?_⟩
  · refine (congrArg (·.word p) (Z.map_cipher f)).trans (spares _ (fun i => ?_) p)
    obtain ⟨k, placed, holds⟩ := h.exists_place listed i
    refine ⟨k, placed, ?_⟩
    rw [← Trace.map_round]
    exact funext (shows.word holds)
  -- The rounds of `t` are the image under `f` of those of the cycle, and so are all its coordinates.
  obtain ⟨k₀, placed, -⟩ := rounds 0
  obtain ⟨Z, listed, -⟩ := (h.place_eq _ _ _).1 placed
  obtain ⟨mask, x⟩ := Trace.coordinates_of_round_words (f := f) (t := Z.toTrace) (t' := t) fun i p => by
    obtain ⟨k, placed, word⟩ := rounds i
    obtain ⟨Y, listed', holds⟩ := (h.place_eq _ _ _).1 placed
    rw [word, ← shows.word holds, Option.some.inj (listed.symm.trans listed')]
  refine Eq.trans (.symm ?_) (kills Z listed p)
  rcases p with l | ⟨b, l⟩
  · have bounds := net.bounds
    have hasKey : l.val < 2 - net.d := l.2
    exact mask (by omega)
  · exact x _ (Nat.add_lt_add_of_le_of_lt (net.outer_le b) l.2)

omit [Module F2 V]

/-- On its own cycle, the test for a coordinate selects the words in which that coordinate occurs. -/
theorem pattern_on (h : ListsCycles cell place cycle) (listed : cycle j = some Z) {i : Fin net.r}
    (holds : cell k = some (Z.round i)) (p : net.roundShape.Part) : pattern place j c k p = net.occurs c i p := by
  have only (i') : place j i' = some k ↔ i' = i := by
    simpa [h.place_eq, listed, holds] using ⟨fun same => (Cycle.position_eq same).symm, fun same => by rw [same]⟩
  rcases F2.eq_zero_or_one (net.occurs c i p) with value | value <;> simp [pattern, only, value]

theorem pattern_off (h : ListsCycles cell place cycle) (listed : cycle j = some Z)
    (off : ∀ i, cell k ≠ some (Z.round i)) (p : net.roundShape.Part) : pattern place j c k p = 0 := by
  simp [pattern, h.place_eq, listed, off]

end QuantumIdealCipher.Convert
