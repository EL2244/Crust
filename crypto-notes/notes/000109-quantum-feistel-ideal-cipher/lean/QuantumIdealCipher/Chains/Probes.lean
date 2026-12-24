import QuantumIdealCipher.Chains.Subspaces

/-! # The tests by which the simulator recovers its old table

These tests take the place of those in `EraseFlags` (Procedure 12.16). They are described by the entries that they look
at. `Recovery` proves that they find the old table, and `Simulator/Recover` is the program that makes them.

The simulator first finds the free coordinates of each complete cycle, and keeps the entries that lie on every short arc
to which the cycle could be cut back. It then tests whether the answer of each kept entry is free among the kept
entries. It cannot test words in the cipher's table. So it first erases its own copy of the cipher's answer by a query,
after which the compressed oracle drops that entry if nobody else holds it. -/

noncomputable section
namespace QuantumIdealCipher
open Classical
variable {net : Network} {V : Type} [AddCommGroup V]

/-- The trace without the answer of a query to the cipher in the given direction, if any. -/
@[simps] def Trace.detach (t : Trace net V) (direction : Option Bool) : Trace net V where
  key := t.key
  mask := t.mask
  x c := if direction = some false ∧ net.r ≤ c ∨ direction = some true ∧ c < net.d then 0 else t.x c

namespace Network
variable (net)

/-- Detaching in this direction erases the coordinate `c`. -/
def Erases (direction : Option Bool) (c : ℕ) : Prop :=
  direction = some false ∧ net.r ≤ c ∨ direction = some true ∧ c < net.d

/-- To test a coordinate at one end, the other end is erased. -/
def detachFor (c : ℕ) : Option Bool := if c < net.d then some false else if net.r ≤ c then some true else none

/-- Round `j` lies on every short arc off which all coordinates were found free. If the test at one end passes, the
other end must be free too. -/
def Keeps (free : ℕ → Prop) (j : ℕ) : Prop :=
  ∀ α : Arc net, α.Short (net.d + 3) →
    (∀ c < net.r + net.d, ¬ α.Has c → free c ∨ (net.r ≤ c ∧ free 0) ∨ (c < net.d ∧ free (net.r + net.d - 1))) →
    α.HasRound j

/-- An end that no kept round involves is erased. -/
def detachKept (kept : ℕ → Prop) : Option Bool :=
  if ∀ j < net.r, kept j → j + net.d < net.r then some false
  else if ∀ j < net.r, kept j → net.d ≤ j then some true
  else none

/-- The coordinate of round `j` that points away from the other kept rounds. -/
def leafCoordinate (kept : ℕ → Prop) (j : ℕ) : ℕ :=
  if (j + 1 < net.r ∧ kept (j + 1)) ∨ (j + 1 = net.r ∧ ¬ kept (j - 1)) then j else j + net.d

/-- The words of round `j` in which the coordinate `c` occurs. -/
def occurs (c : ℕ) (j : Fin net.r) : net.roundShape.Part → F2 := ((Trace.single default c 1).round j).word

end Network

variable {F : Oracle net.roundShape V}

/-- What the cell of the entry `w` holds while `Z` is detached from the cipher. -/
def Cycle.detachedCell (Z : Cycle F) (direction : Option Bool) (w : net.Round V) : net.Round V :=
  if Z.round w.tag.1 = w then (Z.detach direction).round w.tag.1 else w

variable [Module F2 V]

/-! ## The first pass, which cuts the cycles back -/

/-- The uniformity test `u` passes, at a time when the cell of each entry `w` of `R` holds the words of `cell w`. -/
def Probe (F : Oracle net.roundShape V) (K : Submodule F2 V) (R : Set (net.Round V)) (cell : net.Round V → net.Round V)
    (u : net.Round V → net.roundShape.Part → F2) : Prop :=
  ∃ f : V →ₗ[F2] F2, (∀ v ∈ K, f v = 0) ∧ (∀ w ∈ R, ∀ p, f ((cell w).word p) = u w p) ∧
    ∀ e ∈ F.cipher.held (K ⊔ spanOf (cell '' R)), ∀ p, f (e.word p) = 0

/-- The test for the coordinate `c` of the cycle `Z` passes. -/
def Cycle.TestsFree (Z : Cycle F) (K : Submodule F2 V) (R : Set (net.Round V)) (c : ℕ) : Prop :=
  Probe F K R (Z.detachedCell (net.detachFor c))
    fun w p => if Z.round w.tag.1 = w then net.occurs c w.tag.1 p else 0

/-- The rounds of a cycle that these tests tell the simulator to keep. -/
def keepsOf (F : Oracle net.roundShape V) (K : Submodule F2 V) (R : Set (net.Round V)) (Z : Cycle F) : ℕ → Prop :=
  net.Keeps (Z.TestsFree K R)

/-- No complete cycle cuts the entry away. -/
def Kept (R : Set (net.Round V)) (keeps : Cycle F → ℕ → Prop) (w : net.Round V) : Prop :=
  w ∈ R ∧ ∀ Z ∈ cycles F R, ∀ j : Fin net.r, Z.round j = w → keeps Z j

/-! ## The second pass, which finds the useless entries among those kept -/

/-- What the cells hold while every complete cycle is detached from the cipher. Only cells that are cut change. -/
structure AllDetached (R : Set (net.Round V)) (keeps : Cycle F → ℕ → Prop) (cell : net.Round V → net.Round V) :
    Prop where
  kept : ∀ w, Kept R keeps w → cell w = w
  cut : ∀ Z ∈ cycles F R, ∀ j : Fin net.r, ¬ keeps Z j →
    cell (Z.round j) = (Z.detach (net.detachKept (keeps Z))).round j

/-- `u` is the test for an answer of the kept entry `w₀`. The cells that are cut are still there, so the test follows
that answer into them. -/
structure IsLeafTest (R : Set (net.Round V)) (keeps : Cycle F → ℕ → Prop) (w₀ : net.Round V) (back : Bool)
    (u : net.Round V → net.roundShape.Part → F2) : Prop where
  kept : ∀ w, Kept R keeps w → ∀ p, u w p = if w = w₀ ∧ p = net.roundShape.answered back 0 then 1 else 0
  cut : ∀ Z ∈ cycles F R, ∀ j : Fin net.r, ¬ keeps Z j → ∀ p,
    u (Z.round j) p = if Z.round w₀.tag.1 = w₀ then net.occurs (net.leafCoordinate (keeps Z) w₀.tag.1) j p else 0

end QuantumIdealCipher
