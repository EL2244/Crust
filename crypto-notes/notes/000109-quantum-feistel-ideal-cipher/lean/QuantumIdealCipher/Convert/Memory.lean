import QuantumIdealCipher.Programs.Store
import QuantumIdealCipher.Simulator.ListCycles
import QuantumIdealCipher.Oracles.Families

/-! # The registers of the map between the worlds

This map is used only in the analysis. So it makes no queries, reads the cipher's table directly, and need not be
efficient. Only the number of its tests matters. It has four tables and a log of cycles. -/

noncomputable section
namespace QuantumIdealCipher.Convert
open Program
variable (net : Network) (s : ℕ) {V : Type}

/-- The word registers, in the order of the fields of `Memory`. -/
abbrev Reg : Type :=
  Cells net.roundShape s ⊕ Cells net.roundShape s ⊕ Cells net.cipherShape s ⊕ Cells net.roundShape s ⊕
    Fin (s + s) × net.Coord

set_option synthInstance.maxSize 16384 in
instance : DecidableEq (Reg net s) := inferInstance

/-- Entries whose words are given as sums of registers. -/
abbrev View (τ : Shape) (ι : Type) : Type := ι → Option (Entry τ (Form (Reg net s)))

/-- The control data outside the tables. -/
structure Notes where
  /-- The keys of the cycles in the log. -/
  logKey : Fin (s + s) → Option net.Key := fun _ => none
  /-- Where the entries of the old table of rounds are found in the full table. -/
  roundMarks : View net s net.roundShape (Fin s) := fun _ => none
  /-- The same for the old table of the cipher. -/
  cipherMarks : View net s net.cipherShape (Fin s) := fun _ => none

instance : Fintype (Notes net s) :=
  have : Fintype (Entry net.roundShape (Form (Reg net s))) := .ofFinite _
  have : Fintype (Entry net.cipherShape (Form (Reg net s))) := .ofFinite _
  .ofEquiv (_ × _ × _)
    ⟨fun p => ⟨p.1, p.2.1, p.2.2⟩, fun n => (n.logKey, n.roundMarks, n.cipherMarks), fun _ => rfl, fun _ => rfl⟩

instance : DecidableEq (Notes net s) := Classical.decEq _

/-- The control register, in the same order. -/
abbrev Control : Type :=
  Labels net.roundShape s × Labels net.roundShape s × Labels net.cipherShape s × Labels net.roundShape s × Notes net s

/-- A program on these registers, with no oracle. -/
abbrev Routine (E : Type) : Type 1 := Program .absent (Control net s) (Reg net s) E

/-- The contents of the registers, by name. -/
structure Memory (V : Type) [Zero V] where
  /-- The table of the real world. -/
  real : Table net.roundShape s V
  /-- The simulator's table. -/
  rounds : Table net.roundShape s V
  /-- The cipher's table. -/
  ciphers : Table net.cipherShape s V
  /-- The round entries of the strong closure. -/
  full : Table net.roundShape s V
  notes : Notes net s := {}
  /-- The coordinates of the cycles in the log. -/
  logWord : Fin (s + s) → net.Coord → V := 0

variable {net s} [AddCommGroup V]

/-- The same contents, as a control value and words. -/
def Memory.state (m : Memory net s V) : Control net s × (Reg net s → V) :=
  ((m.real.1, m.rounds.1, m.ciphers.1, m.full.1, m.notes),
    Sum.elim m.real.2 <| Sum.elim m.rounds.2 <| Sum.elim m.ciphers.2 <| Sum.elim m.full.2 fun k => m.logWord k.1 k.2)

/-- The four tables hold these sets, and the other registers are blank. -/
def Stores (real rounds : Set (net.Round V)) (ciphers : Set (net.Cipher V)) (full : Set (net.Round V))
    (state : Control net s × (Reg net s → V)) : Prop :=
  ∃ T₁ T₂ T₃ T₄, Table.Holds T₁ real ∧ Table.Holds T₂ rounds ∧ Table.Holds T₃ ciphers ∧ Table.Holds T₄ full ∧
    state = Memory.state { real := T₁, rounds := T₂, ciphers := T₃, full := T₄ }

/-! ## Addresses -/

/-- The register for the coordinate `c` of cycle number `j` in the log. -/
def logReg (j : Fin (s + s)) (c : net.Coord) : Reg net s := .inr (.inr (.inr (.inr (j, c))))

/-- The notes in a control value. -/
def notesOf (c : Control net s) : Notes net s := c.2.2.2.2

/-- Changes the notes. -/
def editNotes (f : Notes net s → Notes net s) (c : Control net s) : Control net s :=
  (c.1, c.2.1, c.2.2.1, c.2.2.2.1, f (notesOf c))

/-- Where the simulator's table is. -/
def roundTable : TableAt net.roundShape s (Control net s) (Reg net s) where
  get c := c.2.1
  set c l := (c.1, l, c.2.2)
  cell k := .inr (.inl k)
  cell? := Sum.elim (fun _ => none) (Sum.elim some fun _ => none)

/-- Where the cipher's table is. -/
def cipherTable : TableAt net.cipherShape s (Control net s) (Reg net s) where
  get c := c.2.2.1
  set c l := (c.1, c.2.1, l, c.2.2.2)
  cell k := .inr (.inr (.inl k))
  cell? := Sum.elim (fun _ => none) (Sum.elim (fun _ => none) (Sum.elim some fun _ => none))

/-- Where the table for the strong closure is. -/
def fullTable : TableAt net.roundShape s (Control net s) (Reg net s) where
  get c := c.2.2.2.1
  set c l := (c.1, c.2.1, c.2.2.1, l, c.2.2.2.2)
  cell k := .inr (.inr (.inr (.inl k)))
  cell? := Sum.elim (fun _ => none) (Sum.elim (fun _ => none) (Sum.elim (fun _ => none) (Sum.elim some fun _ => none)))

namespace Memory
variable (m : Memory net s V)

theorem put_rounds (T : Table net.roundShape s V) : roundTable.put m.state T = { m with rounds := T }.state :=
  Prod.ext rfl (funext <| by rintro (_ | _ | _) <;> rfl)

theorem put_ciphers (T : Table net.cipherShape s V) : cipherTable.put m.state T = { m with ciphers := T }.state :=
  Prod.ext rfl (funext <| by rintro (_ | _ | _ | _) <;> rfl)

theorem put_full (T : Table net.roundShape s V) : fullTable.put m.state T = { m with full := T }.state :=
  Prod.ext rfl (funext <| by rintro (_ | _ | _ | _ | _) <;> rfl)

theorem varies_log (j : Fin (s + s)) :
    Varies (fun a => { m with logWord := Function.update m.logWord j a }.state) (logReg j) where
  injective _ _ h := by simpa [logReg] using h
  outside := by
    rintro (_ | _ | _ | _ | ⟨k, c⟩) off a b <;> try rfl
    have ne : k ≠ j := fun same => off c (same ▸ rfl)
    simp [state, ne]
  inside a c := by simp [state, logReg]

end Memory
end QuantumIdealCipher.Convert
