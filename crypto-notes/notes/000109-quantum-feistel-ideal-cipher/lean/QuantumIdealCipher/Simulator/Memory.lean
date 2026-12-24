import QuantumIdealCipher.Programs.Store
import QuantumIdealCipher.Programs.Walk
import QuantumIdealCipher.TestCircuits.OracleCircuits

/-! # The registers of the simulator

Between two calls the simulator keeps only its table of round entries. During a call it builds a second table, in which
the requested entry is present and every long chain is complete. The paper lists its registers in Section 12.1.

`Memory` names them all. The control register and the names of the word registers are nested products and sums of the
same data, because that is the form in which they are laid out on qubits. -/

noncomputable section
namespace QuantumIdealCipher.Sim
variable (net : Network) (s : ℕ) {V : Type}

/-- The places of the entries that the simulator knows while it completes chains: the cells of its table, the requested
entry, and the rounds of the cycles in its log. -/
abbrev Slot : Type := (Fin s ⊕ Unit) ⊕ Fin s × Fin net.r

/-- The control data outside the tables: `asked`, `logKey`, `flag` and `free`. -/
abbrev Marks : Type :=
  Option net.roundShape.Request × (Fin s → Option net.Key) × (Fin s → Bool) × (Fin s × Fin (net.r + net.d) → Bool)

/-- The control register: the labels of the old table and of the new table, and the marks. -/
abbrev Control : Type := Labels net.roundShape s × Labels net.roundShape s × Marks net s

/-- The words outside the tables: `reply`, `logWord`, `outer` and `far`. -/
abbrev Work : Type := Unit ⊕ Fin s × net.Coord ⊕ (Slot net s × Slot net s) × Fin net.d ⊕ Fin s × Fin net.d

/-- The word registers: the attacker's port, the old table, the new table, and the rest. -/
abbrev Reg : Type := net.roundShape.Port ⊕ Cells net.roundShape s ⊕ Cells net.roundShape s ⊕ Work net s

set_option synthInstance.maxSize 16384 in
instance : DecidableEq (Reg net s) := inferInstance

/-- A part of the simulator, with the argument `E`. -/
abbrev Routine (E : Type) : Type 1 := Program net.cipherShape (Control net s) (Reg net s) E

/-- The contents of the registers, by name. Between two calls, those with a default have that value. -/
@[ext] structure Memory (V : Type) [Zero V] where
  /-- The attacker's query and response words. -/
  port : net.roundShape.Port → V
  /-- The table for what the attacker knows. -/
  old : Table net.roundShape s V
  /-- The table for that and the requested answer. It is empty between two calls. -/
  new : Table net.roundShape s V
  /-- The requested entry: the control data of the query, and its answer. -/
  asked : Option net.roundShape.Request := none
  reply : V := 0
  /-- The log of completed cycles. -/
  logKey : Fin s → Option net.Key := fun _ => none
  logWord : Fin s → net.Coord → V := 0
  /-- The cipher's answer for each outer pair of slots. -/
  outer : (Slot net s × Slot net s) × Fin net.d → V := 0
  /-- Which cells of the new table hold old entries. -/
  flag : Fin s → Bool := fun _ => false
  /-- Which coordinates of the complete cycles are free. -/
  free : Fin s × Fin (net.r + net.d) → Bool := fun _ => false
  /-- The cipher's answer for each complete cycle, while it is being erased from the table. -/
  far : Fin s × Fin net.d → V := 0

variable {net s}

/-- The memory as the state of a program. -/
def Memory.state [Zero V] (m : Memory net s V) : Control net s × (Reg net s → V) :=
  ((m.old.1, m.new.1, m.asked, m.logKey, m.flag, m.free),
    Sum.elim m.port <| Sum.elim m.old.2 <| Sum.elim m.new.2 <| Sum.elim (fun _ => m.reply) <|
      Sum.elim (fun k => m.logWord k.1 k.2) <| Sum.elim m.outer m.far)

/-! ## Names for the registers -/

namespace Reg
def port (i : net.roundShape.Port) : Reg net s := .inl i
def old (k : Cells net.roundShape s) : Reg net s := .inr (.inl k)
def new (k : Cells net.roundShape s) : Reg net s := .inr (.inr (.inl k))
def reply : Reg net s := .inr (.inr (.inr (.inl ())))
def log (j : Fin s) (c : net.Coord) : Reg net s := .inr (.inr (.inr (.inr (.inl (j, c)))))
def outer (k : (Slot net s × Slot net s) × Fin net.d) : Reg net s := .inr (.inr (.inr (.inr (.inr (.inl k)))))
def far (k : Fin s × Fin net.d) : Reg net s := .inr (.inr (.inr (.inr (.inr (.inr k)))))
end Reg

namespace Control
variable (c : Control net s)
def oldTag : Fin s → Option net.roundShape.Tag := c.1.1
def newTag : Fin s → Option net.roundShape.Tag := c.2.1.1
def asked : Option net.roundShape.Request := c.2.2.1
def logKey : Fin s → Option net.Key := c.2.2.2.1
def flag : Fin s → Bool := c.2.2.2.2.1
def free : Fin s × Fin (net.r + net.d) → Bool := c.2.2.2.2.2
def setAsked (a : Option net.roundShape.Request) : Control net s := (c.1, c.2.1, a, c.logKey, c.flag, c.free)
def setLogKey (a : Fin s → Option net.Key) : Control net s := (c.1, c.2.1, c.asked, a, c.flag, c.free)
def setFlag (a : Fin s → Bool) : Control net s := (c.1, c.2.1, c.asked, c.logKey, a, c.free)
def setFree (a : Fin s × Fin (net.r + net.d) → Bool) : Control net s := (c.1, c.2.1, c.asked, c.logKey, c.flag, a)
end Control

/-- Where the old table is. -/
def oldTable : TableAt net.roundShape s (Control net s) (Reg net s) where
  get c := c.1
  set c l := (l, c.2)
  cell := Reg.old
  cell? := Sum.elim (fun _ => none) (Sum.elim some fun _ => none)

/-- Where the new table is. -/
def newTable : TableAt net.roundShape s (Control net s) (Reg net s) where
  get c := c.2.1
  set c l := (c.1, l, c.2.2)
  cell := Reg.new
  cell? := Sum.elim (fun _ => none) (Sum.elim (fun _ => none) (Sum.elim some fun _ => none))

/-- The query point, from its control data and the words of the port. -/
def queryPoint {σ : Shape} (request : σ.Request) (port : σ.Port → V) : Point σ V :=
  ⟨request.1, request.2, fun i => port (.inl i)⟩

/-! ## Reading and changing one part of the memory -/

namespace Memory
variable [Zero V] (m : Memory net s V)

theorem state_asked : Control.asked m.state.1 = m.asked := rfl
theorem state_logKey : Control.logKey m.state.1 = m.logKey := rfl
theorem state_free : Control.free m.state.1 = m.free := rfl
@[simp] theorem state_port (i : net.roundShape.Port) : m.state.2 (.port i) = m.port i := rfl
@[simp] theorem state_old (k : Cells net.roundShape s) : m.state.2 (.old k) = m.old.2 k := rfl
@[simp] theorem state_new (k : Cells net.roundShape s) : m.state.2 (.new k) = m.new.2 k := rfl
@[simp] theorem state_reply : m.state.2 .reply = m.reply := rfl
@[simp] theorem state_log (j : Fin s) (c : net.Coord) : m.state.2 (.log j c) = m.logWord j c := rfl
@[simp] theorem state_outer (k : (Slot net s × Slot net s) × Fin net.d) : m.state.2 (.outer k) = m.outer k := rfl
@[simp] theorem state_far (k : Fin s × Fin net.d) : m.state.2 (.far k) = m.far k := rfl

theorem forall_word {P : V → Prop} (port : ∀ i, P (m.port i)) (old : ∀ k, P (m.old.2 k))
    (new : ∀ k, P (m.new.2 k)) (reply : P m.reply) (log : ∀ j c, P (m.logWord j c)) (outer : ∀ k, P (m.outer k))
    (far : ∀ k, P (m.far k)) : ∀ w, P (m.state.2 w) := by
  rintro (_ | _ | _ | _ | _ | _ | _)
  exacts [port _, old _, new _, reply, log _ _, outer _, far _]

theorem state_set_reply (v : V) : { m with reply := v }.state = (m.state.1, Function.update m.state.2 .reply v) :=
  Prod.ext rfl (funext fun w => by rcases w with _ | _ | _ | _ | _ <;> simp [state, Reg.reply])

theorem put_old (T : Table net.roundShape s V) : oldTable.put m.state T = { m with old := T }.state :=
  Prod.ext rfl (funext fun w => by rcases w with _ | _ | _ <;> rfl)

theorem put_new (T : Table net.roundShape s V) : newTable.put m.state T = { m with new := T }.state :=
  Prod.ext rfl (funext fun w => by rcases w with _ | _ | _ | _ <;> rfl)

theorem varies_port : Varies (fun a => { m with port := a }.state) Reg.port where
  injective _ _ h := by simpa [Reg.port] using h
  outside := by rintro (k | _) h _ _ <;> first | rfl | exact absurd rfl (h k)

theorem varies_new : Varies (fun a => { m with new := (m.new.1, a) }.state) Reg.new where
  injective _ _ h := by simpa [Reg.new] using h
  outside := by rintro (_ | _ | k | _) h _ _ <;> first | rfl | exact absurd rfl (h k)

theorem varies_outer : Varies (fun a => { m with outer := a }.state) Reg.outer where
  injective _ _ h := by simpa [Reg.outer] using h
  outside := by rintro (_ | _ | _ | _ | _ | k | _) h _ _ <;> first | rfl | exact absurd rfl (h k)

theorem varies_far : Varies (fun a => { m with far := a }.state) Reg.far where
  injective _ _ h := by simpa [Reg.far] using h
  outside := by rintro (_ | _ | _ | _ | _ | _ | k) h _ _ <;> first | rfl | exact absurd rfl (h k)

theorem varies_log (j : Fin s) :
    Varies (fun a => { m with logWord := Function.update m.logWord j a }.state) (Reg.log j) where
  injective _ _ h := by simpa [Reg.log] using h
  inside := by simp
  outside := by
    rintro (_ | _ | _ | _ | ⟨j', c⟩ | _) h _ _ <;> try rfl
    have ne : j' ≠ j := fun e => h c (e ▸ rfl)
    simp [state, ne]

end Memory
end QuantumIdealCipher.Sim
