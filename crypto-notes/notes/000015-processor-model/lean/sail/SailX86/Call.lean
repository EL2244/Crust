import SailX86.Whole
import Isa.Bytes
import Compose.Core
/-! # The statements for calls and contracts (trusted) -/
noncomputable section
namespace SailX86
open Sail Sail.ConcurrencyInterfaceV1 _root_.X86 _root_.X86.Functions Register Isa Isa.Core Isa.X86 Isa.X86.Dec


/-- The image and the 14 bytes behind it lie in readable and executable pages. -/
def Pages (T : Setup) (I : Image) (base : W) : Prop := ∀ k < I.bytes.length + 14, T.can (·.r) (base + BitVec.ofNat 64 k) ∧ T.can (·.x) (base + BitVec.ofNat 64 k)
/-- The processor has what the instruction at a needs. -/
def Has (σ : St) (m : Mem) (a : W) : Prop := ∀ i n, decode (m.bytes a 15) = some (i, n) → ∀ f ∈ needs (m.bytes a 15) i, f.holds σ

/-- The place of the mask among the words that i shows to o -/
def maskAt (o : Observer) (i : Instr) : Nat :=
  (i.effect.map fun μ => (μ.leaks ++ [LeakRule.reload, .prefetch, .bitMask].flatMap fun r => if o.contains r then r.shows i μ else []).length).getD 0
/-- due, in terms of the event and the code alone -/
def dueAt (o : Observer) (code : Mem) (e : Event) (j : Nat) : Prop :=
  ∃ i n, decode (code.bytes e.rip 15) = some (i, n) ∧ j < e.size ∧ (Shows.accessMask i ≠ [] → e.isStore → (e.leaks.getD (maskAt o i) 0).getLsbD (j / maskBytes i.mn))
/-- Our machine runs from s to s' with the events es, for some choice of the values that it leaves unspecified, and Sail from σ to τ without a fault, in step: before and after each step the states are
related, so that the program counter and the words shown are Sail's.  The instruction lies in the image and its access has F.  The step changes and logs the bytes that the event and the code
(the image and the 14 bytes behind it) tell.  What our states hold in memory that cannot be read is not said of Sail. -/
inductive Goes (T : Setup) (o : Observer) (I : Image) (base : W) (code : Mem) (F : Event → Prop) : State → St → List Event → State → St → Prop
  | done : Rel T s σ → Goes T o I base code F s σ [] s σ
  | more : Rel T s σ → stepM X86.fetch o u s = some (s1, e) → I.Runs base e → F e → sailStep σ = .ok () σ1 → Same T σ σ1 → Frame T e σ σ1 → Logs (dueAt o code e) e σ σ1 →
      Goes T o I base code F s1 σ1 es s' τ → Goes T o I base code F s σ (e :: es) s' τ

/-- Image.SysV with Sail as the processor, on any pages that allow the accesses of the signature and a processor that has the instructions of the trace: the result, the saved registers, the stores, what is left behind (but for PF and AF, which our
model lacks), and instructions, accesses and words shown that are a function of the addresses. -/
def SysVOn (I : Image) (places : W → Prop) (o : Observer) (g : Sig) (spec : List (List Byte) → W → List (List Byte) → Prop) : Prop :=
  I.Possible places ∧ ∀ base, I.At places base → ∃ (trace : List W → List Event) (pad : List W → W → List Event)
      (regs : (Loc → W) → List Byte → Loc → W) (stack : (Loc → W) → List Byte → List Byte), (∀ x r, Image.Idle (pad x r)) ∧
    ∀ T σ s, Rel T s σ → Pages T I base → (∀ e ∈ trace (g.addrs s.reg) ++ pad (g.addrs s.reg) (s.mem.word (s.reg rsp) 8 0), Has σ s.mem e.rip) →
      (∀ e, g.Safe (I.symbols base) I.program s.reg e → Allowed T e) →
      g.Pre (I.symbols base) I.program s → I.In base s.mem → Apart base I.bytes.length (g.floor s.reg) g.stack →
      (∀ i a, g.args[i]? = some a → a.out = true → Apart base I.bytes.length (s.reg (argReg i)) a.size) →
      ∃ τ s', Goes T o I base s.mem (g.Safe (I.symbols base) I.program s.reg) s σ (trace (g.addrs s.reg) ++ pad (g.addrs s.reg) s'.rip) s' τ ∧
        g.Post s s' ∧ spec (g.bufs false s.reg s.mem) (s'.reg rax) (g.bufs true s.reg s'.mem) ∧
        (g.clears = true →
          (∀ l, l ≠ rax → s'.reg l = regs s.reg (s.mem.bytes (g.floor s.reg) (g.stack + 8)) l) ∧
          s'.mem.bytes (g.floor s.reg) g.stack = stack s.reg (s.mem.bytes (g.floor s.reg) (g.stack + 8)))

/-- Image.Valid in the same way, for a contract that names its exit -/
def ValidOn (I : Image) (places : W → Prop) (o : Observer) (c : Contract) (f : List W → List W) (P : List W → Prop) : Prop :=
  c.exit ≠ .any ∧ I.Possible places ∧ ∀ base, I.At places base → ∃ (tr : (Nat → W) → List W → List Event) (pad : (Nat → W) → List W → W → List Event), (∀ β x r, Image.Idle (pad β x r)) ∧
    ∀ T σ β x s r, Rel T s σ → Pages T I base → c.exit.Is (I.symbols base) β x (f x) r →
      (∀ e ∈ tr β (c.pub.map (x.getD · 0)) ++ pad β (c.pub.map (x.getD · 0)) r, Has σ s.mem e.rip) → (∀ e, Event.Safe β (c.all I.program) e → Allowed T e) →
      Layout (I.symbols base) I.program c β → c.Pre (I.symbols base) I.program β x s → P x →
      I.In base s.mem → (∀ r ∈ c.regions, r.w = true → Apart base I.bytes.length (addr β r.base r.lo) (r.hi - r.lo)) →
      ∃ τ s', Goes T o I base s.mem (Event.Safe β (c.all I.program)) s σ (tr β (c.pub.map (x.getD · 0)) ++ pad β (c.pub.map (x.getD · 0)) s'.rip) s' τ ∧
        c.Post (I.symbols base) I.program β x (f x) s s'

/-- Sail as the processor of Compose, for other contracts; the instructions that run lie at addresses with K -/
def Ends (I : Image) (base : W) (o : Observer) (K : W → Prop) : Compose.Cpu := fun s may Q => I.In base s.mem →
  ∀ T σ, Rel T s σ → Pages T I base → (∀ a, K a → Has σ s.mem a) → (∀ st a, may st a → T.can (if st then (·.w) else (·.r)) a) →
    ∃ es τ s', Goes T o I base s.mem (fun e => K e.rip ∧ ∀ j < e.size, may e.isStore (e.addr + BitVec.ofNat 64 j)) s σ es s' τ ∧ Q s'

/-- The premises on Sail can hold for every state of ours whose flags are bits and whose MXCSR has 16 bits, with the code in the first 2 MB, loads from the first 4 MB and stores to the upper half of them. -/
def Hosted (I : Image) (base : W) : Prop := ∀ s : State, (∀ l ∈ [Loc.cf, .zf, .sf, .of], (s.reg l).toNat < 2) → (s.reg Loc.mxcsr).toNat < 2 ^ 16 →
  ∃ T σ, Rel T s σ ∧ Pages T I base ∧ (∀ a, Has σ s.mem a) ∧ ∀ e : Event, e.size = 0 ∨ e.addr.toNat + e.size ≤ 2 ^ 22 ∧ (e.isStore → 2 ^ 21 ≤ e.addr.toNat) → Allowed T e

end SailX86
