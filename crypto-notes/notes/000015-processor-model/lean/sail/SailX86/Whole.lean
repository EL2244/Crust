import SailX86.Step
import Isa.Fetch
/-! # The statement for a run (trusted) -/
noncomputable section
namespace SailX86
open Sail Sail.ConcurrencyInterfaceV1 _root_.X86 _root_.X86.Functions Register Isa Isa.Core Isa.X86 Isa.X86.Dec


/-- The instruction at the program counter, with its length -/
def current (s : State) : Option (Instr × Nat) := decode (s.mem.bytes s.rip 15)
/-- The step with the event e is one that the pages and the processor allow: the access, the bytes of the instruction, its features. -/
def Inside (T : Setup) (σ : St) (s : State) (e : Event) : Prop :=
  Allowed T e ∧ ∀ i k, current s = some (i, k) →
    (∀ j < k, T.can (·.r) (s.rip + BitVec.ofNat 64 j) ∧ T.can (·.x) (s.rip + BitVec.ofNat 64 j)) ∧ ∀ f ∈ needs (s.mem.bytes s.rip 15) i, f.holds σ
def Stays (T : Setup) (σ : St) (o : Observer) : Nat → (Nat → Loc → W) → State → Prop
  | 0, _, _ => True
  | n + 1, u, s => ∀ s' e, stepM X86.fetch o (u 0) s = some (s', e) → Inside T σ s e ∧ Stays T σ o n (fun t => u (t + 1)) s'
/-- The log L is what n steps of our run tell, the latest first. -/
def Told (o : Observer) : Nat → (Nat → Loc → W) → State → List Entry → Prop
  | 0, _, _, L => L = []
  | n + 1, u, s, L => ∃ i k s' e A B, current s = some (i, k) ∧ stepM X86.fetch o (u 0) s = some (s', e) ∧ Tells (due i s e) e A ∧
      Told o n (fun t => u (t + 1)) s' B ∧ L = B ++ A

/-- For some choice u of the values that our model leaves unspecified, Sail follows our run on the code in memory step by step, without a fault; memory changes only at bytes
that our run stores, and Sail's data accesses are those of our events.  The statement has its content together with theorems for all u. -/
def Simulates : Prop :=
  ∀ (T : Setup) (o : Observer) (s : State) (σ : St), Rel T s σ →
    ∃ u, ∀ n s' es, runM X86.fetch o n u s = some (s', es) → Stays T σ o n u s →
      ∃ τ, sailSteps n σ = .ok () τ ∧ Rel T s' τ ∧ Same T σ τ ∧
        (∀ a, (∀ e ∈ es, e.isStore → ∀ j < e.size, a ≠ T.pa (e.addr + BitVec.ofNat 64 j)) → τ.mem[a]? = σ.mem[a]?) ∧
        ∃ L, get τ __log = L ++ get σ __log ∧ Told o n u s L

/-- Our run from s with the events es and Sail's from σ, in step: before each step the states are related (so the program counter, the registers and what the step shows are
Sail's), and the step changes and logs the bytes of its event. -/
inductive Walk (T : Setup) (o : Observer) : State → St → List Event → State → St → Prop
  | done : Rel T s σ → Walk T o s σ [] s σ
  | more : Rel T s σ → current s = some (i, k) → stepM X86.fetch o u s = some (s1, e) → sailStep σ = .ok () σ1 → Same T σ σ1 → Frame T e σ σ1 → Logs (due i s e) e σ σ1 →
      Walk T o s1 σ1 es s' τ → Walk T o s σ (e :: es) s' τ
/-- Simulates, step by step -/
def Walks : Prop :=
  ∀ (T : Setup) (o : Observer) (s : State) (σ : St), Rel T s σ →
    ∃ u, ∀ n s' es, runM X86.fetch o n u s = some (s', es) → Stays T σ o n u s → ∃ τ, Walk T o s σ es s' τ

end SailX86
