import SailArm.Relation
import Armv9.Fetch
import Isa.Fetch
/-! # The statement for one instruction (trusted) -/
noncomputable section
namespace SailArm
open Sail Armv9 Armv9.Functions Register Isa Isa.Core Isa.A64 Isa.A64.Decode

/-- One step of the processor: what the main loop of Sail's emulator does for an instruction, without __CycleEnd (timers, counters of cycles): time stands still. -/
def sailStep : SailM Unit := do
  writeReg SEE (-1)
  __TopLevel ()

/-- The address that an operand names: a label, a symbol or an offset from the following instruction. -/
def place : Operand → Option E
  | .mem m => if m.base.isSome || m.index.isSome then none else some m.addr
  | t => t.target

/-- A branch, adr or adrp names the address at the offset that the word gives. -/
def Linked (off : Option W) (ops : List Operand) (sym : Sym → W) (pc : W) : Prop :=
  ∀ o, off = some o → ∃ t a, ops = [t] ∧ place t = some a ∧ ∀ reg ld, a.eval sym (pc + 4) reg ld = pc + o

/-- The words (mask, bits) that need a feature: mrs and msr of DIT; sb; SVE; paciasp and autiasp; br and blr; aese, aesd, aesmc, aesimc; pmull of 64 bits;
eor3, bcax, rax1, xar; sdot and udot; tbl, tbx and rdvl of SVE -/
def patterns : Need → List (BitVec 32 × BitVec 32)
  | .dit => [(0xffdfffe0, 0xd51b42a0), (0xfffffeff, 0xd503405f)]
  | .sb => [(0xffffffff, 0xd50330ff)]
  | .sve2 => [(0x1e000000, 0x04000000)]
  | .noPac => [(0xffffffff, 0xd503233f), (0xffffffff, 0xd50323bf)]
  | .noBti => [(0xffdffc1f, 0xd61f0000)]
  | .aes => [(0xffffcc00, 0x4e284800)]
  | .pmull => [(0xbfe0fc00, 0x0ee0e000)]
  | .sha3 => [(0xffc08000, 0xce000000), (0xffe0fc00, 0xce608c00), (0xffe00000, 0xce800000)]
  | .dot => [(0x9f20fc00, 0x0e009400), (0x9f00f400, 0x0f00e000)]
  | .vl128 => [(0xff20fc00, 0x05203000), (0xff20fc00, 0x05202c00), (0xfffff800, 0x04bf5000)]
def needs (w : BitVec 32) : List Need := [.dit, .sb, .sve2, .noPac, .noBti, .aes, .pmull, .sha3, .dot, .vl128].filter fun f => (patterns f).any fun p => w &&& p.1 == p.2

/-- Where our model takes a step by the instruction i, under any observer, Sail fetches, decodes and executes the word w, and ends at EL0 (so that no exception was taken) in a state related to ours, for some choice of the values that ours leaves unspecified;
it reads and writes the bytes of our step's access, its memory changes only at those that our step stores, and its system registers and tables stay.  The next address is below 2^55. -/
def Refines (w : BitVec 32) (i : Ins) (off : Option W) : Prop :=
  ∀ (T : Setup) (σ : St) (s s' : State) (e : Event) (μ : Micro) (x : Instr) sym u,
    Rel T s σ → CodeAt T s.rip w σ → (∀ f ∈ needs w, f.holds T σ) → x.mn = .a i → Linked off x.ops sym s.rip → sem x = some μ → μ.step sym (s.rip + 4) u s = some (s', e) →
    Allowed T e → s'.rip.toNat < 2 ^ 55 →
    ∃ u' s'' τ, μ.step sym (s.rip + 4) u' s = some (s'', e) ∧ sailStep σ = .ok () τ ∧ Rel T s'' τ ∧ Frame T e σ τ ∧ Same T σ τ ∧ Touched T e σ τ

/-- The same for an instruction without symbols, under the observer o -/
def RefinesWord (w : BitVec 32) (x : Instr) : Prop :=
  ∀ (T : Setup) (σ : St) (s s' : State) (e : Event) (μ : Micro) (o : Observer) sym u,
    Rel T s σ → CodeAt T s.rip w σ → (∀ f ∈ needs w, f.holds T σ) → sem (x.seenBy o) = some μ → μ.step sym (s.rip + 4) u s = some (s', e) →
    Allowed T e → s'.rip.toNat < 2 ^ 55 →
    ∃ u' s'' τ, μ.step sym (s.rip + 4) u' s = some (s'', e) ∧ sailStep σ = .ok () τ ∧ Rel T s'' τ ∧ Frame T e σ τ ∧ Same T σ τ ∧ Touched T e σ τ

/-- The address of a symbol is one instruction of our model and two of the processor (adrp, add); o is the offset from the page of the first. -/
def RefinesAdr (w w' : BitVec 32) (d : Nat) (o : W) : Prop :=
  ∀ (T : Setup) (σ : St) (s s' : State) (e : Event) (μ : Micro) (x : Instr) l disp sym u,
    Rel T s σ → CodeAt T s.rip w σ → CodeAt T (s.rip + 4) w' σ → sym l + disp = (s.rip &&& ~~~0xfff#64) + o →
    x.mn = .a (.adr d) → x.ops = [.mem { sym := some l, disp }] → sem x = some μ → μ.step sym (s.rip + 8) u s = some (s', e) → s.rip.toNat + 8 < 2 ^ 55 →
    ∃ τ, (sailStep >>= fun _ => sailStep) σ = .ok () τ ∧ Rel T s' τ ∧ Frame T e σ τ ∧ Same T σ τ ∧ Touched T e σ τ

/-! ## Programs -/

/-- k steps -/
def sailSteps : Nat → SailM Unit
  | 0 => pure ()
  | k + 1 => sailStep >>= fun _ => sailSteps k

/-- An assembled program: its words, the number of the first word of each instruction (and of the end), the words that the linker fills. -/
structure Image where
  words : List (BitVec 32)
  pos : List Nat
  holes : List Nat

/-- w, w' are adrp xd and add xd, xd, at the address pc, for the address t. -/
def Resolves (w w' : BitVec 32) (d : Nat) (pc t : W) : Prop :=
  w &&& 0x9f000000#32 = 0x90000000#32 ∧ w' &&& 0xffc00000#32 = 0x91000000#32 ∧ d < 31 ∧ (w.extractLsb' 0 5).toNat = d ∧ (w'.extractLsb' 0 5).toNat = d ∧ (w'.extractLsb' 5 5).toNat = d ∧
  t = (pc &&& ~~~0xfff#64) + (((w.extractLsb' 5 19 +++ w.extractLsb' 29 2) +++ 0#12).signExtend 64 + (w'.extractLsb' 10 12).setWidth 64)

/-- The words J lie at base: those of I, and in its holes what gives the addresses of symbols. -/
def Image.loaded (I : Image) (p : Program) (T : Setup) (sym : Sym → W) (base : W) (σ : St) : Prop :=
  base.toNat + 4 * I.words.length < 2 ^ 55 ∧ (∀ i, sym (.code i) = base + BitVec.ofNat 64 (4 * I.pos.getD i 0)) ∧
  ∃ J : Nat → BitVec 32, (∀ k < I.words.length, CodeAt T (base + BitVec.ofNat 64 (4 * k)) (J k) σ) ∧ (∀ k w, I.words[k]? = some w → k ∉ I.holes → J k = w) ∧
    ∀ (i : Nat) (x : Instr) d l disp, p.code[i]? = some x → x.mn = .a (.adr d) → x.ops = [.mem { sym := some l, disp }] →
      Resolves (J (I.pos.getD i 0)) (J (I.pos.getD i 0 + 1)) d (sym (.code i)) (sym l + disp)

/-- The steps of Sail for a run of ours: one for each word up to the next instruction (adrp and add; nop that pads), but behind b and ret. -/
def sailCount (env : Env) (es : List Event) : Nat :=
  (es.map fun e => match env.code e.rip with | some (x, next) => if x.mn = .a .b ∨ x.mn = .a .ret then 1 else (next - e.rip).toNat / 4 | none => 0).sum

/-- For some choice u of the values that our model leaves unspecified, every run of it inside the program p, with accesses to pages that allow them, is a run of Sail on the words of I, instruction by instruction (a prefix of a run is a run),
between related states and without an exception (Same: ESR, ELR and SPSR stay); Sail reads and writes the bytes of our run's accesses, and its memory changes only at bytes that our run stores. -/
def Simulates (p : Program) (I : Image) : Prop :=
  ∀ (T : Setup) (base : W) (env : Env) (s : State) (σ : St),
    Loaded env p → I.loaded p T env.sym base σ → Rel T s σ → ∃ u, ∀ n s' es, run env n u s = some (s', es) → s'.rip.toNat < 2 ^ 55 →
    (∀ e ∈ es, Allowed T e ∧ ∃ i < p.code.length, e.rip = env.sym (.code i) ∧ ∀ f ∈ needs (I.words.getD (I.pos.getD i 0) 0), f.holds T σ) →
    ∃ τ, sailSteps (sailCount env es) σ = .ok () τ ∧ Rel T s' τ ∧ Same T σ τ ∧
      (∀ a, (∀ e ∈ es, e.isStore → ∀ j < e.size, a ≠ T.pa (e.addr + BitVec.ofNat 64 j)) → τ.mem[a]? = σ.mem[a]?) ∧
      τ.accesses = σ.accesses ++ es.flatMap fun e => span T e.addr e.size e.isStore

/-- The machine that fetches from its own memory.  For some choice u of the values that our model leaves unspecified, every run of it is a run of Sail, step for step, if its instructions lie in pages
that can be read and executed, the processor has them, and its accesses go to pages that allow them. -/
def Follows : Prop :=
  ∀ (T : Setup) (o : Observer) (s : State) (σ : St), Rel T s σ → ∃ u, ∀ n s' es, runM A64.fetch o n u s = some (s', es) → s'.rip.toNat < 2 ^ 55 →
    (∀ e ∈ es, Allowed T e ∧ e.rip.toNat < 2 ^ 55 ∧ T.can (·.r) e.rip ∧ T.can (·.x) e.rip ∧ ∀ w, CodeAt T e.rip w σ → ∀ f ∈ needs w, f.holds T σ) →
    ∃ τ, sailSteps n σ = .ok () τ ∧ Rel T s' τ ∧ Same T σ τ ∧
      (∀ a, (∀ e ∈ es, e.isStore → ∀ j < e.size, a ≠ T.pa (e.addr + BitVec.ofNat 64 j)) → τ.mem[a]? = σ.mem[a]?) ∧
      τ.accesses = σ.accesses ++ es.flatMap fun e => span T e.addr e.size e.isStore

/-- Barriers have no effect and traps no step, so their words are stated apart. -/
def marked : Ins → BitVec 32 → Bool
  | .barrier .sb, w => w == 0xd50330ff#32
  | .barrier .dsb, w => w == 0xd503379f#32
  | .barrier .isb, w => w == 0xd5033fdf#32
  | .udf, w => w &&& 0xffff0000#32 == 0#32 || w &&& 0xffe0001f#32 == 0xd4200000#32
  | _, _ => true
/-- Every instruction has such a word, and the words between one that falls through and the next are nop. -/
def Marked (p : Program) (I : Image) : Prop := ∀ (k : Nat) (x : Instr), p.code[k]? = some x → ∃ i a b w, x.mn = .a i ∧ I.pos[k]? = some a ∧ I.pos[k + 1]? = some b ∧
  I.words[a]? = some w ∧ marked i w = true ∧ (i = .b ∨ i = .ret ∨ i = .udf ∨ (∃ d, i = .adr d) ∨ ∀ t, a < t → t < b → I.words[t]? = some 0xd503201f#32)

/-- The hypotheses of Simulates can hold: at any instruction, for all registers whose flags are bits, all memory above the code, with 2 MB that can be written. -/
def Inhabited' (p : Program) (I : Image) : Prop :=
  ∀ i (reg : Loc → W) (mem : Mem), (∀ l ∈ [nLoc, zLoc, cLoc, vLoc, ditLoc], (reg l).toNat < 2) → ∃ T base env s σ, Loaded env p ∧ I.loaded p T env.sym base σ ∧ Rel T s σ ∧
    s.rip = env.sym (.code i) ∧ s.reg = reg ∧ (∀ a : W, 4 * I.words.length ≤ a.toNat → s.mem a = mem a) ∧ (∀ a : W, a.toNat / 2 ^ 21 = 1 → T.can (·.w) a) ∧ ∀ f : Need, f.holds T σ

end SailArm
