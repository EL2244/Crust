import SailX86.WP
import X86
import Isa.Run
import Isa.X86.Decode.Fields
/-! # The relation between states of sail-x86 and states of our model (trusted) -/
noncomputable section
namespace SailX86
open Sail Sail.ConcurrencyInterfaceV1 _root_.X86 _root_.X86.Functions Register Isa Isa.Core Isa.X86 Isa.X86.Dec

/-- The settings.  Translates (below) asks more of the system registers. -/
structure Cfg (σ : St) : Prop where
  toTotal : Total σ
  long : get σ cur_mode = ProcessorMode.LongMode
  -- system_mode off (the model's user-mode emulator): no interrupt is delivered; not a guest with extended page tables
  user : get σ system_mode = false
  ept : get σ ept_active = false
  guest : get σ in_vmx_non_root = false
  running : get σ system_state = SystemState.SysRunning
  -- no breakpoint, no single step, not after a load of SS; the direction flag is clear
  dr7 : get σ DR7 = 0x400#64
  tf : get σ TF = 0#1
  df : get σ DF = 0#1
  shadow : get σ ss_shadow = (0 : Nat)
  -- vector instructions do not trap
  ts : (get σ CR0).extractLsb' 2 2 = 0#2
  osxsave : (get σ CR4).extractLsb' 18 1 = 1#1
  xcr0 : (get σ XCR0).extractLsb' 1 2 = 3#2
  -- MXCSR takes its low 16 bits, and the others are clear (on AMD: no misaligned mode)
  mxMask : get σ MXCSR_MASK &&& 0xffff#32 = 0xffff#32
  mx : (get σ __mxcsr).extractLsb' 16 16 = 0#16

/-- What some instructions need beyond that. -/
inductive Need | adx | bmi | avx512 | ifma | vbmi2 | vbmi | vnni | aesni | vaes | popcnt | gfni | fma
  deriving DecidableEq
def Need.holds (σ : St) : Need → Prop
  | .adx => get σ has_adx = true
  | .bmi => get σ has_bmi1 = true ∧ get σ has_bmi2 = true
  | .avx512 => get σ has_avx512f = true ∧ get σ has_avx512vl = true ∧ get σ has_avx512bw = true ∧ get σ has_avx512dq = true ∧ (get σ XCR0).extractLsb' 5 3 = 7#3
  | .ifma => get σ has_avx512_ifma = true
  | .vbmi2 => get σ has_avx512_vbmi2 = true
  | .vbmi => get σ has_avx512_vbmi = true
  | .vnni => get σ has_avx512_vnni = true
  | .aesni => get σ has_aesni = true
  | .vaes => get σ has_vaes = true
  | .popcnt => get σ has_popcnt = true
  | .gfni => get σ has_gfni = true
  | .fma => get σ has_fma = true

/-- What an instruction may write. -/
def work (r : Register) : Bool := [GPR, ZMM, KREG, CF, PF, AF, ZF, SF, OF, __mxcsr, next_rip, decode_pos, rip_rel_pending, rip_rel_disp, __log].contains r
/-- What a step may write: that, and Sail's bookkeeping around an instruction. -/
def scratch (r : Register) : Bool := work r || [RIP, insn_start, fault_pending, event_delivered, rep_trap_rf, pending_dbp, open_dbp, RF, ss_shadow, sti_shadow].contains r

structure Page where
  pa : Nat
  r : Bool
  w : Bool
  x : Bool

/-- The pages of 4,096 bytes that the code uses, by virtual address / 4096, and the physical bytes on which translation depends. -/
structure Setup where
  page : Nat → Option Page
  table : Nat → Prop
  aligned : ∀ p a, page p = some a → a.pa % 4096 = 0 ∧ a.pa < 2 ^ 52 ∧ p < 2 ^ 35
  /-- a writable page has one address -/
  alone : ∀ p q a b, page p = some a → page q = some b → a.w → a.pa = b.pa → p = q
  /-- a writable page is readable, not executable, and holds no translation table -/
  wr : ∀ p a, page p = some a → a.w → a.r ∧ ¬ a.x ∧ ∀ i < 4096, ¬ table (a.pa + i)

def Setup.at (T : Setup) (va : W) : Option Page := T.page (va.toNat / 4096)
def Setup.can (T : Setup) (f : Page → Bool) (va : W) : Prop := ∃ a, T.at va = some a ∧ f a = true
def Setup.pa (T : Setup) (va : W) : Nat := ((T.at va).map (·.pa)).getD 0 + va.toNat % 4096

structure Same (T : Setup) (σ τ : St) : Prop where
  regs : ∀ r, scratch r = false → get τ r = get σ r
  tables : ∀ a, T.table a → τ.mem[a]? = σ.mem[a]?

def right : PTAccess → Page → Bool
  | .PT_Write => (·.w) | .PT_Execute => (·.x) | .PT_Read => (·.r) | _ => fun _ => false

/-- Sail's own translation gives the pages of T and writes nothing (accessed and dirty bits are set), in every state with these system registers and tables. -/
def Translates (T : Setup) (σ : St) : Prop :=
  ∀ τ, Same T σ τ → Cfg τ → ∀ acc va, T.can (right acc) va → translate_addr va acc τ = .ok (BitVec.ofNat 64 (T.pa va)) τ

structure Sys (T : Setup) (σ : St) : Prop where
  toCfg : Cfg σ
  mmu : Translates T σ

def MemRel (T : Setup) (m : Mem) (σ : St) : Prop := ∀ va, T.can (·.r) va → σ.mem[T.pa va]? = some (m va)

/-- The bytes bs lie at pc, in executable pages. -/
def CodeAt (T : Setup) (pc : W) (bs : List Byte) (σ : St) : Prop :=
  bs.length ≤ 15 ∧ ∀ i b, bs[i]? = some b → T.can (·.x) (pc + BitVec.ofNat 64 i) ∧ σ.mem[T.pa (pc + BitVec.ofNat 64 i)]? = some b

def G (σ : St) (n : Nat) : W := (get σ GPR)[n]!
def Z (σ : St) (n : Nat) : BitVec 512 := (get σ ZMM)[n]!
def K (σ : St) (n : Nat) : W := (get σ KREG)[n]!

structure Regs (reg : Loc → W) (σ : St) : Prop where
  g : ∀ n < 16, reg n = G σ n
  cf : reg Loc.cf = (get σ CF).setWidth 64
  zf : reg Loc.zf = (get σ ZF).setWidth 64
  sf : reg Loc.sf = (get σ SF).setWidth 64
  of : reg Loc.of = (get σ OF).setWidth 64
  mxcsr : reg Loc.mxcsr = (get σ __mxcsr).setWidth 64
  k : ∀ n < 8, reg (Loc.k n) = K σ n
  z : ∀ n < 32, ∀ l < 8, reg (Loc.v n l) = (Z σ n).extractLsb' (l * 64) 64

structure Rel (T : Setup) (s : State) (σ : St) : Prop where
  ok : Sys T σ
  regs : Regs s.reg σ
  mem : MemRel T s.mem σ
  pc : get σ RIP = s.rip

def Allowed (T : Setup) (e : Event) : Prop := ∀ j < e.size, T.can (if e.isStore then (·.w) else (·.r)) (e.addr + BitVec.ofNat 64 j)
def Frame (T : Setup) (e : Event) (σ τ : St) : Prop :=
  ∀ p, (e.isStore → ∀ j < e.size, p ≠ T.pa (e.addr + BitVec.ofNat 64 j)) → τ.mem[p]? = σ.mem[p]?

/-- An entry of the log of data accesses (patch 10): linear address, number of bytes, whether it writes. -/
abbrev Entry := W × Int × Bool
def Entry.has (x : Entry) (a : W) : Prop := ∃ j : Nat, (j : Int) < x.2.1 ∧ a = x.1 + BitVec.ofNat 64 j
/-- The entries L touch the bytes e.addr + j with D j and no others, write only if e is a store, and then write all of them.  How the bytes are split into entries is left open. -/
def Tells (D : Nat → Prop) (e : Event) (L : List Entry) : Prop :=
  (∀ x ∈ L, 0 < x.2.1 ∧ (x.2.2 → e.isStore) ∧ ∀ a, x.has a → ∃ j, D j ∧ a = e.addr + BitVec.ofNat 64 j) ∧
  ∀ j, D j → ∃ x ∈ L, x.2.2 = e.isStore ∧ x.has (e.addr + BitVec.ofNat 64 j)
def Logs (D : Nat → Prop) (e : Event) (σ τ : St) : Prop := ∃ L, get τ __log = L ++ get σ __log ∧ Tells D e L

end SailX86
