import SailArm.WP
import Armv9.V8Base
import Isa.Run
/-!
# The relation between states of sail-arm and states of our model (trusted: the statements are about it)
-/
noncomputable section
namespace SailArm
open Sail Armv9 Armv9.Functions Register Isa Isa.Core Isa.A64 Isa.A64.Decode

/-- A feature of the processor, as Sail's IsFeatureImplemented reads it. -/
def feat (σ : St) (f : Feature) : Bool := (get σ FeatureImpl)[num_of_Feature f]!

/-- EL0 runs under a kernel at EL2 (E2H and TGE set), not at EL1; this agrees with Sail's IsInHost when ns and rw3 of Cfg hold. -/
def inHost (σ : St) : Bool :=
  feat σ .FEAT_VHE && ((_get_HCR_EL2_Type_E2H (get σ HCR_EL2) +++ _get_HCR_EL2_Type_TGE (get σ HCR_EL2)) == 0b11#2)

/-- The SCTLR of the kernel. -/
def sctlr (σ : St) : BitVec 64 := if inHost σ then get σ SCTLR_EL2 else get σ SCTLR_EL1

/-- The settings.  Translates (below) asks more of the system registers. -/
structure Cfg (σ : St) : Prop where
  toTotal : Total σ
  -- AArch64 at EL0, in the Non-secure state, not in streaming mode
  el : (get σ PSTATE).EL = 0#2
  nRW : (get σ PSTATE).nRW = 0#1
  il : (get σ PSTATE).IL = 0#1
  sm : (get σ PSTATE).SM = 0#1
  aa64 : feat σ .FEAT_AA64EL0 = true
  ns : _get_SCR_EL3_Type_NS (get σ SCR_EL3) = 1#1
  nse : _get_SCR_EL3_Type_NSE (get σ SCR_EL3) = 0#1
  rw3 : _get_SCR_EL3_Type_RW (get σ SCR_EL3) = 1#1
  rw2 : _get_HCR_EL2_Type_RW (get σ HCR_EL2) = 1#1
  vhe : feat σ .FEAT_VHE = false → _get_HCR_EL2_Type_E2H (get σ HCR_EL2) = 0#1
  -- data: little endian, no alignment check
  e0e : _get_SCTLRType_E0E (sctlr σ) = 0#1
  align : _get_SCTLR_EL1_Type_A (sctlr σ) = 0#1
  -- floating point and SIMD do not trap
  fp1 : inHost σ = false → _get_CPACR_EL1_Type_FPEN (get σ CPACR_EL1) = 0b11#2
  fp2 : if feat σ .FEAT_VHE && _get_HCR_EL2_Type_E2H (get σ HCR_EL2) == 1#1 then _get_CPTR_EL2_Type_FPEN (get σ CPTR_EL2) = 0b11#2
        else _get_CPTR_EL2_Type_TFP (get σ CPTR_EL2) = 0#1
  fp3 : _get_CPTR_EL3_Type_TFP (get σ CPTR_EL3) = 0#1
  -- a parameter of Sail's model that it reads at writes to vectors
  svl : get σ __max_implemented_smeveclen ∈ [128, 256, 512, 1024, 2048]
  -- not halted, no single step, no debug event, no interrupt pending
  running : _get_EDSCR_Type_STATUS (get σ _EDSCR) = 0b000010#6
  noHalt : _get_EDSCR_Type_HDE (get σ _EDSCR) = 0#1
  noStep : _get_MDSCR_EL1_Type_SS (get σ MDSCR_EL1) = 0#1
  noCatch : get σ EDESR = 0#32
  noIrq : get σ __GIC_Pending = none
  noVse : _get_HCR_EL2_Type_VSE (get σ HCR_EL2) = 0#1
  noVi : _get_HCR_EL2_Type_VI (get σ HCR_EL2) = 0#1
  noVf : _get_HCR_EL2_Type_VF (get σ HCR_EL2) = 0#1
  -- two flags of Sail's emulator
  noReset : (get σ Branchtypetaken == .BranchType_RESET) = false
  noMagic : get σ __emulator_termination_opcode = none
  -- off: event counters, statistical profiling, branch records, transactions, guarded control stack, partitioning of memory
  pmu0 : _get_PMCR_EL0_Type_E (get σ PMCR_EL0) = 0#1
  pmu2 : _get_MDCR_EL2_Type_HPME (get σ MDCR_EL2) = 0#1
  spe : _get_PMBLIMITR_EL1_Type_E (get σ PMBLIMITR_EL1) = 0#1
  sample : get σ SPESampleInFlight = false
  brbe1 : _get_BRBCR_EL1_Type_E0BRE (get σ BRBCR_EL1) = 0#1
  brbe2 : _get_BRBCR_EL2_Type_E0HBRE (get σ BRBCR_EL2) = 0#1
  tme : (get σ TSTATE).depth = 0
  gcs : _get_GCSCRE0_EL1_Type_PCRSEL (get σ GCSCRE0_EL1) = 0#1
  -- Sail keeps MPAMEN in this bit
  mpam : BitVec.slice (get σ MPAM2_EL2) 63 1 = 0#1

/-- What an instruction may write (FPCR is not among them). -/
def work (r : Register) : Bool :=
  [R0, R1, R2, R3, R4, R5, R6, R7, R8, R9, R10, R11, R12, R13, R14, R15, R16, R17, R18, R19, R20, R21, R22, R23, R24, R25, R26, R27, R28,
   R29, R30, SP_EL0, _Z, _P, FPSR, _PC, PSTATE, SEE, __BranchTaken, Branchtypetaken, BTypeNext, BTypeCompatible, __last_branch_valid,
   SPESamplePreviousBranchAddressValid].contains r

/-- What a step may write: that, and Sail's bookkeeping around an instruction. -/
def scratch (r : Register) : Bool :=
  work r || [_EDSCR, MDCCSR_EL0, ShouldAdvanceIT, ShouldAdvanceSS, __InstructionStep, InGuardedPage, __ExclusiveMonitorSet, __ThisInstr,
    __ThisInstrEnc, __currentCond].contains r

/-! ## Memory -/

structure Page where
  pa : Nat
  r : Bool
  w : Bool
  x : Bool

/-- The pages of 4,096 bytes that the code uses, by virtual address / 4096, and the physical bytes on which translation depends. -/
structure Setup where
  page : Nat → Option Page
  table : Nat → Prop
  /-- pages of code may ask that branch targets be checked -/
  guarded : Bool
  aligned : ∀ p a, page p = some a → a.pa % 4096 = 0 ∧ a.pa < 2 ^ 56
  /-- not the interrupt controller or the serial port of Sail's platform -/
  ram : ∀ p a, page p = some a → a.pa / 65536 ≠ 0x2C00 ∧ a.pa / 65536 ≠ 0x3C00
  /-- a writable page has one address -/
  alone : ∀ p q a b, page p = some a → page q = some b → a.w → a.pa = b.pa → p = q
  /-- a writable page is readable, and holds no code and no translation table -/
  wr : ∀ p a, page p = some a → a.w → a.r ∧ ¬ a.x ∧ ∀ i < 4096, ¬ table (a.pa + i)

/-- What some instructions need beyond that. -/
inductive Need | dit | sb | sve2 | noPac | noBti | aes | pmull | sha3 | dot | vl128
  deriving DecidableEq

/-- Branch targets are checked. -/
def checks (T : Setup) (σ : St) : Prop := T.guarded = true ∧ feat σ .FEAT_BTI = true

def Need.holds (T : Setup) (σ : St) : Need → Prop
  | .dit => feat σ .FEAT_DIT = true
  | .sb => feat σ .FEAT_SB = true
  -- SVE and SVE2 exist and do not trap; any vector length
  | .sve2 => feat σ .FEAT_SVE = true ∧ feat σ .FEAT_SVE2 = true ∧ (inHost σ = false → _get_CPACR_EL1_Type_ZEN (get σ CPACR_EL1) = 0b11#2) ∧
      (if feat σ .FEAT_VHE && _get_HCR_EL2_Type_E2H (get σ HCR_EL2) == 1#1 then _get_CPTR_EL2_Type_ZEN (get σ CPTR_EL2) = 0b11#2
       else _get_CPTR_EL2_Type_TZ (get σ CPTR_EL2) = 0#1) ∧ _get_CPTR_EL3_Type_EZ (get σ CPTR_EL3) = 1#1
  -- return addresses are not signed
  | .noPac => feat σ .FEAT_PAuth = false ∨ _get_SCTLR_EL1_Type_EnIA (sctlr σ) = 0#1
  | .noBti => ¬ checks T σ
  | .aes => feat σ .FEAT_AES = true
  | .pmull => feat σ .FEAT_PMULL = true
  | .sha3 => feat σ .FEAT_SHA3 = true
  | .dot => feat σ .FEAT_DotProd = true
  -- vectors of SVE have 128 bits (Sail's processor has up to 2,048; one of the ZCR in force limits them)
  | .vl128 => _get_ZCR_EL3_Type_LEN (get σ ZCR_EL3) = 0#4 ∨ _get_ZCR_EL2_Type_LEN (get σ ZCR_EL2) = 0#4 ∨ (inHost σ = false ∧ _get_ZCR_EL1_Type_LEN (get σ ZCR_EL1) = 0#4)

def Setup.at (T : Setup) (va : W) : Option Page := T.page (va.toNat / 4096)
def Setup.can (T : Setup) (f : Page → Bool) (va : W) : Prop := ∃ a, T.at va = some a ∧ f a = true
def Setup.pa (T : Setup) (va : W) : Nat := ((T.at va).map (·.pa)).getD 0 + va.toNat % 4096

/-- The descriptors of plain accesses from EL0, as CreateAccDescGPR, CreateAccDescASIMD and CreateAccDescIFetch make them. -/
def plain (ty : AccessType) (read write nontemporal pan tagchecked : Bool) : AccessDescriptor :=
  { acctype := ty, el := 0#2, ss := .SS_NonSecure, acqsc := false, acqpc := false, relsc := false, limitedordered := false, exclusive := false,
    atomicop := false, modop := default, nontemporal, read, write, cacheop := default, opscope := default, cachetype := default, pan,
    transactional := false, nonfault := false, firstfault := false, first := false, contiguous := false, streamingsve := false, ls64 := false,
    mops := false, rcw := false, rcws := false, toplevel := false, varange := default, a32lsmd := false, tagchecked, tagaccess := false,
    mpam := { mpam_sp := .PIdSpace_NonSecure, partid := 0#16, pmg := 0#8 } }

/-- PSTATE without the flags, DIT and BTYPE -/
def others (p : ProcState) : ProcState := { p with N := 0#1, Z := 0#1, C := 0#1, V := 0#1, DIT := 0#1, BTYPE := 0#2 }

/-- τ has the system registers, the rest of PSTATE and the translation tables of σ. -/
structure Same (T : Setup) (σ τ : St) : Prop where
  regs : ∀ r, scratch r = false → get τ r = get σ r
  pstate : others (get τ PSTATE) = others (get σ PSTATE)
  tables : ∀ a, T.table a → τ.mem[a]? = σ.mem[a]?

def Found (T : Setup) (va : W) (d : AddressDescriptor) : Prop := IsFault d = false ∧ d.paddress.address.toNat = T.pa va

/-- normal write-back memory without tags -/
def Normal (d : AddressDescriptor) : Prop :=
  (d.memattrs.memtype == .MemType_Normal) = true ∧ d.memattrs.inner.attrs = MemAttr_WB ∧ d.memattrs.outer.attrs = MemAttr_WB ∧
  (d.memattrs.tags == .MemTag_AllocationTagged) = false ∧ (d.memattrs.tags == .MemTag_CanonicallyTagged) = false

/-- Sail's own translation (both stages, permissions; no check of granule protection; MDSCR_EL1.MDE is 0 or the OS lock is set) gives the pages of T, for data as normal memory,
and writes nothing but InGuardedPage (no update of access or dirty flags, no TLB); in every state with these system registers and tables. -/
structure Translates (T : Setup) (σ : St) : Prop where
  data : ∀ τ, Same T σ τ → Cfg τ → ∀ (simd write nt tc aligned : Bool) size va, T.can (if write then (·.w) else (·.r)) va →
    ∃ d, AArch64_TranslateAddress va (plain (if simd then .AccessType_ASIMD else .AccessType_GPR) (!write) write nt true tc) aligned size τ = .ok d τ ∧
      Found T va d ∧ Normal d
  fetch : ∀ τ, Same T σ τ → Cfg τ → ∀ va, T.can (·.x) va →
    ∃ d g, AArch64_TranslateAddress va (plain .AccessType_IFETCH false false false false false) true 4 τ = .ok d (set τ InGuardedPage g) ∧ Found T va d ∧ (T.guarded = false → g = false)

structure Sys (T : Setup) (σ : St) : Prop where
  toCfg : Cfg σ
  mmu : Translates T σ

/-- Our memory is Sail's, on the readable pages. -/
def MemRel (T : Setup) (m : Mem) (σ : St) : Prop := ∀ va, T.can (·.r) va → σ.mem[T.pa va]? = some (m va)

/-- The word w lies at pc, in an executable page. -/
def CodeAt (T : Setup) (pc : W) (w : BitVec 32) (σ : St) : Prop :=
  pc.toNat % 4 = 0 ∧ T.can (·.x) pc ∧ ∀ i < 4, σ.mem[T.pa pc + i]? = some (w.extractLsb' (8 * i) 8)

/-! ## Registers -/

def gpr : Nat → Register
  | 0 => R0 | 1 => R1 | 2 => R2 | 3 => R3 | 4 => R4 | 5 => R5 | 6 => R6 | 7 => R7 | 8 => R8 | 9 => R9 | 10 => R10 | 11 => R11 | 12 => R12
  | 13 => R13 | 14 => R14 | 15 => R15 | 16 => R16 | 17 => R17 | 18 => R18 | 19 => R19 | 20 => R20 | 21 => R21 | 22 => R22 | 23 => R23
  | 24 => R24 | 25 => R25 | 26 => R26 | 27 => R27 | 28 => R28 | 29 => R29 | _ => R30

theorem gpr_type (n : Nat) : RegisterType (gpr n) = BitVec 64 := by unfold gpr; split <;> rfl

/-- General register n; 31 reads as zero. -/
def X (σ : St) (n : Nat) : W := if n = 31 then 0#64 else cast (gpr_type n) (get σ (gpr n))

/-- The low 128 bits of vector register n. -/
def V (σ : St) (n : Nat) : BitVec 128 := ((get σ _Z)[n]!).extractLsb' 0 128

/-- The low 16 bits of predicate n. -/
def P (σ : St) (n : Nat) : BitVec 16 := ((get σ _P)[n]!).extractLsb' 0 16

structure Regs (reg : Loc → W) (σ : St) : Prop where
  x : ∀ n < 31, reg (xLoc n) = X σ n
  sp : reg spLoc = get σ SP_EL0
  n : reg nLoc = (get σ PSTATE).N.setWidth 64
  z : reg zLoc = (get σ PSTATE).Z.setWidth 64
  c : reg cLoc = (get σ PSTATE).C.setWidth 64
  v : reg vLoc = (get σ PSTATE).V.setWidth 64
  dit : reg ditLoc = (get σ PSTATE).DIT.setWidth 64
  fpcr : reg fpcrLoc = get σ FPCR
  fpsr : reg fpsrLoc = get σ FPSR
  lo : ∀ n < 32, reg (Loc.v n 0) = (V σ n).extractLsb' 0 64
  hi : ∀ n < 32, reg (Loc.v n 1) = (V σ n).extractLsb' 64 64
  p : ∀ n < 16, (reg (Loc.v n 4)).setWidth 16 = P σ n

structure Rel₀ (T : Setup) (s : State) (σ : St) : Prop where
  ok : Sys T σ
  regs : Regs s.reg σ
  mem : MemRel T s.mem σ
  pc : get σ _PC = s.rip

/-- Rel₀, where branch targets are not checked or the last step was neither br nor blr -/
structure Rel (T : Setup) (s : State) (σ : St) : Prop extends Rel₀ T s σ where
  btype : checks T σ → (get σ PSTATE).BTYPE = 0#2
  next : checks T σ → get σ BTypeNext = 0#2

/-- With these system registers Sail signs the address r at sp as r', and gives r back. -/
structure Signs (T : Setup) (σ : St) (r sp r' : W) : Prop where
  pauth : feat σ .FEAT_PAuth = true
  add : ∀ τ, Same T σ τ → Cfg τ → AddPACIA r sp τ = .ok r' τ
  auth : ∀ τ, Same T σ τ → Cfg τ → AuthIA r' sp false τ = .ok r τ

/-- The bytes of the access of our step lie in pages that allow it. -/
def Allowed (T : Setup) (e : Event) : Prop := ∀ j < e.size, T.can (if e.isStore then (·.w) else (·.r)) (e.addr + BitVec.ofNat 64 j)

/-- Sail's memory changes at the bytes that our step stores, and nowhere else. -/
def Frame (T : Setup) (e : Event) (σ τ : St) : Prop :=
  ∀ p, (e.isStore → ∀ j < e.size, p ≠ T.pa (e.addr + BitVec.ofNat 64 j)) → τ.mem[p]? = σ.mem[p]?

/-- n bytes from va on, by physical address, with the direction -/
def span (T : Setup) (va : W) (n : Nat) (store : Bool) : List (Nat × Bool) := (List.range n).map fun j => (T.pa (va + BitVec.ofNat 64 j), store)

/-- Sail's data accesses are those of our step: the same bytes in the same order and direction (patch L keeps the list). -/
def Touched (T : Setup) (e : Event) (σ τ : St) : Prop := τ.accesses = σ.accesses ++ span T e.addr e.size e.isStore

end SailArm
