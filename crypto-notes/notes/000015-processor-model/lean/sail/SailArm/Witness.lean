import SailArm.EnvMem2
import SailArm.Arith
/-! # The relation is not empty: a kernel at EL1 with one table of two blocks -/
noncomputable section
namespace SailArm
open Sail Armv9 Armv9.Functions Register Isa Isa.Core Isa.A64 Isa.A64.Decode

open Sail.ConcurrencyInterfaceV1
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000

def rc : Vector (BitVec 64) 5 := #v[0#64, 0x13198A2E03707344#64, 0xA4093822299F31D0#64, 0x082EFA98EC4E6C89#64, 0x452821E638D01377#64]
/-- System registers: translation on, 25 bits of address, granule of 4 KB, no stage 2, with w DIT, SB, SVE, SVE2; with a pointer authentication, switched on, and BTI. -/
structure Boot (w a : Bool) (σ : St) : Prop where
  feat : ∀ f, feat σ f = (f == .FEAT_AA64EL0 || w && (f == .FEAT_DIT || f == .FEAT_SB || f == .FEAT_SVE || f == .FEAT_SVE2 || f == .FEAT_AES || f == .FEAT_PMULL || f == .FEAT_SHA3 || f == .FEAT_DotProd) || a && (f == .FEAT_PAuth || f == .FEAT_PACQARMA5 || f == .FEAT_BTI))
  sctlr : get σ SCTLR_EL1 = (if a then 0x80001005#64 else 0x1005#64)
  tcr : get σ TCR_EL1 = 0x3527#64
  ttbr : get σ _TTBR0_EL1 = 0x40400000#128
  ttbr' : get σ TTBR0_NS = 0x40400000#64
  pa : get σ __supported_pa_size = (48 : Int)
  vtcr : get σ VTCR_EL2 = 0#64
  osl : get σ OSLSR_EL1 = 0#64
  mdcr : get σ MDCR_EL2 = 0#64
  mair : get σ MAIR_EL1 = 0xff#64
  hcr : get σ HCR_EL2 = (if a then 0x20080000000#64 else 0x80000000#64)
  scr : get σ SCR_EL3 = (if a then 0x20401#64 else 0x401#64)
  mdscr : get σ MDSCR_EL1 = 0#64
  tlb : get σ __tlb_enabled = false
  rc : get σ RC = rc
  hi : get σ APIAKeyHi_EL1 = 1#64
  lo : get σ APIAKeyLo_EL1 = 2#64

@[sail_spec] theorem tstart_spec : Armv9.ConcurrencyInterfaceV1.sail_translation_start x σ = .ok () σ := rfl
@[sail_spec] theorem tend_spec : Armv9.ConcurrencyInterfaceV1.sail_translation_end x σ = .ok () σ := rfl
theorem Boot.set (b : Boot w a σ) (hr : scratch r = true) : Boot w a (set σ r v) := by
  have e (r') (z : scratch r' = false) : get (SailArm.set σ r v) r' = get σ r' := get_set_ne _ _ (ne_of_pred hr z)
  have f := feat_set σ r v hr
  cases b; constructor <;> simp (disch := decide +kernel) only [e, f] <;> assumption
theorem Boot.same (b : Boot w a σ) (s : Same T σ τ) : Boot w a τ := by
  have e := s.regs
  have a : SailArm.feat τ = SailArm.feat σ := by funext f; simp only [SailArm.feat, e FeatureImpl (by decide +kernel)]
  cases b; constructor <;> simp (disch := decide +kernel) only [a, e] <;> assumption
theorem inHost_boot (b : Boot w a σ) : inHost σ = false := by simp only [inHost, b.feat]; cases w <;> cases a <;> rfl

theorem zero_above (x m : BitVec n) (j : Nat) (hm : m = BitVec.allOnes n <<< j) : (x &&& m == 0#n) = decide (x.toNat < 2 ^ j) := by
  subst hm
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq]
  constructor
  · intro h; apply Nat.lt_pow_two_of_testBit; intro i hi
    by_cases l : i < n
    · have := congrArg (·.getLsbD i) h; simpa [l, hi, BitVec.getLsbD, show i - j < n by omega, show ¬ i < j by omega, ← BitVec.getLsbD_eq_getElem] using this
    · exact BitVec.getLsbD_of_ge x i (by omega)
  · intro h; ext i hi
    by_cases l : i < j
    · simp [← BitVec.getLsbD_eq_getElem, l]
    · have : x.getLsbD i = false := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le h (Nat.pow_le_pow_right (by omega) (by omega)))
      simp [← BitVec.getLsbD_eq_getElem, this]
@[local sail_simp] theorem zero25 (x : BitVec 64) : is_zero_subrange x 63 25 = decide (x.toNat < 2 ^ 25) := zero_above x (slice_mask (n := 64) 25 39) 25 (by decide +kernel)
@[local sail_simp] theorem zero32 (x : BitVec 56) : is_zero_subrange x 55 32 = decide (x.toNat < 2 ^ 32) := zero_above x (slice_mask (n := 56) 32 24) 32 (by decide +kernel)
theorem block_lt {va V : W} (hv : va &&& 0xffffffffffe00000#64 = V) : va.toNat / 2 ^ 21 = V.toNat / 2 ^ 21 := by
  have a := slice_known hv 21 43 (by decide)
  have := congrArg BitVec.toNat a; have := va.isLt; have := V.isLt
  simp [Nat.shiftRight_eq_div_pow] at *; omega

@[local sail_simp] theorem oa_toNat (b : BitVec 35) (va : W) : (@HAppend.hAppend _ _ (no_index (BitVec (35 + 21))) _ b (va.extractLsb' 0 21)).toNat = b.toNat * 2 ^ 21 + va.toNat % 2 ^ 21 := by
  rw [BitVec.toNat_append, ← Nat.shiftLeft_add_eq_or_of_lt (BitVec.isLt _), Nat.shiftLeft_eq]; simp
theorem tableRead {d : AddressDescriptor} (x : BitVec 64) (p : Nat) (e : d.paddress.address = BitVec.ofNat 56 p) (hp : p = 0x40400000 ∨ p = 0x40400008)
    (h : ∀ j < 8, σ.mem[p + j]? = some (x.extractLsb' (8 * j) 8)) (k : acc.acctype = .AccessType_TTW) : PhysMemRead d 8 acc ti σ = .ok (CreatePhysMemRetStatus .Fault_None, x) σ := by
  obtain ⟨v, r, hv⟩ := readBytes_spec _ 8 _ σ h
  obtain rfl : v = x := ext_bytes (n := 8) hv
  have e' : d.paddress.address.toNat = p := by rcases hp with rfl | rfl <;> rw [e] <;> rfl
  refine WP.eq ?_
  rcases hp with rfl | rfl <;> sail_run [e] until [Armv9.ConcurrencyInterfaceV1.sail_mem_read]
  all_goals
    refine WP.of_eq (v := .Ok (v, none)) (τ := σ) ?_ ?_
    · simp only [Armv9.ConcurrencyInterfaceV1.sail_mem_read, PreSail.sail_mem_read, read_request, e', Bind.bind, EStateM.bind, AccessDescriptor_to_Access_kind, k, PreSail.record, Pure.pure, EStateM.pure, r]
    · sail_run; sail_rfl

attribute [local sail_simp] AArch64_GetVARange AArch64_VAIsOutOfRange IsFault
@[local sail_simp] theorem feat_guard : feat (set σ InGuardedPage g) = feat σ := feat_set _ _ _ (by decide +kernel)
@[local sail_simp] theorem inHost_guard : inHost (set σ InGuardedPage g) = inHost σ := inHost_set _ _ _ (by decide +kernel)
set_option hygiene false in
macro "walk " p:term:max hi:term:max : tactic => `(tactic| (
  sail_run [plain, ty, b.feat, Bool.and_false, b.sctlr, b.tcr, b.ttbr, b.osl, b.mdcr, b.vtcr, b.ttbr', b.pa, b.mair, b.hcr, b.scr, b.mdscr, b.tlb, c.noHalt, inHost_boot b, c.sample, c.el] until [PhysMemRead]
  refine .of_eq (tableRead _ $p rfl (by decide) h rfl) ?_
  sail_run! [plain, ty, b.feat, Bool.and_false, b.sctlr, b.tcr, b.ttbr, b.osl, b.mdcr, b.vtcr, b.ttbr', b.pa, b.mair, b.hcr, b.scr, b.mdscr, b.tlb, c.noHalt, inHost_boot b, c.sample, c.el]
  all_goals first | exact ⟨rfl, rfl, oa_toNat $hi va, rfl, rfl, rfl, rfl, rfl⟩ | exact ⟨⟨_, rfl⟩, rfl, oa_toNat $hi va⟩))
def desc0 : BitVec 64 := 0x00040000400007c1#64
def desc1 : BitVec 64 := 0x0060000040200741#64
theorem walkData (c : Cfg σ) (b : Boot w a σ) (va : W) (hv : va &&& 0xffffffffffe00000#64 = 0x200000#64)
    (h : ∀ j < 8, σ.mem[0x40400008 + j]? = some ((0x0060000040200741#64).extractLsb' (8 * j) 8)) (simd write nt tc al : Bool) (size : Int) :
    WP (AArch64_TranslateAddress va (plain (ty simd) (!write) write nt true tc) al size) σ
      (fun d τ => τ = σ ∧ IsFault d = false ∧ d.paddress.address.toNat = 513 * 2 ^ 21 + va.toNat % 2 ^ 21 ∧ Normal d) never := by
  have hb := block_lt hv
  simp only [BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod, Nat.reduceDiv] at hb
  cases w <;> cases a <;> cases simd <;> cases write <;> walk 0x40400008 513#35
theorem walkRead (c : Cfg σ) (b : Boot w a σ) (va : W) (hv : va &&& 0xffffffffffe00000#64 = 0#64)
    (h : ∀ j < 8, σ.mem[0x40400000 + j]? = some ((0x00040000400007c1#64).extractLsb' (8 * j) 8)) (simd nt tc al : Bool) (size : Int) :
    WP (AArch64_TranslateAddress va (plain (ty simd) true false nt true tc) al size) σ
      (fun d τ => τ = σ ∧ IsFault d = false ∧ d.paddress.address.toNat = 512 * 2 ^ 21 + va.toNat % 2 ^ 21 ∧ Normal d) never := by
  have hb := block_lt hv
  simp only [BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod, Nat.reduceDiv] at hb
  cases w <;> cases a <;> cases simd <;> walk 0x40400000 512#35
theorem walkFetch (c : Cfg σ) (b : Boot w a σ) (va : W) (hv : va &&& 0xffffffffffe00000#64 = 0#64)
    (h : ∀ j < 8, σ.mem[0x40400000 + j]? = some ((0x00040000400007c1#64).extractLsb' (8 * j) 8)) :
    WP (AArch64_TranslateAddress va (plain .AccessType_IFETCH false false false false false) true 4) σ
      (fun d τ => (∃ g, τ = set σ InGuardedPage g) ∧ IsFault d = false ∧ d.paddress.address.toNat = 512 * 2 ^ 21 + va.toNat % 2 ^ 21) never := by
  have hb := block_lt hv
  simp only [BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod, Nat.reduceDiv] at hb
  cases w <;> cases a <;> walk 0x40400000 512#35

end SailArm
