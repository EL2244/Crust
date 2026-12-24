import SailArm.Witness
import SailArm.Ours
/-! # Every state of our model whose flags are bits has a related state of Sail, with two blocks of memory -/
noncomputable section
namespace SailArm
open Sail Armv9 Armv9.Functions Register Isa Isa.Core Isa.A64 Isa.A64.Decode

set_option maxHeartbeats 4000000
set_option maxRecDepth 100000

/-- 2 MB of code at address 0 and 2 MB of data above it -/
def twoBlocks : Setup where
  page p := if p < 512 then some ⟨0x40000000 + 4096 * p, true, false, true⟩ else if p < 1024 then some ⟨0x40000000 + 4096 * p, true, true, false⟩ else none
  table a := 0x40400000 ≤ a
  guarded := true
  aligned p a h := by split at h; (cases h; dsimp only; omega); split at h <;> cases h; dsimp only; omega
  ram p a h := by split at h; (cases h; dsimp only; omega); split at h <;> cases h; dsimp only; omega
  alone p q a b h h' _ e := by
    have f (p a) (h : (if p < 512 then some ⟨0x40000000 + 4096 * p, true, false, true⟩ else if p < 1024 then some ⟨0x40000000 + 4096 * p, true, true, false⟩ else none) = some (a : Page)) :
        a.pa = 0x40000000 + 4096 * p := by split at h; (cases h; rfl); split at h <;> cases h; rfl
    have := f p a h; have := f q b h'; omega
  wr p a h w := by split at h; (cases h; cases w); split at h <;> cases h; exact ⟨rfl, nofun, fun i hi => by dsimp only; omega⟩

theorem two_can {f : Page → Bool} (h : twoBlocks.can f va) : twoBlocks.pa va = 0x40000000 + va.toNat ∧
    ((va.toNat < 2 ^ 21 ∧ f ⟨0x40000000 + 4096 * (va.toNat / 4096), true, false, true⟩ = true) ∨
     (2 ^ 21 ≤ va.toNat ∧ va.toNat < 2 ^ 22 ∧ f ⟨0x40000000 + 4096 * (va.toNat / 4096), true, true, false⟩ = true)) := by
  obtain ⟨a, ha, hf⟩ := h
  rw [Setup.pa, ha]
  simp only [Setup.at, twoBlocks] at ha
  split at ha
  · cases ha; exact ⟨by simp; omega, .inl ⟨by omega, hf⟩⟩
  · split at ha <;> cases ha; exact ⟨by simp; omega, .inr ⟨by omega, by omega, hf⟩⟩
theorem mask_block (va : W) (k : Nat) (hk : k < 2) (h : va.toNat / 2 ^ 21 = k) : va &&& 0xffffffffffe00000#64 = BitVec.ofNat 64 (k * 2 ^ 21) := by
  have : va &&& 0xffffffffffe00000#64 = (va >>> 21) <<< 21 := by
    ext i hi; simp only [← BitVec.getLsbD_eq_getElem, BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight, hi,
      show 0xffffffffffe00000#64 = BitVec.allOnes 64 <<< 21 from rfl, BitVec.getLsbD_allOnes]
    by_cases h : i < 21 <;> simp [h, show i - 21 < 64 by omega]; congr 1; omega
  rw [this]; apply BitVec.eq_of_toNat_eq; simp [Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]; omega

/-- Sail's walk of the table gives the two blocks. -/
theorem translates (b : Boot w a σ) (h0 : ∀ j < 8, σ.mem[0x40400000 + j]? = some ((0x00040000400007c1#64).extractLsb' (8 * j) 8))
    (h1 : ∀ j < 8, σ.mem[0x40400008 + j]? = some ((0x0060000040200741#64).extractLsb' (8 * j) 8)) : Translates twoBlocks σ := by
  have t0 {τ} (s : Same twoBlocks σ τ) j hj := (s.tables _ (show 0x40400000 ≤ _ by omega)).trans (h0 j hj)
  have t1 {τ} (s : Same twoBlocks σ τ) j hj := (s.tables _ (show 0x40400000 ≤ _ by omega)).trans (h1 j hj)
  constructor
  · intro τ s c simd write nt tc al size va can
    obtain ⟨pa, ⟨l, f⟩ | ⟨l, l', f⟩⟩ := two_can can
    · cases write
      · obtain ⟨d, _, r, rfl, x, y, z⟩ := (walkRead c (b.same s) va (mask_block va 0 (by omega) (by omega)) (t0 s) simd nt tc al size).run
        exact ⟨d, r, ⟨x, by omega⟩, z⟩
      · cases f
    · obtain ⟨d, _, r, rfl, x, y, z⟩ := (walkData c (b.same s) va (mask_block va 1 (by omega) (by omega)) (t1 s) simd write nt tc al size).run
      exact ⟨d, r, ⟨x, by omega⟩, z⟩
  · intro τ s c va can
    obtain ⟨pa, ⟨l, f⟩ | ⟨l, l', f⟩⟩ := two_can can
    · obtain ⟨d, _, r, ⟨g, rfl⟩, x, y⟩ := (walkFetch c (b.same s) va (mask_block va 0 (by omega) (by omega)) (t0 s)).run
      exact ⟨d, g, r, ⟨x, by omega⟩, nofun⟩
    · cases f

theorem exists_total : ∃ σ : St, Total σ := by
  have (k : Nat) : ∃ σ : St, ∀ r : Register, r.ctorIdx < k → (σ.regs.get? r).isSome := by
    induction k with
    | zero => exact ⟨default, nofun⟩
    | succ k ih =>
      obtain ⟨σ, h⟩ := ih
      refine ⟨set σ (Register.ofNat k) Classical.ofNonempty, fun r hr => ?_⟩
      unfold set; simp only [Std.ExtDHashMap.get?_insert]; split
      · rfl
      · rename_i e; refine h r (Nat.lt_of_le_of_ne (by omega) fun c => e ?_); rw [← c, Register.ofNat_ctorIdx]; exact beq_self_eq_true _
  obtain ⟨σ, h⟩ := this 10000
  exact ⟨σ, fun r => h r (by cases r <;> decide)⟩
theorem exists_mem (g : Nat → Byte) (σ : St) (n : Nat) : ∃ τ : St, τ.regs = σ.regs ∧ ∀ a < n, τ.mem[a]? = some (g a) := by
  induction n with
  | zero => exact ⟨σ, rfl, nofun⟩
  | succ n ih =>
    obtain ⟨τ, e, h⟩ := ih
    refine ⟨setByte τ n (g n), e, fun a ha => ?_⟩
    simp only [setByte, Std.ExtHashMap.getElem?_insert, beq_iff_eq]; split
    · subst a; rfl
    · exact h a (by omega)
theorem exists_gprs (g : Nat → W) (σ : St) (k : Nat) (hk : k ≤ 31) : ∃ τ : St, (Total σ → Total τ) ∧ τ.mem = σ.mem ∧ (∀ r, isGpr r = false → get τ r = get σ r) ∧ ∀ n < k, X τ n = g n := by
  induction k with
  | zero => exact ⟨σ, id, rfl, fun _ _ => rfl, nofun⟩
  | succ k ih =>
    obtain ⟨τ, t, m, r, x⟩ := ih (by omega)
    refine ⟨setX τ k (g k), fun h => (t h).setX, (mem_setX ..).trans m, fun q h => (get_setX _ _ _ _ h).trans (r q h), fun n hn => ?_⟩
    rw [X_setX _ _ (by omega) (by omega)]; split
    · rename_i e; rw [e.1]
    · exact x n (by omega)

def feats (w a : Bool) : Vector Bool 259 := Vector.ofFn fun i => (Feature.FEAT_AA64EL0 :: if w then [.FEAT_DIT, .FEAT_SB, .FEAT_SVE, .FEAT_SVE2, .FEAT_AES, .FEAT_PMULL, .FEAT_SHA3, .FEAT_DotProd] else []) ++ (if a then [Feature.FEAT_PAuth, .FEAT_PACQARMA5, .FEAT_BTI] else []) |>.any (num_of_Feature · == i.val)
theorem num_lt (x) : ∃ n < 259, num_of_Feature x = (n : Nat) ∧ ∀ y ∈ [Feature.FEAT_AA64EL0, .FEAT_DIT, .FEAT_SB, .FEAT_SVE, .FEAT_SVE2, .FEAT_AES, .FEAT_PMULL, .FEAT_SHA3, .FEAT_DotProd, .FEAT_PAuth, .FEAT_PACQARMA5, .FEAT_BTI], (num_of_Feature y == (n : Nat)) = (x == y) := by
  cases x <;> exact ⟨_, by decide, rfl, by decide +kernel⟩
theorem feats_at (w a x) : (feats w a)[num_of_Feature x]! = (x == .FEAT_AA64EL0 || w && (x == .FEAT_DIT || x == .FEAT_SB || x == .FEAT_SVE || x == .FEAT_SVE2 || x == .FEAT_AES || x == .FEAT_PMULL || x == .FEAT_SHA3 || x == .FEAT_DotProd) || a && (x == .FEAT_PAuth || x == .FEAT_PACQARMA5 || x == .FEAT_BTI)) := by
  obtain ⟨n, h, e, q⟩ := num_lt x
  simp only [List.forall_mem_cons] at q
  rw [e, show (feats w a)[(n : Int)]! = (feats w a)[n]! from rfl, getElem!_pos _ n h, feats, Vector.getElem_ofFn]
  cases w <;> cases a <;> simp [q, Bool.or_assoc]
def boot (w a : Bool) (s : State) (σ : St) : St :=
  set (set (set (set (set (set (set (set (set (set (set (set (set (set (set (set (set (set (set (set (set (set (set (set (set (set (set (set (set (set (set (set (set (set (set (set (set (set (set (set (set (set (set (set (set (set (σ)
    FeatureImpl (feats w a))
    RC rc)
    APIAKeyHi_EL1 1#64)
    APIAKeyLo_EL1 2#64)
    SCTLR_EL1 (if a then 0x80001005#64 else 0x1005#64))
    TCR_EL1 0x3527#64)
    _TTBR0_EL1 0x40400000#128)
    TTBR0_NS 0x40400000#64)
    __supported_pa_size (48 : Int))
    VTCR_EL2 0#64)
    OSLSR_EL1 0#64)
    MAIR_EL1 0xff#64)
    HCR_EL2 (if a then 0x20080000000#64 else 0x80000000#64))
    SCR_EL3 (if a then 0x20401#64 else 0x401#64))
    MDSCR_EL1 0#64)
    __tlb_enabled false)
    DBGEN Signal.Signal_Low)
    PSTATE ({ (default : ProcState)
    with N := (s.reg nLoc).setWidth 1, Z := (s.reg zLoc).setWidth 1, C := (s.reg cLoc).setWidth 1, V := (s.reg vLoc).setWidth 1, DIT := (s.reg ditLoc).setWidth 1 } : ProcState))
    BTypeNext 0#2)
    CPACR_EL1 0x330000#64)
    CPTR_EL2 0#64)
    CPTR_EL3 0x100#64)
    ZCR_EL1 (if w then 0#64 else 15#64))
    ZCR_EL2 (if w then 0#64 else 15#64))
    ZCR_EL3 (if w then 0#64 else 15#64))
    __max_implemented_smeveclen (128 : Int))
    _EDSCR 2#32)
    EDESR 0#32)
    __GIC_Pending none)
    Branchtypetaken BranchType.BranchType_DIR)
    __emulator_termination_opcode none)
    PMCR_EL0 0#64)
    MDCR_EL2 0#64)
    PMBLIMITR_EL1 0#64)
    SPESampleInFlight false)
    BRBCR_EL1 0#64)
    BRBCR_EL2 0#64)
    TSTATE (default : TMState))
    GCSCRE0_EL1 0#64)
    MPAM2_EL2 0#64)
    SP_EL0 (s.reg spLoc))
    FPCR (s.reg fpcrLoc))
    FPSR (s.reg fpsrLoc))
    _PC s.rip)
    _Z (Vector.ofFn fun n : Fin 32 => (s.reg (Loc.v n 1) +++ s.reg (Loc.v n 0)).setWidth 2048))
    _P (Vector.ofFn fun n : Fin 16 => (s.reg (Loc.v n 4)).setWidth 256)
def image (s : State) (a : Nat) : Byte :=
  if a < 0x40400000 then s.mem (BitVec.ofNat 64 (a - 0x40000000)) else if a < 0x40400008 then (0x00040000400007c1#64).extractLsb' (8 * (a - 0x40400000)) 8
  else (0x0060000040200741#64).extractLsb' (8 * (a - 0x40400008)) 8

section
variable {w a : Bool} {s : State} {σ σ1 : St} (r : ∀ q, isGpr q = false → get σ q = get (boot w a s σ1) q)
include r
theorem boot_feat (x) : feat σ x = (x == .FEAT_AA64EL0 || w && (x == .FEAT_DIT || x == .FEAT_SB || x == .FEAT_SVE || x == .FEAT_SVE2 || x == .FEAT_AES || x == .FEAT_PMULL || x == .FEAT_SHA3 || x == .FEAT_DotProd) || a && (x == .FEAT_PAuth || x == .FEAT_PACQARMA5 || x == .FEAT_BTI)) := by
  rw [feat, r _ (by decide +kernel), boot]; simp only [getSet]; exact feats_at w a x
theorem boot_boot : Boot w a σ := by constructor <;> first | exact boot_feat r | (rw [r _ (by decide +kernel), boot]; simp only [getSet])
theorem boot_sctlr : sctlr σ = (if a then 0x80001005#64 else 0x1005#64) := by rw [sctlr, inHost_boot (boot_boot r), (boot_boot r).sctlr]; rfl
theorem boot_cfg (t : Total σ) : Cfg σ := by
  cases w <;> cases a <;> constructor <;> first | exact t | (simp (disch := decide +kernel) only [inHost_boot (boot_boot r), boot_sctlr r, boot_feat r, r]; try simp only [boot, getSet]
                                                             first | done | decide +kernel)
theorem boot_need (n : Need) : n.holds twoBlocks σ ↔ if n = .noPac ∨ n = .noBti then a = false else w = true := by
  cases w <;> cases a <;> cases n <;> simp (disch := decide +kernel) only [Need.holds, checks, show twoBlocks.guarded = true from rfl, true_and, inHost_boot (boot_boot r), boot_sctlr r, boot_feat r, r] <;> (try simp only [boot, getSet]) <;> decide +kernel
theorem boot_regs (x : ∀ n < 31, X σ n = s.reg (xLoc n)) (h : ∀ l ∈ [nLoc, zLoc, cLoc, vLoc, ditLoc], (s.reg l).toNat < 2) : Regs s.reg σ := by
  have bit (l) (hl : l ∈ [nLoc, zLoc, cLoc, vLoc, ditLoc]) : s.reg l = ((s.reg l).setWidth 1).setWidth 64 := by
    have := h l hl; apply BitVec.eq_of_toNat_eq; simp; omega
  constructor <;> first | exact fun n hn => (x n hn).symm | (simp (disch := decide +kernel) only [V, P, r]; simp only [boot, getSet]; first | done | exact bit _ (by decide) | skip)
  all_goals
    intro n hn; rw [getElem!_pos _ n hn, Vector.getElem_ofFn]
    ext i hi; simp [← BitVec.getLsbD_eq_getElem, BitVec.getLsbD_append, hi, show i < 128 by omega, show i < 2048 by omega, show i < 256 by omega, show 64 + i < 128 by omega, show 64 + i < 2048 by omega]
    try (rw [BitVec.getLsbD_append]; simp [hi])
end

/-- with DIT, SB and SVE2 or without, signing or not -/
theorem witness' (w a : Bool) (s : State) (h : ∀ l ∈ [nLoc, zLoc, cLoc, vLoc, ditLoc], (s.reg l).toNat < 2) : ∃ σ, Rel twoBlocks s σ ∧ (∀ f : Need, f.holds twoBlocks σ ↔ if f = .noPac ∨ f = .noBti then a = false else w = true) ∧ Boot w a σ := by
  obtain ⟨σ0, t0⟩ := exists_total
  obtain ⟨σ1, e1, m1⟩ := exists_mem (image s) σ0 0x40400010
  have t1 : Total σ1 := t0.of_regs e1
  obtain ⟨σ, t, m, r, x⟩ := exists_gprs (fun n => s.reg (xLoc n)) (boot w a s σ1) 31 (by omega)
  have t : Total σ := t (by unfold boot; repeat apply Total.set
                            exact t1)
  have m : σ.mem = σ1.mem := by rw [m, boot]; simp only [mem_set]
  refine ⟨σ, ⟨⟨⟨boot_cfg r t, translates (boot_boot r) (fun j hj => ?_) fun j hj => ?_⟩, boot_regs r x h, fun va can => ?_, ?_⟩, fun _ => by rw [r _ (by decide +kernel), boot]; simp only [getSet]; rfl, fun _ => by rw [r _ (by decide +kernel), boot]; simp only [getSet]⟩, boot_need r, boot_boot r⟩
  · rw [m, m1 _ (by omega), image, if_neg (by omega), if_pos (by omega), Nat.add_sub_cancel_left]
  · rw [m, m1 _ (by omega), image, if_neg (by omega), if_neg (by omega), Nat.add_sub_cancel_left]
  · obtain ⟨pa, l⟩ := two_can can
    rw [pa, m, m1 _ (by omega), image, if_pos (by omega), Nat.add_sub_cancel_left, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  · rw [r _ (by decide +kernel), boot]; simp only [getSet]
theorem witness (s : State) (h : ∀ l ∈ [nLoc, zLoc, cLoc, vLoc, ditLoc], (s.reg l).toNat < 2) : ∃ σ, Rel twoBlocks s σ ∧ ∀ f : Need, f.holds twoBlocks σ := (witness' true false s h).imp fun _ h => ⟨h.1, fun f => (h.2.1 f).2 (by simp)⟩

end SailArm
