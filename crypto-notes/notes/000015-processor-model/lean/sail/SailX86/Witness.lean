import SailX86.Vec
/-! # The relation is not empty: three levels of tables that map two blocks of 2 MB, at privilege level 3 -/
noncomputable section
namespace SailX86
open Sail Sail.ConcurrencyInterfaceV1 _root_.X86 _root_.X86.Functions Register Isa Isa.Core Isa.X86 Isa.X86.Dec

set_option maxHeartbeats 2000000
set_option maxRecDepth 100000
structure Boot (σ : St) : Prop where
  cr0 : get σ CR0 = 0x80000001#64
  cr3 : get σ CR3 = 0x40400000#64
  cr4 : get σ CR4 = 0x40220#64
  efer : get σ EFER = 0xd00#64
  cpl : get σ cur_cpl = (3 : Nat)
/-- the entries of the tables, by physical address -/
def entry (a : Nat) : W := if a = 0x40400000 then 0x40401027#64 else if a = 0x40401000 then 0x40402027#64 else if a = 0x40402000 then 0x400000a5#64 else 0x80000000402000e7#64
def Tables (σ : St) : Prop := ∀ a, 0x40400000 ≤ a → a < 0x40402010 → σ.mem[a]? = some ((entry (a / 8 * 8)).extractLsb' (8 * (a % 8)) 8)
theorem tableRead (c : Cfg σ) (h : Tables σ) (p : Nat) (hp : 0x40400000 ≤ p ∧ p + 8 ≤ 0x40402010 ∧ p % 8 = 0) : phys_read (n := 64) (BitVec.ofNat 64 p) σ = .ok (entry p) σ := WP.eq (by
  have r := rawRead (σ := σ) (x := entry p) p (by omega) rfl fun j hj => by rw [h _ (by omega) (by omega), show (p + j) / 8 * 8 = p by omega, show (p + j) % 8 = j by omega]
  sail_run! [c.user, c.ept] using [r] <;> sail_rfl)
theorem or_low (b va : W) (hb : b.toNat % 2 ^ 21 = 0) : b ||| (va &&& 0x1fffff#64) = BitVec.ofNat 64 (b.toNat + va.toNat % 2 ^ 21) := by
  have e : (va &&& 0x1fffff#64).toNat = va.toNat % 2 ^ 21 := by rw [BitVec.toNat_and]; exact Nat.and_two_pow_sub_one_eq_mod _ 21
  have := b.isLt
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_or, e, show b.toNat = (b.toNat / 2 ^ 21) <<< 21 by rw [Nat.shiftLeft_eq]; omega, ← Nat.shiftLeft_add_eq_or_of_lt (Nat.mod_lt _ (by omega)), Nat.shiftLeft_eq]; simp; omega
theorem walk (c : Cfg σ) (b : Boot σ) (h : Tables σ) (va : W) (k : Nat) (hv : va &&& 0xffffffffffe00000#64 = BitVec.ofNat 64 (k * 2 ^ 21)) (acc : PTAccess)
    (ok : k = 0 ∧ (acc = .PT_Read ∨ acc = .PT_Execute) ∨ k = 1 ∧ (acc = .PT_Read ∨ acc = .PT_Write)) :
    translate_addr va acc σ = .ok (BitVec.ofNat 64 (0x40000000 + k * 2 ^ 21 + va.toNat % 2 ^ 21)) σ := by
  have r0 := tableRead c h 0x40400000 (by omega); have r1 := tableRead c h 0x40401000 (by omega); have r2 := tableRead c h 0x40402000 (by omega); have r3 := tableRead c h 0x40402008 (by omega)
  simp only [entry, seval] at r0 r1 r2 r3
  refine WP.eq ?_
  rcases ok with ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩ <;> simp only [seval] at hv
  all_goals
    sail_run [b.cr0, b.cr3, b.cr4, b.efer] until [pt_walk]
    iterate 3 (unfold pt_walk; sail_run [b.cr0, b.efer, b.cpl] using [r0, r1, r2, r3] until [pt_walk])
    exact ⟨or_low _ va (by decide), rfl⟩

/-- 2 MB of code at address 0 and 2 MB of data above it -/
def twoBlocks : Setup where
  page p := if p < 512 then some ⟨0x40000000 + 4096 * p, true, false, true⟩ else if p < 1024 then some ⟨0x40000000 + 4096 * p, true, true, false⟩ else none
  table a := 0x40400000 ≤ a
  aligned p a h := by split at h; (cases h; dsimp only; omega); split at h <;> cases h; dsimp only; omega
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

theorem translates (b : Boot σ) (h : Tables σ) : Translates twoBlocks σ := by
  intro τ s c acc va can
  have e := s.regs
  have b' : Boot τ := by cases b; constructor <;> simp (disch := decide +kernel) only [e] <;> assumption
  have h' : Tables τ := fun a x y => (s.tables a x).trans (h a x y)
  obtain ⟨pa, ⟨l, f⟩ | ⟨l, l', f⟩⟩ := two_can can
  · rw [pa, walk c b' h' va 0 (mask_block va 0 (by omega) (by omega)) acc (.inl ⟨rfl, by cases acc <;> simp [right] at f ⊢⟩)]; congr 2; omega
  · rw [pa, walk c b' h' va 1 (mask_block va 1 (by omega) (by omega)) acc (.inr ⟨rfl, by cases acc <;> simp [right] at f ⊢⟩)]; congr 2; omega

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
def boot (s : State) (σ : St) : St :=
  set (set (set (set (set (set (set (set (set (set (set (set (set (set (set (set (set (set (set (set (set (set (set (set (set (set (set (set (set (set (set (set (set (set (set (set (set (set (set (set (set (σ)
    cur_mode ProcessorMode.LongMode)
    system_mode false)
    ept_active false)
    in_vmx_non_root false)
    system_state SystemState.SysRunning)
    DR7 0x400#64)
    TF 0#1)
    DF 0#1)
    ss_shadow (0 : Nat))
    CR0 0x80000001#64)
    CR4 0x40220#64)
    XCR0 0xe7#64)
    MXCSR_MASK 0xffff#32)
    EFER 0xd00#64)
    CR3 0x40400000#64)
    cur_cpl (3 : Nat))
    has_adx true)
    has_bmi1 true)
    has_bmi2 true)
    has_avx512f true)
    has_avx512vl true)
    has_avx512bw true)
    has_avx512dq true)
    has_avx512_ifma true)
    has_avx512_vbmi2 true)
    has_avx512_vbmi true)
    has_avx512_vnni true)
    has_aesni true)
    has_vaes true)
    has_popcnt true)
    has_gfni true)
    has_fma true)
    RIP s.rip)
    CF ((s.reg Loc.cf).setWidth 1))
    ZF ((s.reg Loc.zf).setWidth 1))
    SF ((s.reg Loc.sf).setWidth 1))
    OF ((s.reg Loc.of).setWidth 1))
    __mxcsr ((s.reg Loc.mxcsr).setWidth 32))
    GPR (Vector.ofFn fun n : Fin 16 => s.reg n.val))
    KREG (Vector.ofFn fun n : Fin 8 => s.reg (Loc.k n)))
    ZMM (Vector.ofFn fun n : Fin 32 => lanes 512 64 fun l => s.reg (Loc.v n l))
def image (s : State) (a : Nat) : Byte := if a < 0x40400000 then s.mem (BitVec.ofNat 64 (a - 0x40000000)) else (entry (a / 8 * 8)).extractLsb' (8 * (a % 8)) 8
theorem witness (s : State) (h : ∀ l ∈ [Loc.cf, Loc.zf, Loc.sf, Loc.of], (s.reg l).toNat < 2) (hm : (s.reg Loc.mxcsr).toNat < 2 ^ 16) : ∃ σ, Rel twoBlocks s σ ∧ ∀ f : Need, f.holds σ := by
  obtain ⟨σ0, t0⟩ := exists_total
  obtain ⟨σ1, e1, m1⟩ := exists_mem (image s) σ0 0x40402010
  have t1 : Total σ1 := t0.of_regs e1
  have t : Total (boot s σ1) := by
    unfold boot; repeat apply Total.set
    exact t1
  have m : (boot s σ1).mem = σ1.mem := by rw [boot]; simp only [mem_set]
  have bit (l) (hl : l ∈ [Loc.cf, Loc.zf, Loc.sf, Loc.of]) : s.reg l = ((s.reg l).setWidth 1).setWidth 64 := by
    have := h l hl; apply BitVec.eq_of_toNat_eq; simp; omega
  refine ⟨boot s σ1, ⟨⟨?_, translates ?_ fun a x y => ?_⟩, ?_, fun va can => ?_, by simp only [boot, getSet]⟩, fun n => ?_⟩
  · constructor <;> first | exact t | (simp only [boot, getSet]; first | done | decide | (apply BitVec.eq_of_toNat_eq; simp [Nat.shiftRight_eq_div_pow]; omega))
  · constructor <;> simp only [boot, getSet]
  · rw [m, m1 _ y, image, if_neg (by omega)]
  · constructor <;> simp only [G, K, Z, boot, getSet] <;> first | exact bit _ (by decide) | skip
    · intro n hn; rw [getElem!_pos _ n hn, Vector.getElem_ofFn]
    · apply BitVec.eq_of_toNat_eq; simp; omega
    · intro n hn; rw [getElem!_pos _ n hn, Vector.getElem_ofFn]
    · intro n hn l hl; rw [getElem!_pos _ n hn, Vector.getElem_ofFn, slice_lanes hl]
  · obtain ⟨pa, l⟩ := two_can can
    rw [pa, m, m1 _ (by omega), image, if_pos (by omega), Nat.add_sub_cancel_left, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  · cases n <;> simp only [Need.holds, boot, getSet] <;> decide

end SailX86
