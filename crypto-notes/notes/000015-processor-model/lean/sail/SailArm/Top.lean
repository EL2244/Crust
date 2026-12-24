import SailArm.Step
import SailArm.EnvReg
import SailArm.EnvMem2
/-! # From decode and execute to a whole step -/
noncomputable section
namespace SailArm
open Sail Armv9 Armv9.Functions Register Isa Isa.Core Isa.A64 Isa.A64.Decode

variable {T : Setup}

/-- The state in which Sail decodes. -/
structure Pre₀ (T : Setup) (s : State) (σ : St) : Prop where
  sys : Sys T σ
  regs : Regs s.reg σ
  mem : MemRel T s.mem σ
  pc : get σ _PC = s.rip
  see : get σ SEE = -1
  taken : get σ __BranchTaken = false
  guard : T.guarded = false → get σ InGuardedPage = false
structure Pre (T : Setup) (s : State) (σ : St) : Prop extends Pre₀ T s σ where
  btype : checks T σ → (get σ PSTATE).BTYPE = 0#2
  next : checks T σ → get σ BTypeNext = 0#2

/-- The state after the execution, before the address advances. -/
structure Post (T : Setup) (s s' : State) (e : Event) (σ τ : St) : Prop where
  sys : Sys T τ
  keeps : Keeps T σ τ
  same : Same T σ τ
  regs : Regs s'.reg τ
  mem : MemRel T s'.mem τ
  frame : Frame T e σ τ
  pc : if get τ __BranchTaken = true then get τ _PC = s'.rip else get τ _PC = s.rip ∧ s'.rip = s.rip + 4
  log : Touched T e σ τ

/-- From s, the word w leads to s'. -/
def Exec (w : BitVec 32) (fs : List Need) (s s' : State) (e : Event) : Prop :=
  ∀ (T : Setup) (σ : St), Pre T s σ → get σ __ThisInstr = w → (∀ f ∈ fs, f.holds T σ) → Allowed T e → s'.rip.toNat < 2 ^ 55 →
    WP (__DecodeExecute .__A64 w) σ (fun _ τ => Post T s s' e σ τ) never

/-- The same, for one of the states with P -/
def ExecTo (w : BitVec 32) (fs : List Need) (s : State) (P : State → Prop) (e : Event) : Prop :=
  ∀ (T : Setup) (σ : St), Pre T s σ → get σ __ThisInstr = w → (∀ f ∈ fs, f.holds T σ) → Allowed T e →
    WP (__DecodeExecute .__A64 w) σ (fun _ τ => ∃ s', P s' ∧ Post T s s' e σ τ) never

def Executes (w : BitVec 32) (fs : List Need) (i : Ins) (off : Option W) : Prop :=
  ∀ (s s' : State) (e : Event) (μ : Micro) ops sym u,
    Linked off ops sym s.rip → A64.sem i ops = some μ → μ.step sym (s.rip + 4) u s = some (s', e) → s'.rip.toNat < 2 ^ 55 →
    ExecTo w fs s (fun s'' => ∃ u', μ.step sym (s.rip + 4) u' s = some (s'', e)) e

def unseen (r : Register) : Bool := !(isGpr r || [SP_EL0, _Z, _P, PSTATE, FPCR, FPSR].contains r)
theorem Regs.set (h : Regs reg σ) (hr : unseen r = true) : Regs reg (set σ r val) := by
  have e (r') (a : unseen r' = false) : get (SailArm.set σ r val) r' = get σ r' := get_set_ne _ _ (ne_of_pred hr a)
  have x n : X (SailArm.set σ r val) n = X σ n := X_set' _ _ _ _ (by simp [unseen] at hr; exact hr.1)
  have y n : V (SailArm.set σ r val) n = V σ n := V_set' _ _ _ _ (ne_of_pred hr (by decide +kernel))
  have z n : P (SailArm.set σ r val) n = P σ n := P_set' _ _ _ _ (ne_of_pred hr (by decide +kernel))
  cases h
  constructor <;> simp (disch := decide +kernel) only [x, y, z, e] <;> assumption
theorem Regs.set_PSTATE {p : ProcState} (h : Regs reg σ) (a : p.N = (get σ PSTATE).N) (b : p.Z = (get σ PSTATE).Z) (c : p.C = (get σ PSTATE).C)
    (d : p.V = (get σ PSTATE).V) (e : p.DIT = (get σ PSTATE).DIT) : Regs reg (SailArm.set σ PSTATE p) := by
  cases h
  constructor <;> simp only [sail_simp, a, b, c, d, e] <;> assumption
theorem Same.set (h : Same T σ τ) (hr : quiet r = true) : Same T σ (set τ r v) := h.trans (same_set hr)
theorem Same.set_PSTATE {p : ProcState} (h : Same T σ τ) (a : others p = others (get τ PSTATE)) : Same T σ (SailArm.set τ PSTATE p) := h.trans (same_set_PSTATE a)
theorem Same.setX (h : Same T σ τ) : Same T σ (setX τ r v) := h.trans same_setX
theorem Same.setZ (h : Same T σ τ) : Same T σ (setZ τ r v) := by unfold SailArm.setZ; exact h.set (by decide +kernel)
theorem Same.setP (h : Same T σ τ) : Same T σ (setP τ r v) := by unfold SailArm.setP; exact h.set (by decide +kernel)
theorem Same.store (h : Same T σ τ) (c : Can T (·.w) va bs.length) : Same T σ (store τ T va bs) := h.trans (same_store c)

theorem CodeAt.set (c : CodeAt T pc w σ) : CodeAt T pc w (set σ r v) := ⟨c.1, c.2.1, by simpa only [mem_set] using c.2.2⟩
theorem fetch_spec (h : Sys T σ) (c : CodeAt T pc w σ) (q : ∀ g, (T.guarded = false → g = false) → Q w (set σ InGuardedPage g)) :
    WP (AArch64_MemSingle_read pc 4 (plain .AccessType_IFETCH false false false false false) true) σ Q F := by
  have hc := h.toCfg
  obtain ⟨al, cx, cm⟩ := c
  obtain ⟨d, g, r, ⟨f1, f2⟩, f3⟩ := h.mmu.fetch σ .refl hc pc cx
  have al4 := isAligned pc 4 (by omega)
  simp only [Int.cast_ofNat_Int] at al4
  sail_run! [plain, al4] until [AArch64_TranslateAddress]
  all_goals
    refine .of_eq r ?_
    sail_run! [f1, hc.sample] until [PhysMemRead]
  all_goals
    refine physRead_spec (fun j => w.extractLsb' (8 * j) 8) cx f2 (by simpa only [mem_set] using cm) (fun v hv => ?_) rfl rfl
    sail_run
    have : v = w := ext_bytes (n := 4) hv
    exact this ▸ q g f3

@[sail_spec] theorem softStep_spec (h : Cfg σ) : CheckSoftwareStep () σ = .ok () (set σ __InstructionStep false) := WP.eq (by
  sail_run! [h.noStep, h.el] <;> sail_rfl)
@[sail_spec] theorem ssAdvance_spec (h : Cfg σ) : SSAdvance () σ = .ok () σ := WP.eq (by
  sail_run! [h.noStep, h.el] <;> sail_rfl)

theorem acc_ifetch (h : Cfg σ) : CreateAccDescIFetch () σ = .ok (plain .AccessType_IFETCH false false false false false) σ := WP.eq (by sail_run; sail_rfl)

def eret (w : BitVec 32) : Bool := w.extractLsb' 12 20 == 0b11010110100111110000#20
theorem step_to {P : State → Prop} {Z : Bool → Prop} (ne : eret w = false) (R : Rel₀ T s σ) (C : CodeAt T s.rip w σ) (x : ∀ σ1, Pre₀ T s σ1 → (get σ1 PSTATE).BTYPE = (get σ PSTATE).BTYPE → get σ1 BTypeNext = get σ BTypeNext → get σ1 __ThisInstr = w → Same T σ σ1 →
      WP (__DecodeExecute .__A64 w) σ1 (fun _ τ => ∃ s', P s' ∧ Post T s s' e σ1 τ ∧ (checks T σ → get τ BTypeNext = 0#2) ∧ Z (get τ BTypeCompatible)) never) :
    ∃ τ, sailStep σ = .ok () τ ∧ ∃ s', P s' ∧ Rel T s' τ ∧ Frame T e σ τ ∧ Same T σ τ ∧ Touched T e σ τ ∧ Z (get τ BTypeCompatible) := by
  have hc := R.ok.toCfg; have hsys := R.ok
  suffices WP sailStep σ (fun _ τ => ∃ s', P s' ∧ Rel T s' τ ∧ Frame T e σ τ ∧ Same T σ τ ∧ Touched T e σ τ ∧ Z (get τ BTypeCompatible)) never by
    obtain ⟨_, τ, a, b⟩ := this.run; exact ⟨τ, a, b⟩
  have al : s.rip.extractLsb' 0 2 = 0#2 := by have := C.1; apply BitVec.eq_of_toNat_eq; simpa using this
  sail_run [hc.noReset, hc.noCatch, hc.nRW, R.pc, al, _update_EDSCR_Type_PipeAdv, _get_EDSCR_Type_STATUS, _get_EDSCR_Type_HDE] until [AArch64_MemSingle_read]
  refine fetch_spec (T := T) (w := w) ?_ ?_ fun g hg => ?_
  · sail_inv [_update_EDSCR_Type_PipeAdv, _get_EDSCR_Type_STATUS, _get_EDSCR_Type_HDE]
  · simp only [sail_simp, R.pc]; sail_inv
  sail_run [hc.il, hc.noMagic, _update_EDSCR_Type_PipeAdv, _get_EDSCR_Type_STATUS, _get_EDSCR_Type_HDE] until [__DecodeExecute]
  generalize hσ : set _ __currentCond _ = σ1
  have h1 : Sys T σ1 := by rw [← hσ]; sail_inv [_update_EDSCR_Type_PipeAdv, _get_EDSCR_Type_STATUS, _get_EDSCR_Type_HDE]
  have m1 : σ1.mem = σ.mem := by rw [← hσ]; simp only [mem_set]
  have a1 : σ1.accesses = σ.accesses := by rw [← hσ]; simp only [acc_set]
  have s0 : Same T σ σ := .refl
  have s1 : Same T σ σ1 := by rw [← hσ]; sail_inv
  have r0 := R.regs
  refine (x σ1 ⟨h1, by rw [← hσ]; sail_inv, fun va c => m1 ▸ R.mem va c, ?_, ?_, ?_, by rw [← hσ]; simpa only [sail_simp] using hg⟩ ?_ ?_ ?_ s1).mono fun _ τ ⟨s', hP, P, nx, z⟩ => ?_
  · rw [← hσ]; simp only [sail_simp, R.pc]
  · rw [← hσ]; simp only [sail_simp]
  · rw [← hσ]; simp only [sail_simp]
  · rw [← hσ]; simp only [sail_simp]
  · rw [← hσ]; simp only [sail_simp]
  · rw [← hσ]; simp only [sail_simp]
  have hτ := P.sys; have cτ := hτ.toCfg
  have k1 : get τ ShouldAdvanceIT = false := by rw [P.keeps.1 _ (by decide +kernel), ← hσ]; simp only [sail_simp]
  have k2 : get τ ShouldAdvanceSS = true := by rw [P.keeps.1 _ (by decide +kernel), ← hσ]; simp only [sail_simp]
  have k3 : get τ __ThisInstrEnc = .__A64 := by rw [P.keeps.1 _ (by decide +kernel), ← hσ]; simp only [sail_simp]
  have k4 : get τ __ThisInstr = w := by rw [P.keeps.1 _ (by decide +kernel), ← hσ]; simp only [sail_simp]
  unfold eret at ne
  sail_run! [cτ.sample, k1, k2, k3, k4, ne]
  all_goals
    have s2 := s1.trans P.same; have r2 := P.regs; have pc := P.pc; have m2 := P.mem
    refine ⟨s', hP, ⟨⟨by sail_inv, by sail_inv, by sail_inv, ?_⟩, fun f => by simp (disch := decide +kernel) only [checks, feat_set, s2.feat] at f; simp only [sail_simp]; exact nx f, fun f => by simp (disch := decide +kernel) only [checks, feat_set, s2.feat] at f; simp only [sail_simp]; exact nx f⟩, fun p hp => ?_, by sail_inv, by have := P.log; unfold Touched at *; simpa only [acc_set, a1] using this, by simpa only [sail_simp] using z⟩
    · simp_all [sail_simp]
    · simp only [mem_set]; exact m1 ▸ P.frame p hp

theorem step_of {Z : Bool → Prop} (ne : eret w = false) (R : Rel₀ T s σ) (C : CodeAt T s.rip w σ) (x : ∀ σ1, Pre₀ T s σ1 → (get σ1 PSTATE).BTYPE = (get σ PSTATE).BTYPE → get σ1 BTypeNext = get σ BTypeNext → get σ1 __ThisInstr = w → Same T σ σ1 →
      WP (__DecodeExecute .__A64 w) σ1 (fun _ τ => Post T s s' e σ1 τ ∧ (checks T σ → get τ BTypeNext = 0#2) ∧ Z (get τ BTypeCompatible)) never) :
    ∃ τ, sailStep σ = .ok () τ ∧ Rel T s' τ ∧ Frame T e σ τ ∧ Same T σ τ ∧ Touched T e σ τ ∧ Z (get τ BTypeCompatible) :=
  let ⟨τ, a, _, rfl, b⟩ := step_to (P := (· = s')) ne R C fun σ1 a b c d e => (x σ1 a b c d e).mono fun _ _ h => ⟨_, rfl, h⟩
  ⟨τ, a, b⟩

theorem Exec.step (x : Exec w fs s s' e) (ne : eret w = false) (R : Rel T s σ) (C : CodeAt T s.rip w σ) (F : ∀ f ∈ fs, f.holds T σ) (A : Allowed T e) (B : s'.rip.toNat < 2 ^ 55) :
    ∃ τ, sailStep σ = .ok () τ ∧ Rel T s' τ ∧ Frame T e σ τ ∧ Same T σ τ ∧ Touched T e σ τ :=
  (step_of (Z := fun _ => True) ne R.toRel₀ C fun σ1 P b n i s1 => (x T σ1 ⟨P, fun f => b.trans (R.btype (s1.checks ▸ f)), fun f => n.trans (R.next (s1.checks ▸ f))⟩ i (fun f hf => Need.of_same s1 (F f hf)) A B).mono fun _ _ Q => ⟨Q, fun f => Q.keeps.2 (fun f => n.trans (R.next (s1.checks ▸ f))) (s1.checks ▸ f), trivial⟩).imp
    fun _ h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1⟩

theorem WP.pick {m : SailM α} {P : β → α → St → Prop} (h : WP m σ (fun a τ => ∃ b, P b a τ) never) : ∃ b, WP m σ (P b) never :=
  let ⟨_, _, e, b, p⟩ := h.run; ⟨b, .of_eq e p⟩
theorem ExecTo.step {P : State → Prop} (x : ExecTo w fs s P e) (ne : eret w = false) (R : Rel T s σ) (C : CodeAt T s.rip w σ) (F : ∀ f ∈ fs, f.holds T σ) (A : Allowed T e) :
    ∃ s' τ, P s' ∧ sailStep σ = .ok () τ ∧ Rel T s' τ ∧ Frame T e σ τ ∧ Same T σ τ ∧ Touched T e σ τ :=
  let ⟨τ, a, s', p, b⟩ := step_to (P := P) (Z := fun _ => True) ne R.toRel₀ C fun σ1 P b n i s1 =>
    (x T σ1 ⟨P, fun f => b.trans (R.btype (s1.checks ▸ f)), fun f => n.trans (R.next (s1.checks ▸ f))⟩ i (fun f hf => Need.of_same s1 (F f hf)) A).mono fun _ _ ⟨s', p, Q⟩ => ⟨s', p, Q, fun f => Q.keeps.2 (fun f => n.trans (R.next (s1.checks ▸ f))) (s1.checks ▸ f), trivial⟩
  ⟨s', τ, p, a, b.1, b.2.1, b.2.2.1, b.2.2.2.1⟩

/-- The observer has no part in a step but for the words that it is shown. -/
theorem unseen_step {x : Instr} (m : x.mn = .a i) (a : sem x = some μ) (b : μ.step sym nx u s = some (s', e)) :
    ∃ μ' l, A64.sem i x.ops = some μ' ∧ μ'.step sym nx u s = some (s', { e with leaks := l }) ∧
      ∀ u' s'', μ'.step sym nx u' s = some (s'', { e with leaks := l }) → μ.step sym nx u' s = some (s'', e) := by
  simp only [Core.sem, Instr.effect, m, Option.map_eq_some_iff] at a
  obtain ⟨μ', a, rfl⟩ := a
  unfold Micro.step at *
  obtain ⟨c, b⟩ := Option.ite_none_right_eq_some.1 b
  cases b
  obtain ⟨acc, sets, undef, leaks, req, next⟩ := μ'
  cases acc <;> exact ⟨_, _, a, if_pos c, fun _ _ h => by obtain ⟨_, h⟩ := Option.ite_none_right_eq_some.1 h; cases h; exact if_pos c⟩
theorem sem_blind {x : Instr} (m : x.mn = .a i) : sem { x with sees := [] } = A64.sem i x.ops := by
  simp only [Core.sem, Instr.effect, m, Instr.shown, List.contains_nil, Bool.false_eq_true, if_false]; cases A64.sem i x.ops <;> simp [show ∀ l : List LeakRule, l.flatMap (fun _ => ([] : List E)) = [] from fun l => by induction l <;> simp_all]
theorem Executes.refines (x : Executes w fs i off) (n : ∀ f ∈ fs, f ∈ needs w) (ne : eret w = false) : Refines w i off :=
  fun _ _ _ _ _ _ _ _ _ R C F m L a b A B =>
    let ⟨_, _, a, b, c⟩ := unseen_step m a b
    let ⟨s'', τ, ⟨u', p⟩, q⟩ := (x _ _ _ _ _ _ _ L a b B).step ne R C (fun f h => F f (n f h)) A
    ⟨u', s'', τ, c _ _ p, q⟩

end SailArm
