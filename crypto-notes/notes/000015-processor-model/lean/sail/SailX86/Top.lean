import SailX86.Env2
import SailX86.Eval
import SailX86.Step
/-! # From decode and execute to a whole step; registers after updates -/
noncomputable section
namespace SailX86
open Sail Sail.ConcurrencyInterfaceV1 _root_.X86 _root_.X86.Functions Register Isa Isa.Core Isa.X86 Isa.X86.Dec

variable {T : Setup}
set_option maxHeartbeats 1000000

/-- The state in which Sail decodes -/
structure Pre (T : Setup) (s : State) (bs : List Byte) (σ : St) : Prop where
  sys : Sys T σ
  regs : Regs s.reg σ
  mem : MemRel T s.mem σ
  code : Code T s.rip bs σ
  pos : get σ decode_pos = s.rip
  rel : get σ rip_rel_pending = false
  next : get σ next_rip = none
structure Post (T : Setup) (D : Nat → Prop) (s' : State) (e : Event) (σ τ : St) : Prop where
  sys : Sys T τ
  keeps : Keeps σ τ
  same : Same T σ τ
  regs : Regs s'.reg τ
  mem : MemRel T s'.mem τ
  frame : Frame T e σ τ
  pc : (get τ next_rip).getD (get τ decode_pos) = s'.rip
  log : Logs D e σ τ
/-! A step of ours, in parts -/
def addrOf (μ : Micro) (sym : Sym → W) (nx : W) (s : State) : W := match μ.acc with | some x => x.addr.eval sym nx s.reg (fun _ => 0) | none => 0
def loaded (μ : Micro) (sym : Sym → W) (nx : W) (s : State) : Nat → W :=
  match μ.acc with | some x => if x.load then s.mem.word (addrOf μ sym nx s) x.size else fun _ => 0 | none => fun _ => 0
def out (μ : Micro) (sym : Sym → W) (nx : W) (u : Loc → W) (s : State) : State :=
  let ev := E.eval sym nx s.reg (loaded μ sym nx s)
  ⟨setAll s.reg (μ.sets.map (fun p => (p.1, ev p.2)) ++ μ.undef.map (fun l => (l, u l))),
   match μ.acc with | some x => if x.store.isEmpty then s.mem else s.mem.write (addrOf μ sym nx s) x.size (x.store.map ev) | none => s.mem,
   match μ.next with | .fall => nx | .jump t => ev t | .branch c t => if ev c = 0 then nx else ev t⟩
def touch (μ : Micro) (sym : Sym → W) (nx : W) (s : State) : Event :=
  match μ.acc with | some x => ⟨s.rip, addrOf μ sym nx s, x.size, !x.store.isEmpty, []⟩ | none => ⟨s.rip, 0, 0, false, []⟩
def fine (μ : Micro) (sym : Sym → W) (nx : W) (s : State) : Prop :=
  (∀ x, μ.acc = some x → (addrOf μ sym nx s).toNat % x.align = 0) ∧ ∀ r ∈ μ.require, r.eval sym nx s.reg (loaded μ sym nx s) ≠ 0
theorem step_out {μ : Micro} (h : μ.step sym nx u s = some (s', e)) :
    fine μ sym nx s ∧ { e with leaks := [] } = touch μ sym nx s ∧ ∀ u', μ.step sym nx u' s = some (out μ sym nx u' s, e) := by
  obtain ⟨acc, sets, undef, leaks, req, next⟩ := μ
  unfold Micro.step at *
  obtain ⟨c, h⟩ := Option.ite_none_right_eq_some.1 h
  cases h
  refine ⟨?_, by cases acc <;> rfl, fun u' => (if_pos c).trans (by cases acc <;> rfl)⟩
  cases acc <;> simpa [fine, addrOf, loaded] using c
/-- the flags as Sail leaves them -/
def seen (τ : St) (l : Loc) : W :=
  (if l = Loc.cf then get τ CF else if l = Loc.zf then get τ ZF else if l = Loc.sf then get τ SF else get τ OF : BitVec 1).setWidth 64
def Executes (bs : List Byte) (fs : List Need) (i : Instr) : Prop :=
  ∀ (s : State) (μ : Micro) (sym : Sym → W), Instr.effect i = some μ → fine μ sym (s.rip + BitVec.ofNat 64 bs.length) s →
    ∀ T σ, Pre T s bs σ → (∀ f ∈ fs, f.holds σ) → Allowed T (touch μ sym (s.rip + BitVec.ofNat 64 bs.length) s) →
      WP (decode_execute ()) σ (fun _ τ => Post T (due i s (touch μ sym (s.rip + BitVec.ofNat 64 bs.length) s)) (out μ sym (s.rip + BitVec.ofNat 64 bs.length) (seen τ) s) (touch μ sym (s.rip + BitVec.ofNat 64 bs.length) s) σ τ) never
theorem sem_strip (h : sem i = some μ) : ∃ μ', Instr.effect (strip i) = some μ' ∧ μ = { μ' with leaks := μ.leaks } := by
  obtain ⟨μ', a, rfl⟩ := Option.map_eq_some_iff.1 h
  refine ⟨μ', .trans ?_ a, rfl⟩
  obtain ⟨mn, ops, mask, zero, pub, ev, vx, ob⟩ := i
  cases mn with
  | v m => cases m <;> rfl
  | _ => rfl

def unseen (r : Register) : Bool := ![GPR, ZMM, KREG, CF, ZF, SF, OF, __mxcsr].contains r
theorem Regs.set (h : Regs reg σ) (hr : unseen r = true) : Regs reg (set σ r val) := by
  have e (r') (a : unseen r' = false) : get (SailX86.set σ r val) r' = get σ r' := get_set_ne _ _ (ne_of_pred hr a)
  have x n : G (SailX86.set σ r val) n = G σ n := G_set' _ _ _ _ (ne_of_pred hr (by decide +kernel))
  have y n : Z (SailX86.set σ r val) n = Z σ n := Z_set' _ _ _ _ (ne_of_pred hr (by decide +kernel))
  have z n : K (SailX86.set σ r val) n = K σ n := K_set' _ _ _ _ (ne_of_pred hr (by decide +kernel))
  cases h
  constructor <;> simp (disch := decide +kernel) only [x, y, z, e] <;> assumption
theorem CodeAt.set (c : CodeAt T pc w σ) : CodeAt T pc w (set σ r v) := ⟨c.1, by simpa only [mem_set] using c.2⟩
@[sail_spec] theorem bkpt_spec (h : Cfg σ) : insn_breakpoint_matches a true σ = .ok 0#4 σ := WP.eq (by sail_run [h.dr7]; sail_rfl)
theorem WPE.tryCatch {x : SailME ρ α} (q : WPE x σ Q R never) : WPE (sailTryCatchE x h) σ Q R never := by
  unfold WPE at *; unfold sailTryCatchE PreSail.sailTryCatchE EStateM.tryCatch
  simp only [ExceptT.run] at *
  split at q <;> rename_i hx <;> first | exact q.elim | (simp only [hx]; exact q)

theorem Executes.refines (x : Executes bs fs (strip i)) (hf : ∀ f ∈ fs, f ∈ needs bs i) : Refines bs i := by
  intro T σ s s' e μ0 sym u R C F h1 h2 A
  obtain ⟨μ, h1, eμ⟩ := sem_strip h1
  obtain ⟨fi, to, ou⟩ := step_out h2
  rw [eμ] at fi to ou
  have hc := R.ok.toCfg; have hs := R.ok; have r0 := R.regs; have m0 := R.mem; have s0 : Same T σ σ := .refl
  suffices WP sailStep σ (fun _ τ => ∃ u', Rel T (out μ sym (s.rip + BitVec.ofNat 64 bs.length) u' s) τ ∧ Frame T e σ τ ∧ Same T σ τ ∧ Logs (due i s e) e σ τ) never by
    obtain ⟨_, τ, a, u', c⟩ := this.run; exact ⟨u', _, τ, eμ ▸ ou u', a, c⟩
  sail_run! [hc.shadow, hc.user, hc.tf, R.pc]
  all_goals
    refine WPE.tryCatch ?_
    sail_run [hc.long] until [decode_execute]
    generalize hσ : set _ next_rip _ = σ1
    have h1' : Sys T σ1 := by rw [← hσ]; sail_inv
    have m1 : σ1.mem = σ.mem := by rw [← hσ]; simp only [mem_set]
    have s1 : Same T σ σ1 := by rw [← hσ]; sail_inv
    refine (x s μ sym h1 fi T σ1 ⟨h1', by rw [← hσ]; sail_inv, by rw [← hσ]; sail_inv, ⟨by rw [← hσ]; sail_inv, ?_⟩, ?_, ?_, ?_⟩
      (fun f a => Need.of_same s1 (F f (hf f a))) (to ▸ A : Allowed T (touch _ ..))).mono ?_
    iterate 4 (rw [← hσ]; simp only [sail_simp, R.pc])
    rintro _ τ P
    have hτ := P.sys; have cτ := hτ.toCfg
    have k1 : get τ pending_dbp = 0#4 := by rw [P.keeps _ (by decide +kernel), ← hσ]; simp only [sail_simp]
    have k2 : get τ fault_pending = false := by rw [P.keeps _ (by decide +kernel), ← hσ]; simp only [sail_simp]
    have s2 := s1.trans P.same; have r2 := P.regs; have pc := P.pc; have m2 := P.mem
    have fr : Frame T e σ1 τ := (to.symm ▸ P.frame : Frame T { e with leaks := [] } σ1 τ)
    obtain ⟨lg, l1, l2⟩ : Logs (due i s e) e σ1 τ := (to.symm ▸ P.log : Logs (due (strip i) s { e with leaks := [] }) { e with leaks := [] } σ1 τ)
    replace l1 : get τ __log = lg ++ get σ __log := by rw [l1, ← hσ]; simp only [sail_simp]
    cases hn : get τ next_rip <;> rw [hn] at pc <;> sail_run [cτ.running, cτ.shadow, k1, hn] until [Nat.rec]
    all_goals
      obtain ⟨k, hk⟩ : ∃ k : Nat, get τ sti_shadow = k := ⟨_, rfl⟩
      rcases k with _ | _ | _ | k <;> sail_run [hk, k2] <;>
      refine ⟨seen τ, ⟨by sail_inv, by sail_inv, by sail_inv, by simp only [sail_simp]; exact pc⟩, fun p hp => ?_, by sail_inv, lg, by simp only [sail_simp]; exact l1, l2⟩ <;>
      (simp only [mem_set]; exact m1 ▸ fr p hp)

/-! The log of a step without a store under a mask -/
theorem due_all (h : i.mask = 0 ∨ w = false) : due i s ⟨r, a, n, w, k⟩ j ↔ j < n := by rcases h with h | rfl <;> simp [due, Shows.accessMask, *]
theorem has_nat {a x : W} {n : Nat} : Entry.has (a, (n : Int), w) x ↔ ∃ j < n, x = a + BitVec.ofNat 64 j := by simp [Entry.has]
theorem logs0 (h : get τ __log = get σ __log) : Logs (due i s ⟨r, a, 0, false, k⟩) ⟨r, a, 0, false, k⟩ σ τ := ⟨[], h, nofun, fun j d => nomatch d.1⟩
theorem logs1 {n : Nat} (h : get τ __log = (a, (n : Int), w) :: get σ __log) (m : i.mask = 0 ∨ w = false) (n0 : 0 < n) : Logs (due i s ⟨r, a, n, w, k⟩) ⟨r, a, n, w, k⟩ σ τ :=
  ⟨[_], h, by simp only [Tells, List.mem_singleton, forall_eq, exists_eq_left, has_nat, due_all m]; exact ⟨⟨by omega, id, fun _ => id⟩, fun j d => ⟨trivial, j, d, rfl⟩⟩⟩
theorem logs2 {n : Nat} (h : get τ __log = (a, (n : Int), true) :: (a, (n : Int), false) :: get σ __log) (m : i.mask = 0) (n0 : 0 < n) : Logs (due i s ⟨r, a, n, true, k⟩) ⟨r, a, n, true, k⟩ σ τ :=
  ⟨[_, _], h, by
    simp only [Tells, List.mem_cons, forall_eq_or_imp, exists_eq_or_imp, has_nat, due_all (.inl m)]
    exact ⟨⟨⟨by omega, fun _ => trivial, fun _ => id⟩, ⟨by omega, fun _ => trivial, fun _ => id⟩, nofun⟩, fun j d => .inl ⟨trivial, j, d, rfl⟩⟩⟩
theorem Logs.nil (h : Logs (due i s ⟨r, a, 0, w, k⟩) e σ τ) : get τ __log = get σ __log := by
  obtain ⟨_ | ⟨x, L⟩, a, b, -⟩ := h
  · exact a
  · obtain ⟨p, -, q⟩ := b x (.head _); obtain ⟨j, d, -⟩ := q _ ⟨0, by omega, rfl⟩; exact nomatch d.1
macro "log_eq" : tactic => `(tactic| (simp only [sail_simp, seval]; try with_reducible rfl))
macro "post_log" : tactic => `(tactic| first
  | (with_reducible refine logs0 ?_); log_eq; done
  | (with_reducible refine logs1 ?_ (by first | exact .inr rfl | exact .inl rfl | exact .inl ‹_›) (by omega)); log_eq; done
  | (with_reducible refine logs2 ?_ rfl (by omega)); log_eq; done)

theorem loc_v (n l : Nat) : @Eq Nat (Loc.v n l) (32 + 8 * n + l) := rfl
theorem loc_kn (n : Nat) : @Eq Nat (Loc.k n) (24 + n) := rfl
theorem loc_c : @Eq Nat Loc.cf 16 ∧ @Eq Nat Loc.zf 17 ∧ @Eq Nat Loc.sf 18 ∧ @Eq Nat Loc.of 19 ∧ @Eq Nat Loc.mxcsr 20 := by decide
macro "loc_omega" : tactic => `(tactic| (refine fun (h : @Eq Nat _ _) => ?_; (try simp only [loc_v, loc_kn, loc_c] at h); first | done | omega | (dsimp only [Loc] at *; omega)))
theorem upd_ne (h : x ≠ l) : upd reg l v x = reg x := if_neg h
theorem upd_same : upd reg l v l = v := if_pos rfl
theorem upd_comm {a b : Loc} (h : a ≠ b) : upd (upd reg a x) b y = upd (upd reg b y) a x := by
  funext l; unfold upd; split <;> split <;> simp_all
theorem Regs.setG {d : Nat} {v v' : W} (R : Regs reg σ) (h : d < 16) (e : v = v') : Regs (upd reg d v) (setG σ d v') := by
  subst e; cases R
  constructor <;> (try simp only [getSetG, Z_setG, K_setG]) <;> intros <;> first | (rw [upd_ne (by loc_omega)]; solve_by_elim) | skip
  rename_i n hn
  rw [G_setG _ _ h hn]; split
  · subst d; rw [upd_same]
  · rw [upd_ne (by loc_omega)]; solve_by_elim
theorem Regs.setCF {v : W} {b : BitVec 1} (R : Regs reg σ) (e : v = b.setWidth 64) : Regs (upd reg Loc.cf v) (SailX86.set σ CF b) := by
  subst e; cases R
  constructor <;> simp only [sail_simp] <;> intros <;> first | exact upd_same | (rw [upd_ne (by loc_omega)]; solve_by_elim)
theorem Regs.setZF {v : W} {b : BitVec 1} (R : Regs reg σ) (e : v = b.setWidth 64) : Regs (upd reg Loc.zf v) (SailX86.set σ ZF b) := by
  subst e; cases R
  constructor <;> simp only [sail_simp] <;> intros <;> first | exact upd_same | (rw [upd_ne (by loc_omega)]; solve_by_elim)
theorem Regs.setSF {v : W} {b : BitVec 1} (R : Regs reg σ) (e : v = b.setWidth 64) : Regs (upd reg Loc.sf v) (SailX86.set σ SF b) := by
  subst e; cases R
  constructor <;> simp only [sail_simp] <;> intros <;> first | exact upd_same | (rw [upd_ne (by loc_omega)]; solve_by_elim)
theorem Regs.setOF {v : W} {b : BitVec 1} (R : Regs reg σ) (e : v = b.setWidth 64) : Regs (upd reg Loc.of v) (SailX86.set σ OF b) := by
  subst e; cases R
  constructor <;> simp only [sail_simp] <;> intros <;> first | exact upd_same | (rw [upd_ne (by loc_omega)]; solve_by_elim)

end SailX86
