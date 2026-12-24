import SailArm.Top
import SailArm.Eval
/-! # The glue between a clause of the decoder, its body and a step -/
noncomputable section
namespace SailArm
open Sail Armv9 Armv9.Functions Register Isa Isa.Core Isa.A64 Isa.A64.Decode

variable {T : Setup}

theorem Regs.rd {n w : Nat} (R : Regs reg σ) (h : n < 32) (hw : w ≤ 64) : (rdE w n).eval sym nx reg ld = tr w (X σ n) := by
  unfold rdE; split
  · subst n; simp [E.c, E.eval, Src.eval, X, tr]
  · rw [eval_trunc hw]; simp only [E.reg, E.eval, Src.eval, R.x n (by omega)]

/-! ## The registers after an update -/

theorem loc_v (n l : Nat) : @Eq Nat (Loc.v n l) (32 + 8 * n + l) := rfl
theorem loc_x (n : Nat) : @Eq Nat (xLoc n) (32 + 8 * n + 7) := rfl
theorem loc_k : @Eq Nat spLoc 285 ∧ @Eq Nat fpsrLoc 287 ∧ @Eq Nat ditLoc 286 ∧ @Eq Nat nLoc 18 ∧ @Eq Nat zLoc 17 ∧ @Eq Nat cLoc 16 ∧ @Eq Nat vLoc 19 ∧ @Eq Nat fpcrLoc 20 := by decide
macro "loc_omega" : tactic => `(tactic| (refine fun (h : @Eq Nat _ _) => ?_; simp only [loc_v, loc_x, loc_k] at h; first | done | omega))
theorem upd_ne (h : x ≠ l) : upd reg l v x = reg x := if_neg h
theorem upd_same : upd reg l v l = v := if_pos rfl
theorem Regs.setX {v v' : W} {d : Nat} (R : Regs reg σ) (h : d < 32) (e : v = v') : Regs (updX reg d v) (setX σ d v') := by
  subst e; unfold updX; split
  · subst d; unfold SailArm.setX; exact R
  · cases R
    constructor <;> (try simp only [getSetX, V_setX, P_setX]) <;> intros <;> first | (rw [upd_ne (by loc_omega)]; solve_by_elim) | skip
    rename_i n hn
    rw [X_setX _ _ h (by omega)]; split
    · rename_i c; rw [← c.1, upd_same]
    · rw [upd_ne (by loc_omega)]; solve_by_elim
theorem Regs.setSp {v v' : W} (R : Regs reg σ) (e : v = v') : Regs (upd reg spLoc v) (SailArm.set σ SP_EL0 v') := by
  subst e; cases R
  constructor <;> simp only [sail_simp] <;> intros <;> first | exact upd_same | (rw [upd_ne (by loc_omega)]; solve_by_elim)
theorem Regs.setZ {lo hi : W} {d : Nat} {z : BitVec 2048} (R : Regs reg σ) (h : d < 32) (a : lo = (z.extractLsb' 0 128).extractLsb' 0 64) (b : hi = (z.extractLsb' 0 128).extractLsb' 64 64) :
    Regs (updV reg d lo hi) (setZ σ d z) := by
  subst a b; cases R; unfold updV
  constructor <;> (try simp only [getSetZ, X_setZ, P_setZ]) <;> intros <;>
    first | (rw [upd_ne (by loc_omega), upd_ne (by loc_omega), upd_ne (by loc_omega), upd_ne (by loc_omega)]; solve_by_elim) | skip
  all_goals
    rename_i n hn
    rw [V_setZ _ _ h hn]; split
    · subst d; simp (disch := loc_omega) only [upd_ne, upd_same]
    · iterate 4 rw [upd_ne (by loc_omega)]
      solve_by_elim
theorem Regs.setP {v : W} {d : Nat} {z : BitVec 256} (R : Regs reg σ) (h : d < 16) (a : v.setWidth 16 = z.extractLsb' 0 16) : Regs (upd reg (Loc.v d 4) v) (setP σ d z) := by
  cases R
  constructor <;> (try simp only [getSetP, X_setP, V_setP]) <;> intros <;> first | (rw [upd_ne (by loc_omega)]; solve_by_elim) | skip
  rename_i n hn
  rw [P_setP _ _ h hn]; split
  · subst d; rw [upd_same, a]
  · rw [upd_ne (by loc_omega)]; solve_by_elim
/-- all four flags -/
theorem Regs.flags {n z c v : W} {p : ProcState} (R : Regs reg σ) (hn : n = p.N.setWidth 64) (hz : z = p.Z.setWidth 64) (hc : c = p.C.setWidth 64) (hv : v = p.V.setWidth 64)
    (hd : p.DIT = (get σ PSTATE).DIT) : Regs (upd (upd (upd (upd reg nLoc n) zLoc z) cLoc c) vLoc v) (SailArm.set σ PSTATE p) := by
  subst n z c v; cases R
  constructor <;> simp only [sail_simp, hd] <;> intros <;> simp (disch := loc_omega) only [upd_ne, upd_same] <;> solve_by_elim
theorem Regs.setDit {v : W} {p : ProcState} (R : Regs reg σ) (hd : v = p.DIT.setWidth 64) (a : p.N = (get σ PSTATE).N) (b : p.Z = (get σ PSTATE).Z) (c : p.C = (get σ PSTATE).C)
    (d : p.V = (get σ PSTATE).V) : Regs (upd reg ditLoc v) (SailArm.set σ PSTATE p) := by
  subst v; cases R
  constructor <;> simp only [sail_simp, a, b, c, d] <;> intros <;> simp (disch := loc_omega) only [upd_ne, upd_same] <;> solve_by_elim
theorem Regs.store (R : Regs reg σ) : Regs reg (store σ T va bs) := by
  cases R; constructor <;> simp only [sail_simp] <;> assumption
theorem Regs.load {n : Nat} (R : Regs reg σ) : Regs reg (load σ T va n) := by
  cases R; constructor <;> simp only [sail_simp] <;> assumption
theorem upd_comm {a b : Loc} (h : a ≠ b) : upd (upd reg a x) b y = upd (upd reg b y) a x := by
  funext l; unfold upd; split <;> split <;> simp_all
/-- the flags first, as Sail writes them -/
theorem flags_updX : upd (upd (upd (upd (updX reg d x) nLoc n) zLoc z) cLoc c) vLoc v = updX (upd (upd (upd (upd reg nLoc n) zLoc z) cLoc c) vLoc v) d x := by
  unfold updX; split
  · rfl
  · simp (disch := loc_omega) only [upd_comm (a := xLoc d)]

/-! ## Clauses, bodies, forms -/

structure Mid₀ (T : Setup) (s : State) (σ : St) : Prop where
  sys : Sys T σ
  regs : Regs s.reg σ
  mem : MemRel T s.mem σ
  pc : get σ _PC = s.rip
  taken : get σ __BranchTaken = false
  guard : T.guarded = false → get σ InGuardedPage = false
structure Mid (T : Setup) (s : State) (σ : St) : Prop extends Mid₀ T s σ where
  btype : checks T σ → (get σ PSTATE).BTYPE = 0#2
  next : checks T σ → get σ BTypeNext = 0#2

/-- From s, the function m of Sail leads to s'. -/
def Does (m : SailM Unit) (fs : List Need) (s s' : State) (e : Event) : Prop :=
  ∀ (T : Setup) (σ : St), Mid T s σ → (∀ f ∈ fs, f.holds T σ) → Allowed T e → s'.rip.toNat < 2 ^ 55 →
    WP m σ (fun _ τ => Post T s s' e σ τ) never
def Body (m : SailM Unit) (fs : List Need) (i : Ins) (off : Option W) : Prop :=
  ∀ (s s' : State) (e : Event) (μ : Micro) ops sym u,
    Linked off ops sym s.rip → A64.sem i ops = some μ → μ.step sym (s.rip + 4) u s = some (s', e) → Does m fs s s' e
/-- Sail's decoder takes w to m. -/
def Decodes (w : BitVec 32) (m : SailM Unit) : Prop :=
  ∃ k, ∀ σ, Cfg σ → get σ SEE = -1 → ∀ Q, WP m (set σ SEE k) Q never → WP (__DecodeExecute .__A64 w) σ Q never

theorem Decodes.run {Z : St → Prop} (d : Decodes w m) (P : Pre₀ T s σ) (b : ∀ ρ, Mid₀ T s ρ → get ρ PSTATE = get σ PSTATE → get ρ BTypeNext = get σ BTypeNext → Same T σ ρ → WP m ρ (fun _ τ => Post T s s' e ρ τ ∧ Z τ) never) :
    WP (__DecodeExecute .__A64 w) σ (fun _ τ => Post T s s' e σ τ ∧ Z τ) never := by
  obtain ⟨k, d⟩ := d
  have h := P.sys; have r := P.regs; have mm := P.mem
  have fs : checks T (set σ SEE k) = checks T σ := (same_set (by decide +kernel)).checks
  refine d σ h.toCfg P.see _ ((b _ ⟨by sail_inv, by sail_inv, by sail_inv, ?_, ?_, by simpa only [sail_simp] using P.guard⟩ ?_ ?_ (same_set (by decide +kernel))).mono fun _ τ ⟨Q, z⟩ => ⟨⟨Q.sys, ⟨fun r e => ?_, fun e f => Q.keeps.2 (by simpa only [sail_simp, fs] using e) (fs ▸ f)⟩, ?_, Q.regs, Q.mem, ?_, Q.pc, by have := Q.log; unfold Touched at *; simpa only [acc_set] using this⟩, z⟩)
  · simp only [sail_simp, P.pc]
  · simp only [sail_simp, P.taken]
  · simp only [sail_simp]
  · simp only [sail_simp]
  · rw [Q.keeps.1 r e, get_set_ne _ _ (ne_of_pred (by decide +kernel) e)]
  · exact (same_set (by decide +kernel)).trans Q.same
  · intro p hp; rw [Q.frame p hp, mem_set]
theorem Does.exec (d : Decodes w m) (b : Does m fs s s' e) : Exec w fs s s' e := fun T _ P _ F A B =>
  (d.run (Z := fun _ => True) P.toPre₀ fun _ M p n s => (b T _ ⟨M, fun f => p ▸ P.btype (s.checks ▸ f), fun f => n.trans (P.next (s.checks ▸ f))⟩ (fun f hf => Need.of_same s (F f hf)) A B).mono fun _ _ h => ⟨h, trivial⟩).mono fun _ _ h => h.1
theorem Body.executes (d : Decodes w m) (b : Body m fs i off) : Executes w fs i off :=
  fun _ _ _ _ _ _ u L x y B T σ P i F A => ((b _ _ _ _ _ _ _ L x y).exec d T σ P i F A B).mono fun _ _ h => ⟨_, ⟨u, y⟩, h⟩
/-- Body, for an instruction that leaves values unspecified -/
def BodyTo (m : SailM Unit) (fs : List Need) (i : Ins) (off : Option W) : Prop :=
  ∀ (s s' : State) (e : Event) (μ : Micro) ops sym u,
    Linked off ops sym s.rip → A64.sem i ops = some μ → μ.step sym (s.rip + 4) u s = some (s', e) →
    ∀ (T : Setup) (σ : St), Mid T s σ → (∀ f ∈ fs, f.holds T σ) → Allowed T e → s'.rip.toNat < 2 ^ 55 →
      WP m σ (fun _ τ => ∃ u' s'', μ.step sym (s.rip + 4) u' s = some (s'', e) ∧ Post T s s'' e σ τ) never
theorem BodyTo.executes (d : Decodes w m) (b : BodyTo m fs i off) : Executes w fs i off := fun s _ e μ _ sym _ L x y B T σ P _ F A => by
  obtain ⟨k, d⟩ := d
  have h := P.sys; have r := P.regs; have mm := P.mem
  have S : Same T σ (set σ SEE k) := same_set (by decide +kernel)
  have M : Mid T s (set σ SEE k) := ⟨⟨by sail_inv, by sail_inv, by sail_inv, by simp only [sail_simp, P.pc], by simp only [sail_simp, P.taken], by simpa only [sail_simp] using P.guard⟩, by simpa only [sail_simp, S.checks] using P.btype, by simpa only [sail_simp, S.checks] using P.next⟩
  obtain ⟨⟨u', s''⟩, q⟩ := WP.pick (P := fun (z : (Loc → W) × State) _ τ => μ.step sym (s.rip + 4) z.1 s = some (z.2, e) ∧ Post T s z.2 e (set σ SEE k) τ)
    ((b _ _ _ _ _ _ _ L x y T _ M (fun f hf => Need.of_same S (F f hf)) A B).mono fun _ _ ⟨u', s'', h⟩ => ⟨(u', s''), h⟩)
  refine d σ h.toCfg P.see _ (q.mono fun _ τ ⟨z, Q⟩ => ⟨s'', ⟨u', z⟩, Q.sys, ⟨fun r e => ?_, fun e f => Q.keeps.2 (by simpa only [sail_simp, S.checks] using e) (S.checks ▸ f)⟩, S.trans Q.same, Q.regs, Q.mem, fun p hp => by rw [Q.frame p hp, mem_set], Q.pc,
    by have := Q.log; unfold Touched at *; simpa only [acc_set] using this⟩)
  rw [Q.keeps.1 r e, get_set_ne _ _ (ne_of_pred (by decide +kernel) e)]
class Yields (B : SailM Unit → List Need → Ins → Option W → Prop) : Prop where
  executes : Decodes w m → B m fs i off → Executes w fs i off
instance : Yields Body := ⟨Body.executes⟩
instance : Yields BodyTo := ⟨BodyTo.executes⟩

/-! Which features a word needs follows from its fixed bits. -/
def sure (M V M' V' : BitVec 32) : Bool := M &&& M' == M' && V &&& M' == V'
def never' (M V M' V' : BitVec 32) : Bool := (V ^^^ V') &&& M &&& M' != 0
theorem sure_eq {w M V M' V' : BitVec 32} (h : w &&& M = V) (k : sure M V M' V' = true) : w &&& M' = V' := by
  simp only [sure, Bool.and_eq_true, beq_iff_eq] at k; rw [← k.1, ← BitVec.and_assoc, h, k.2]
theorem never_ne {w M V M' V' : BitVec 32} (h : w &&& M = V) (k : never' M V M' V' = true) : w &&& M' ≠ V' := fun e => by
  subst h e; simp only [never', bne_iff_ne] at k; apply k; ext i hi; simp; cases w[i] <;> cases M[i] <;> cases M'[i] <;> simp
def fine (M V : BitVec 32) (fs : List Need) : Bool :=
  never' M V 0xfffff000 0xd69f0000 && fs.all fun f => (patterns f).any fun p => sure M V p.1 p.2
theorem fine_ok {w M V : BitVec 32} (h : w &&& M = V) (k : fine M V fs = true) : (∀ f ∈ fs, f ∈ needs w) ∧ eret w = false := by
  simp only [fine, Bool.and_eq_true, List.all_eq_true, List.any_eq_true] at k
  refine ⟨fun f hf => ?_, beq_false_of_ne fun e => never_ne h k.1 ?_⟩
  · obtain ⟨p, a, b⟩ := k.2 f hf
    exact List.mem_filter.2 ⟨by cases f <;> decide, List.any_eq_true.2 ⟨p, a, beq_iff_eq.2 (sure_eq h b)⟩⟩
  · ext i hi
    have := congrArg (·.getLsbD (i - 12)) e
    by_cases c : i < 12
    · simp only [← BitVec.getLsbD_eq_getElem, BitVec.getLsbD_and]; revert c; clear this; generalize w.getLsbD i = b; revert b hi i; decide
    · simp only [BitVec.getLsbD_extractLsb', show 12 + (i - 12) = i by omega, show i - 12 < 20 by omega, decide_true, Bool.true_and] at this
      simp only [← BitVec.getLsbD_eq_getElem, BitVec.getLsbD_and, this]; revert c; clear this; revert hi i; decide

/-- The words with the bits V under the mask M that the row reads, and the proof. -/
structure Form where
  row : Row
  fs : List Need
  sound : ∀ w, w &&& row.mask = row.value → (row.read w).ok = true → Executes w fs (row.read w).ins (row.read w).off
  fine : fine row.mask row.value fs = true := by decide
def Form.of (M V : BitVec 32) (read : BitVec 32 → Reading) {B} [Yields B] {m : BitVec 32 → SailM Unit} {fs} (d : ∀ w, w &&& M = V → Decodes w (m w))
    (b : ∀ w, (read w).ok = true → B (m w) fs (read w).ins (read w).off) (f : SailArm.fine M V fs = true := by decide) : Form := ⟨⟨M, V, read⟩, fs, fun w h o => Yields.executes (d w h) (b w o), f⟩

end SailArm
