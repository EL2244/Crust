import SailArm.Relation
import SailArm.Bits
/-! # Updates of Sail's state, and what they keep -/
noncomputable section
namespace SailArm
open Sail Armv9 Armv9.Functions Register Isa Isa.Core Isa.A64 Isa.A64.Decode

theorem Sys.toTotal (h : Sys T σ) : Total σ := h.toCfg.toTotal

def setX (σ : St) (n : Nat) (v : W) : St := if n = 31 then σ else set σ (gpr n) (cast (gpr_type n).symm v)
def setZ (σ : St) (n : Nat) (z : BitVec 2048) : St := set σ _Z ((get σ _Z).set! n z)
def setP (σ : St) (n : Nat) (z : BitVec 256) : St := set σ _P ((get σ _P).set! n z)
def setByte (σ : St) (p : Nat) (b : Byte) : St := { σ with mem := σ.mem.insert p b, accesses := σ.accesses ++ [(p, true)] }
/-- n bytes loaded from va on -/
def load (σ : St) (T : Setup) (va : W) (n : Nat) : St := { σ with accesses := σ.accesses ++ span T va n false }
/-- bytes stored at va, va + 1, .. -/
def store (σ : St) (T : Setup) (va : W) : List Byte → St
  | [] => σ
  | b :: r => store (setByte σ (T.pa va) b) T (va + 1) r

/-- registers on which the settings do not depend -/
def free (r : Register) : Bool := scratch r && ![PSTATE, Branchtypetaken, _EDSCR].contains r
def isGpr (r : Register) : Bool := (List.range 31).any (gpr · == r)

theorem ne_of_pred {p : Register → Bool} (h : p r = true) (h' : p r' = false) : r ≠ r' := fun e => by subst e; simp [h] at h'
theorem gpr_all {p : Register → Prop} (h : ∀ n : Fin 31, p (gpr n)) (n : Nat) : p (gpr n) := by
  by_cases l : n < 31
  · exact h ⟨n, l⟩
  · have : gpr n = gpr 30 := by unfold gpr; split <;> first | omega | rfl
    exact this ▸ h 30
theorem gpr_free (n) : free (gpr n) = true := gpr_all (p := (free · = true)) (by decide +kernel) n
theorem gpr_work (n) : work (gpr n) = true := gpr_all (p := (work · = true)) (by decide +kernel) n
theorem gpr_isGpr (n) : isGpr (gpr n) = true := gpr_all (p := (isGpr · = true)) (by decide +kernel) n
theorem gpr_inj (h : n < 31) (h' : m < 31) (e : gpr n = gpr m) : n = m :=
  congrArg Fin.val ((by decide +kernel : ∀ a b : Fin 31, gpr a = gpr b → a = b) ⟨n, h⟩ ⟨m, h'⟩ e)
theorem scratch_of_work (h : work r = true) : scratch r = true := by simp [scratch, h]
theorem scratch_of_free (h : free r = true) : scratch r = true := by simp [free] at h; exact h.1

theorem get_setX (σ n v r) (h : isGpr r = false) : get (setX σ n v) r = get σ r := by
  unfold setX; split
  · rfl
  · exact get_set_ne _ _ (ne_of_pred (gpr_isGpr n) h)
theorem get_setZ (σ n z r) (h : _Z ≠ r) : get (setZ σ n z) r = get σ r := get_set_ne _ _ h
theorem get_setP (σ n z r) (h : _P ≠ r) : get (setP σ n z) r = get σ r := get_set_ne _ _ h
@[sail_simp] theorem mem_setP (σ n v) : (setP σ n v).mem = σ.mem := rfl
@[sail_simp] theorem get_setByte (σ p b r) : get (setByte σ p b) r = get σ r := rfl
theorem regs_store (σ : St) (T va bs) : (store σ T va bs).regs = σ.regs := by
  induction bs generalizing σ va with
  | nil => rfl
  | cons b r ih => exact ih _ _
@[sail_simp] theorem get_store (σ T va bs r) : get (store σ T va bs) r = get σ r := by simp only [get, regs_store]
@[sail_simp] theorem get_load (σ T va n r) : get (load σ T va n) r = get σ r := rfl
@[sail_simp] theorem mem_load (σ T va n) : (load σ T va n).mem = σ.mem := rfl
@[sail_simp] theorem acc_load (σ T va n) : (load σ T va n).accesses = σ.accesses ++ span T va n false := rfl
@[sail_simp] theorem acc_setX (σ n v) : (setX σ n v).accesses = σ.accesses := by unfold setX; split <;> rfl
@[sail_simp] theorem acc_setZ (σ n v) : (setZ σ n v).accesses = σ.accesses := rfl
@[sail_simp] theorem acc_setP (σ n v) : (setP σ n v).accesses = σ.accesses := rfl
@[sail_simp] theorem X_load (σ T va n m) : X (load σ T va n) m = X σ m := rfl
@[sail_simp] theorem V_load (σ T va n m) : V (load σ T va n) m = V σ m := rfl
@[sail_simp] theorem P_load (σ T va n m) : P (load σ T va n) m = P σ m := rfl
@[sail_simp] theorem feat_load (σ T va n) : feat (load σ T va n) = feat σ := rfl
theorem load_setZ (σ T va n t z) : load (setZ σ t z) T va n = setZ (load σ T va n) t z := rfl
theorem span_append (T : Setup) (va : W) (a b st) : span T va a st ++ span T (va + BitVec.ofNat 64 a) b st = span T va (a + b) st := by
  simp only [span, List.range_add, List.map_append, List.map_map, Function.comp_def, BitVec.ofNat_add, BitVec.add_assoc]
theorem span_append' (T : Setup) (va x : W) (a b st) (h : x = va + BitVec.ofNat 64 a) : span T va a st ++ span T x b st = span T va (a + b) st := h ▸ span_append ..
theorem span_zero : span T va 0 st = [] := rfl
theorem load_zero : load σ T va 0 = σ := by simp [load, span]
theorem load_load' (σ : St) (T : Setup) (va x : W) (a b) (h : x = va + BitVec.ofNat 64 a) : load (load σ T va a) T x b = load σ T va (a + b) := by
  simp only [load, List.append_assoc, span_append' _ _ _ _ _ _ h]
theorem acc_store (σ : St) (T va bs) : (store σ T va bs).accesses = σ.accesses ++ span T va bs.length true := by
  induction bs generalizing σ va with
  | nil => simp [store, span]
  | cons b r ih => rw [store, ih, List.length_cons, Nat.add_comm, ← span_append]; simp [setByte, span]
@[sail_simp] theorem mem_setX (σ n v) : (setX σ n v).mem = σ.mem := by unfold setX; split <;> rfl
@[sail_simp] theorem mem_setZ (σ n v) : (setZ σ n v).mem = σ.mem := rfl

open Lean Meta in
simproc getSetX (get (setX _ _ _) _) := fun e => do
  let_expr get s r := e | return .continue
  let_expr setX σ n v := s | return .continue
  unless r.isConst do return .continue
  return .visit { expr := mkApp2 (mkConst ``get) σ r, proof? := mkApp5 (mkConst ``get_setX) σ n v r rflFalse }
open Lean Meta in
simproc getSetZ (get (setZ _ _ _) _) := fun e => do
  let_expr get s r := e | return .continue
  let_expr setZ σ n v := s | return .continue
  unless r.isConst && !r.isConstOf ``_Z do return .continue
  return .visit { expr := mkApp2 (mkConst ``get) σ r, proof? := mkApp5 (mkConst ``get_setZ) σ n v r (mkApp3 (mkConst ``reg_ne) (mkConst ``_Z) r rflFalse) }
open Lean Meta in
simproc getSetP (get (setP _ _ _) _) := fun e => do
  let_expr get s r := e | return .continue
  let_expr setP σ n v := s | return .continue
  unless r.isConst && !r.isConstOf ``_P do return .continue
  return .visit { expr := mkApp2 (mkConst ``get) σ r, proof? := mkApp5 (mkConst ``get_setP) σ n v r (mkApp3 (mkConst ``reg_ne) (mkConst ``_P) r rflFalse) }
attribute [sail_simp] getSetX getSetZ getSetP

theorem X_set' (σ r v n) (h : isGpr r = false) : X (set σ r v) n = X σ n := by
  unfold X; rw [get_set_ne _ _ (ne_of_pred (gpr_isGpr n) h).symm]
theorem V_set' (σ r v n) (h : r ≠ _Z) : V (set σ r v) n = V σ n := by unfold V; rw [get_set_ne _ _ h]
open Lean Meta in
simproc xSet (X (set _ _ _) _) := fun e => do
  let_expr X s n := e | return .continue
  let_expr set σ r v := s | return .continue
  unless r.isConst do return .continue
  return .visit { expr := mkApp2 (mkConst ``X) σ n, proof? := mkApp5 (mkConst ``X_set') σ r v n rflFalse }
open Lean Meta in
simproc vSet (V (set _ _ _) _) := fun e => do
  let_expr V s n := e | return .continue
  let_expr set σ r v := s | return .continue
  unless r.isConst && !r.isConstOf ``_Z do return .continue
  return .visit { expr := mkApp2 (mkConst ``V) σ n, proof? := mkApp5 (mkConst ``V_set') σ r v n (mkApp3 (mkConst ``reg_ne) r (mkConst ``_Z) rflFalse) }
theorem P_set' (σ r v n) (h : r ≠ _P) : P (set σ r v) n = P σ n := by unfold P; rw [get_set_ne _ _ h]
open Lean Meta in
simproc pSet (P (set _ _ _) _) := fun e => do
  let_expr P s n := e | return .continue
  let_expr set σ r v := s | return .continue
  unless r.isConst && !r.isConstOf ``_P do return .continue
  return .visit { expr := mkApp2 (mkConst ``P) σ n, proof? := mkApp5 (mkConst ``P_set') σ r v n (mkApp3 (mkConst ``reg_ne) r (mkConst ``_P) rflFalse) }
attribute [sail_simp] xSet vSet pSet
@[sail_simp] theorem X_setP (σ n z m) : X (setP σ n z) m = X σ m := X_set' _ _ _ _ (by decide +kernel)
@[sail_simp] theorem V_setP (σ n z m) : V (setP σ n z) m = V σ m := V_set' _ _ _ _ (by decide +kernel)
@[sail_simp] theorem P_setZ (σ n z m) : P (setZ σ n z) m = P σ m := P_set' _ _ _ _ (by decide +kernel)
@[sail_simp] theorem P_setX (σ n z m) : P (setX σ n z) m = P σ m := by unfold P; rw [get_setX _ _ _ _ (by decide +kernel)]
@[sail_simp] theorem P_store (σ T va bs m) : P (store σ T va bs) m = P σ m := by simp only [P, get_store]
theorem P_setP (σ z) (h : n < 16) (h' : m < 16) : P (setP σ n z) m = if n = m then z.extractLsb' 0 16 else P σ m := by
  unfold P setP; rw [get_set_same]; split
  · subst_vars; simp [h]
  · simp [*]

theorem X_setX (σ v) (h : n < 32) (h' : m < 32) : X (setX σ n v) m = if n = m ∧ n ≠ 31 then v else X σ m := by
  unfold X setX
  by_cases a : n = 31 <;> by_cases b : m = 31 <;> simp [a, b]
  split
  · subst_vars; rw [get_set_same]; simp
  · rw [get_set_ne _ _ fun e => ‹¬ n = m› (gpr_inj (by omega) (by omega) e)]
@[sail_simp] theorem X_setZ (σ n z m) : X (setZ σ n z) m = X σ m := X_set' _ _ _ _ (by decide +kernel)
@[sail_simp] theorem X_store (σ T va bs m) : X (store σ T va bs) m = X σ m := by simp only [X, get_store]
@[sail_simp] theorem V_setX (σ n z m) : V (setX σ n z) m = V σ m := by unfold V; rw [get_setX _ _ _ _ (by decide +kernel)]
@[sail_simp] theorem V_store (σ T va bs m) : V (store σ T va bs) m = V σ m := by simp only [V, get_store]
theorem V_setZ (σ z) (h : n < 32) (h' : m < 32) : V (setZ σ n z) m = if n = m then z.extractLsb' 0 128 else V σ m := by
  unfold V setZ; rw [get_set_same]; split
  · subst_vars; simp [h]
  · simp [*]

/-! ## Invariants -/

theorem Total.of_regs {σ τ : St} (h : Total σ) (e : τ.regs = σ.regs) : Total τ := fun r => e ▸ h r
theorem Total.setX (h : Total σ) : Total (setX σ n v) := by
  unfold SailArm.setX; split
  · exact h
  · exact h.set _ _
theorem Total.setZ (h : Total σ) : Total (setZ σ n v) := h.set _ _
theorem Total.setP (h : Total σ) : Total (setP σ n v) := h.set _ _
theorem Total.store (h : Total σ) : Total (store σ T va bs) := h.of_regs (regs_store ..)

theorem Total.load (h : Total σ) : Total (load σ T va n) := h

theorem Cfg.congr (h : Cfg σ) (t : Total τ) (e : ∀ r, free r = false → get τ r = get σ r) : Cfg τ := by
  have f : feat τ = feat σ := by funext f; simp only [feat, e FeatureImpl (by decide +kernel)]
  have i : inHost τ = inHost σ := by simp only [inHost, f, e HCR_EL2 (by decide +kernel)]
  have s : sctlr τ = sctlr σ := by simp only [sctlr, i, e SCTLR_EL1 (by decide +kernel), e SCTLR_EL2 (by decide +kernel)]
  cases h
  constructor <;> first | assumption | (simp (disch := decide +kernel) only [f, i, s, e]; assumption)
theorem Cfg.set (h : Cfg σ) (hr : free r = true) : Cfg (set σ r v) :=
  h.congr (h.toTotal.set _ _) fun _ e => get_set_ne _ _ (ne_of_pred hr e)
theorem feat_set (σ r v) (hr : scratch r = true) : feat (set σ r v) = feat σ := by
  funext f; simp only [feat, get_set_ne σ v (ne_of_pred hr (r' := FeatureImpl) (by decide +kernel))]
theorem inHost_set (σ r v) (hr : scratch r = true) : inHost (set σ r v) = inHost σ := by
  simp only [inHost, feat_set σ r v hr, get_set_ne σ v (ne_of_pred hr (r' := HCR_EL2) (by decide +kernel))]
theorem sctlr_set (σ r v) (hr : scratch r = true) : sctlr (set σ r v) = sctlr σ := by
  simp only [sctlr, inHost_set σ r v hr, get_set_ne σ v (ne_of_pred hr (r' := SCTLR_EL1) (by decide +kernel)),
    get_set_ne σ v (ne_of_pred hr (r' := SCTLR_EL2) (by decide +kernel))]
macro "cfg_set " h:ident : tactic => `(tactic| (
  have t := Cfg.toTotal $h
  cases $h:ident
  constructor <;> first | exact t.set _ _ | (simp (disch := decide +kernel) only [feat_set, inHost_set, sctlr_set, getSet, *]; done) | (simp (disch := decide +kernel) only [feat_set, inHost_set, sctlr_set, getSet]; assumption)))
theorem Cfg.set_PSTATE {p : ProcState} (h : Cfg σ) (a : p.EL = (get σ PSTATE).EL) (b : p.nRW = (get σ PSTATE).nRW) (c : p.IL = (get σ PSTATE).IL)
    (d : p.SM = (get σ PSTATE).SM) : Cfg (SailArm.set σ PSTATE p) := by cfg_set h
theorem Cfg.set_Branchtypetaken {b : BranchType} (h : Cfg σ) (a : (b == .BranchType_RESET) = false) : Cfg (SailArm.set σ Branchtypetaken b) := by cfg_set h
theorem Cfg.set__EDSCR {b : BitVec 32} (h : Cfg σ) (a : _get_EDSCR_Type_STATUS b = _get_EDSCR_Type_STATUS (get σ _EDSCR)) (c : _get_EDSCR_Type_HDE b = _get_EDSCR_Type_HDE (get σ _EDSCR)) : Cfg (SailArm.set σ _EDSCR b) := by cfg_set h
theorem Cfg.setX (h : Cfg σ) : Cfg (setX σ n v) := by
  unfold SailArm.setX; split
  · exact h
  · exact h.set (gpr_free n)
theorem Cfg.setZ (h : Cfg σ) : Cfg (setZ σ n v) := h.set (by decide +kernel)
theorem Cfg.setP (h : Cfg σ) : Cfg (setP σ n v) := h.set (by decide +kernel)
theorem Cfg.store (h : Cfg σ) : Cfg (store σ T va bs) := h.congr h.toTotal.store fun _ _ => get_store ..
theorem Cfg.load (h : Cfg σ) : Cfg (load σ T va n) := h.congr h.toTotal fun _ _ => rfl

theorem Same.refl : Same T σ σ := ⟨fun _ _ => rfl, rfl, fun _ _ => rfl⟩
theorem Same.trans (a : Same T σ τ) (b : Same T τ υ) : Same T σ υ :=
  ⟨fun r h => (b.regs r h).trans (a.regs r h), b.pstate.trans a.pstate, fun p h => (b.tables p h).trans (a.tables p h)⟩
theorem Sys.of_same (h : Sys T σ) (s : Same T σ τ) (c : Cfg τ) : Sys T τ :=
  ⟨c, fun υ s' => h.mmu.data υ (s.trans s'), fun υ s' => h.mmu.fetch υ (s.trans s')⟩
theorem Same.feat (s : Same T σ τ) : feat τ = feat σ := by funext f; simp only [SailArm.feat, s.regs FeatureImpl (by decide +kernel)]
theorem Same.checks (s : Same T σ τ) : checks T τ = checks T σ := by simp only [SailArm.checks, s.feat]
theorem Need.of_same {f : Need} (s : Same T σ τ) (h : f.holds T σ) : f.holds T τ := by
  have e := s.regs
  have a : feat τ = feat σ := by funext f; simp only [feat, e FeatureImpl (by decide +kernel)]
  have i : inHost τ = inHost σ := by simp only [inHost, a, e HCR_EL2 (by decide +kernel)]
  have c : sctlr τ = sctlr σ := by simp only [sctlr, i, e SCTLR_EL1 (by decide +kernel), e SCTLR_EL2 (by decide +kernel)]
  cases f <;> simp (disch := decide +kernel) only [Need.holds, checks, a, i, c, e] <;> exact h
attribute [sail_simp] others
def quiet (r : Register) : Bool := scratch r && r != PSTATE
theorem same_set (hr : quiet r = true) : Same T σ (set σ r v) := by
  simp only [quiet, Bool.and_eq_true, bne_iff_ne] at hr
  exact ⟨fun _ e => get_set_ne _ _ (ne_of_pred hr.1 e), by rw [get_set_ne _ _ hr.2], fun _ _ => rfl⟩
theorem same_set_PSTATE {p : ProcState} (a : others p = others (get σ PSTATE)) : Same T σ (set σ PSTATE p) :=
  ⟨fun _ e => get_set_ne _ _ (ne_of_pred (by decide +kernel) e), by rw [get_set_same, a], fun _ _ => rfl⟩
theorem quiet_of_free (h : free r = true) : quiet r = true := by simp [free] at h; simp [quiet, h]
theorem same_setX : Same T σ (setX σ n v) := by
  unfold setX; split
  · exact .refl
  · exact same_set (quiet_of_free (gpr_free n))
theorem Sys.set (h : Sys T σ) (hr : free r = true) : Sys T (set σ r v) := h.of_same (same_set (quiet_of_free hr)) (h.toCfg.set hr)
theorem Sys.set_PSTATE {p : ProcState} (h : Sys T σ) (a : p.EL = (get σ PSTATE).EL) (b : p.nRW = (get σ PSTATE).nRW) (c : p.IL = (get σ PSTATE).IL)
    (d : p.SM = (get σ PSTATE).SM) (o : others p = others (get σ PSTATE)) : Sys T (SailArm.set σ PSTATE p) :=
  h.of_same (same_set_PSTATE o) (h.toCfg.set_PSTATE a b c d)
theorem Sys.set_Branchtypetaken {b : BranchType} (h : Sys T σ) (a : (b == .BranchType_RESET) = false) : Sys T (SailArm.set σ Branchtypetaken b) :=
  h.of_same (same_set (by decide +kernel)) (h.toCfg.set_Branchtypetaken a)
theorem Sys.set__EDSCR {b : BitVec 32} (h : Sys T σ) (a : _get_EDSCR_Type_STATUS b = _get_EDSCR_Type_STATUS (get σ _EDSCR)) (c : _get_EDSCR_Type_HDE b = _get_EDSCR_Type_HDE (get σ _EDSCR)) : Sys T (SailArm.set σ _EDSCR b) :=
  h.of_same (same_set (by decide +kernel)) (h.toCfg.set__EDSCR a c)
theorem Sys.setX (h : Sys T σ) : Sys T (setX σ n v) := h.of_same same_setX h.toCfg.setX
theorem Sys.setZ (h : Sys T σ) : Sys T (setZ σ n v) := h.of_same (same_set (by decide +kernel)) h.toCfg.setZ
theorem Sys.setP (h : Sys T σ) : Sys T (setP σ n v) := h.of_same (same_set (by decide +kernel)) h.toCfg.setP
theorem Same.load (h : Same T σ τ) : Same T σ (load τ T' va n) := ⟨h.1, h.2, h.3⟩
theorem Sys.load (h : Sys T σ) : Sys T (load σ T' va n) := h.of_same Same.refl.load h.toCfg.load

theorem MemRel.load (h : MemRel T m σ) : MemRel T m (load σ T' va n) := h
theorem MemRel.set (h : MemRel T m σ) : MemRel T m (set σ r v) := h
theorem MemRel.setX (h : MemRel T m σ) : MemRel T m (setX σ r v) := fun va c => by rw [mem_setX]; exact h va c
theorem MemRel.setZ (h : MemRel T m σ) : MemRel T m (setZ σ r v) := h
theorem MemRel.setP (h : MemRel T m σ) : MemRel T m (setP σ r v) := h

/-- An instruction wrote to no register outside work, and no branch type but 0. -/
def Keeps (T : Setup) (σ τ : St) : Prop := (∀ r, work r = false → get τ r = get σ r) ∧ ((checks T σ → get σ BTypeNext = 0#2) → checks T σ → get τ BTypeNext = 0#2)
theorem Keeps.refl : Keeps T σ σ := ⟨fun _ _ => rfl, id⟩
theorem Keeps.set (h : Keeps T σ τ) (hr : (work r && ![BTypeNext].contains r) = true) : Keeps T σ (set τ r v) :=
  ⟨fun x e => (get_set_ne _ _ (ne_of_pred (Bool.and_eq_true_iff.1 hr).1 e)).trans (h.1 x e), fun e f => (get_set_ne _ _ (ne_of_pred (p := fun r => work r && ![BTypeNext].contains r) hr (by decide +kernel))).trans (h.2 e f)⟩
theorem Keeps.set_BTypeNext {v : BitVec 2} (h : Keeps T σ τ) (z : get τ BTypeNext = 0#2 → v = 0#2) : Keeps T σ (SailArm.set τ BTypeNext v) := ⟨fun x e => (get_set_ne _ _ (ne_of_pred (by decide +kernel) e)).trans (h.1 x e), fun a b => (get_set_same ..).trans (z (h.2 a b))⟩
theorem Keeps.branch (h : Keeps T σ τ) (f : ¬ checks T σ) : Keeps T σ (SailArm.set τ BTypeNext v) := ⟨fun x e => (get_set_ne _ _ (ne_of_pred (by decide +kernel) e)).trans (h.1 x e), fun _ g => absurd g f⟩
theorem Keeps.setX (h : Keeps T σ τ) : Keeps T σ (setX τ n v) := by
  unfold SailArm.setX; split
  · exact h
  · exact h.set (gpr_all (p := fun r => (work r && ![BTypeNext].contains r) = true) (by decide +kernel) n)
theorem Keeps.setZ (h : Keeps T σ τ) : Keeps T σ (setZ τ n v) := h.set (by decide +kernel)
theorem Keeps.setP (h : Keeps T σ τ) : Keeps T σ (setP τ n v) := h.set (by decide +kernel)
theorem Keeps.load (h : Keeps T σ τ) : Keeps T σ (load τ T va n) := h
theorem Keeps.store (h : Keeps T σ τ) : Keeps T σ (store τ T va bs) := ⟨fun x e => (get_store ..).trans (h.1 x e), fun e f => (get_store ..).trans (h.2 e f)⟩

end SailArm
