import SailArm.DecCSys
import SailArm.CPac
/-! # bti c after a branch; paciasp and autiasp that sign -/
noncomputable section
namespace SailArm
open Sail Armv9 Armv9.Functions Register Isa Isa.Core Isa.A64 Isa.A64.Decode

set_option maxHeartbeats 1000000
variable {T : Setup}

theorem Signs.same {r sp r' : W} (h : Signs T σ r sp r') (s : Same T σ τ) : Signs T τ r sp r' :=
  ⟨by have := h.pauth; unfold feat at *; rwa [s.regs _ (by decide +kernel)], fun ρ a => h.add ρ (s.trans a), fun ρ a => h.auth ρ (s.trans a)⟩
set_option hygiene false in
macro "open_mid" : tactic => `(tactic| (have hs := M.sys; have hr := M.regs; have hm := M.mem; have hpc := M.pc; have htk := M.taken; have hc := hs.toCfg; have ht := hc.toTotal; have hk : Keeps T σ σ := .refl; have hsame : Same T σ σ := .refl))
theorem step_bti (R : Rel₀ T s σ) (b : (get σ PSTATE).BTYPE ≠ 3#2) (C : CodeAt T s.rip 0xd503245f#32 σ) :
    ∃ τ, sailStep σ = .ok () τ ∧ Rel T { s with rip := s.rip + 4 } τ ∧ Frame T ⟨s.rip, 0, 0, false, []⟩ σ τ ∧ Same T σ τ ∧ Touched T ⟨s.rip, 0, 0, false, []⟩ σ τ ∧ get τ BTypeCompatible = true :=
  step_of (Z := (· = true)) rfl R C fun _ P e _ _ _ => (dCSys1 _ rfl).run P fun σ M p _ _ => by
    open_mid
    rw [← e, ← p] at b
    sail_run; sail_closed; refine ⟨?_, by simp only [sail_simp], by simpa only [sail_simp, Bool.not_eq_true', beq_eq_false_iff_ne] using b⟩; post_plain; sail_inv
theorem plain_step (R : Rel T s σ) (C : CodeAt T s.rip w σ) (x : ∀ σ1, Pre₀ T s σ1 → (get σ1 PSTATE).BTYPE = (get σ PSTATE).BTYPE → Same T σ σ1 → WP (__DecodeExecute .__A64 w) σ1 (fun _ τ => Post T s s' e σ1 τ ∧ True) never)
    (ne : eret w = false := by rfl) : ∃ τ, sailStep σ = .ok () τ ∧ Rel T s' τ ∧ Frame T e σ τ ∧ Same T σ τ ∧ Touched T e σ τ :=
  (step_of (Z := fun _ => True) ne R.toRel₀ C fun σ1 P b n _ s1 => (x σ1 P b s1).mono fun _ _ Q => ⟨Q.1, fun f => Q.1.keeps.2 (fun f => n.trans (R.next (s1.checks ▸ f))) (s1.checks ▸ f), trivial⟩).imp fun _ h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1⟩
theorem step_pac (R : Rel T s σ) (C : CodeAt T s.rip 0xd503233f#32 σ) (S : Signs T σ (s.reg (xLoc 30)) (s.reg spLoc) r') :
    ∃ τ, sailStep σ = .ok () τ ∧ Rel T { s with reg := upd s.reg (xLoc 30) r', rip := s.rip + 4 } τ ∧ Frame T ⟨s.rip, 0, 0, false, []⟩ σ τ ∧ Same T σ τ ∧ Touched T ⟨s.rip, 0, 0, false, []⟩ σ τ :=
  plain_step R C fun _ P b s1 => (dPaciasp _ rfl).run (Z := fun _ => True) P fun σ M p _ s2 => WP.mono (q := fun _ _ h => ⟨h, trivial⟩) <| by
    open_mid
    have S := S.same (s1.trans s2)
    have hb (f : checks T σ) : (get σ PSTATE).BTYPE = 0#2 := by rw [p, b, R.btype ((s1.trans s2).checks ▸ f)]
    rw [hr.x 30 (by omega), hr.sp] at S
    have k (ρ) (c : Cfg ρ) (s : Same T σ ρ) : AddPACIA (X σ 30) (get σ SP_EL0) ρ = .ok r' ρ := S.add ρ s c
    have fs (b) : feat (set σ BTypeCompatible b) = feat σ := feat_set _ _ _ (by decide +kernel)
    have f := S.pauth
    have s0 : Same T σ σ := .refl
    sail_run! [f, fs, hc.el] using [k, xread_spec (n := 30), xset_spec (n := 30)] <;> post_plain <;>
      first | exact hr.setXn (by omega) rfl | simpa only [sail_simp] using (hr.set (r := BTypeCompatible) (by decide +kernel)).setXn (n := 30) (by omega) rfl
theorem step_aut (R : Rel T s σ) (C : CodeAt T s.rip 0xd50323bf#32 σ) (S : Signs T σ r (s.reg spLoc) (s.reg (xLoc 30))) :
    ∃ τ, sailStep σ = .ok () τ ∧ Rel T { s with reg := upd s.reg (xLoc 30) r, rip := s.rip + 4 } τ ∧ Frame T ⟨s.rip, 0, 0, false, []⟩ σ τ ∧ Same T σ τ ∧ Touched T ⟨s.rip, 0, 0, false, []⟩ σ τ :=
  plain_step R C fun _ P _ s1 => (dCSys6 _ rfl).run (Z := fun _ => True) P fun σ M _ _ s2 => WP.mono (q := fun _ _ h => ⟨h, trivial⟩) <| by
    open_mid
    have S := S.same (s1.trans s2)
    rw [hr.x 30 (by omega), hr.sp] at S
    have k : AuthIA (X σ 30) (get σ SP_EL0) false σ = .ok r σ := S.auth σ .refl hc
    have f := S.pauth
    sail_run [f, hc.el] using [k, xread_spec (n := 30), xset_spec (n := 30)]; post_plain; exact hr.setXn (by omega) rfl

end SailArm
