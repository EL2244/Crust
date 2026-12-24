import SailArm.SveBase
import Isa.A64.Forms.Sve
/-! # SVE read at 128 bits: sums, products, selection, on vectors of any length -/
noncomputable section
namespace SailArm
open Sail Armv9 Armv9.Functions Register Isa Isa.Core Isa.A64 Isa.A64.Decode

set_option maxHeartbeats 2000000

theorem Regs.zvec {k d : Nat} {x : BitVec VL} {z : BitVec 2048} (R : Regs reg σ) (hd : d < 32) (hk : isEsize k) (hz : z.extractLsb' 0 128 = x.extractLsb' 0 128)
    (h : ∀ j, j < 128 / k → ((f j).eval sym nx r ld).setWidth k = x.extractLsb' (j * k) k) :
    Regs (setAll reg ((vset d 128 (pack k f)).map fun p => (p.1, E.eval sym nx r ld p.2))) (SailArm.setZ σ d z) :=
  R.vec (x := x.extractLsb' 0 128) hd (.inr rfl) hk (by rw [hz, BitVec.setWidth_eq]) fun j hj => by
    rw [h j hj, slice_slice _ (by rcases hk with rfl | rfl | rfl | rfl <;> omega), Nat.zero_add]
set_option hygiene false in
macro "open_z" " [" ls:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic| (
  intro s s' e μ ops sym u h1 h2 T σ M F VL v
  simp [A64.sem, zsem, zsemAt, anyVl, zwrite, vlOk, ours, $ls,*] at h1
  take_sem
  obtain ⟨rfl, rfl⟩ := step_plain h2
  clear h2
  have hs := M.sys; have hr := M.regs; have hm := M.mem; have hpc := M.pc; have htk := M.taken; have hc := hs.toCfg; have ht := hc.toTotal
  have k0 : Keeps T σ σ := .refl
  have s0 : Same T σ σ := .refl
  have vl := v.cases
  sail_run! [show Int.ediv VL 8 = (VL / 8 : Nat) from rfl, show Int.ediv VL 64 = (VL / 64 : Nat) from rfl, show Int.ediv VL 128 = (VL / 128 : Nat) from rfl]
    using [sveOn_spec hc F, zread_spec ht v, pread_spec ht v, anyActive_spec v, zset_spec ht v, pset_spec ht v]))
set_option hygiene false in
/-- After the result r is known: the equation of element j is left. -/
macro "z_done " k:term:max : tactic => `(tactic| (
  sail_run using [zset_spec ht v]
  post_plain
  refine Regs.zvec (k := $k) hr (BitVec.isLt _) (by simp [isEsize]) ‹_› fun j hj => ?_))
set_option hygiene false in
/-- The loop over the doublewords, with g their values -/
macro "z_loop " g:term:max " [" ls:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic| (
  refine WP.elems0 (N := VL) (k := 64) (n := VL / 64) id $g (by omega) (fun e b he he1 he2 he0 => ?_) fun r hv => ?_
  · sail_run! [subr63, $ls,*] <;> refine ⟨rfl, _, rfl, ?_⟩ <;> dsimp only [id] at he0 ⊢ <;>
      first | (refine congrArg _ ?_; first | rfl | (simp_all [$ls,*]; done)) | (rw [if_neg ‹_›, ← he0, update_self _ he1])
  z_done 64
  rw [show r.extractLsb' (j * 64) 64 = _ from hv j (by omega)]
  ours_simp [hr.el, BitVec.setWidth_eq, Zr_low, Pr_low]))

theorem xZAdd (d n m : BitVec 5) : BodyVL (fun VL => execute_ADD_Z_ZZ__ VL d.toNat 64 m.toNat n.toNat) (.z3 128 .add 64 d.toNat n.toNat m.toNat) := by
  open_z [eq_self]
  z_loop (fun e => (Zr σ n.toNat VL).extractLsb' (e * 64) 64 + (Zr σ m.toNat VL).extractLsb' (e * 64) 64) [eq_self]
theorem zAdd (size : BitVec 2) (Zm Zn Zd : BitVec 5) (ok : (size == 3#2) = true) :
    Body (decode_ADD_Z_ZZ__ size Zm Zn Zd) [.sve2] (.z3 128 .add 64 Zd.toNat Zn.toNat Zm.toNat) none := by
  obtain rfl := eq_of_beq ok
  refine (xZAdd Zd Zn Zm).body fun σ c F VL v Q q => ?_
  sve_decode execute_ADD_Z_ZZ__
theorem xZSub (d n m : BitVec 5) : BodyVL (fun VL => execute_SUB_Z_ZZ__ VL d.toNat 64 m.toNat n.toNat) (.z3 128 .sub 64 d.toNat n.toNat m.toNat) := by
  open_z [eq_self]
  z_loop (fun e => (Zr σ n.toNat VL).extractLsb' (e * 64) 64 - (Zr σ m.toNat VL).extractLsb' (e * 64) 64) [eq_self]
theorem zSub (size : BitVec 2) (Zm Zn Zd : BitVec 5) (ok : (size == 3#2) = true) :
    Body (decode_SUB_Z_ZZ__ size Zm Zn Zd) [.sve2] (.z3 128 .sub 64 Zd.toNat Zn.toNat Zm.toNat) none := by
  obtain rfl := eq_of_beq ok
  refine (xZSub Zd Zn Zm).body fun σ c F VL v Q q => ?_
  sve_decode execute_SUB_Z_ZZ__

theorem xZAddP (d m : BitVec 5) (g : BitVec 3) : BodyVL (fun VL => execute_ADD_Z_P_ZZ__ VL d.toNat 64 g.toNat m.toNat) (.zp 128 .add 64 d.toNat g.toNat m.toNat m.toNat) := by
  have hg := g.isLt
  open_z [show ¬ 16 ≤ g.toNat by omega]
  all_goals
    z_loop (fun e => if (Pr σ g.toNat (VL / 8)).extractLsb' (e * 8) 1 = 1#1 then
      (Zr σ d.toNat VL).extractLsb' (e * 64) 64 + (Zr σ m.toNat VL).extractLsb' (e * 64) 64 else (Zr σ d.toNat VL).extractLsb' (e * 64) 64) [eq_self]
    exact hr.active (by omega) (by omega)
theorem zAddP (size : BitVec 2) (Pg : BitVec 3) (Zm Zdn : BitVec 5) (ok : (size == 3#2) = true) :
    Body (decode_ADD_Z_P_ZZ__ size Pg Zm Zdn) [.sve2] (.zp 128 .add 64 Zdn.toNat Pg.toNat Zm.toNat Zm.toNat) none := by
  obtain rfl := eq_of_beq ok
  refine (xZAddP Zdn Zm Pg).body fun σ c F VL v Q q => ?_
  sve_decode execute_ADD_Z_P_ZZ__
theorem xZSubP (d m : BitVec 5) (g : BitVec 3) : BodyVL (fun VL => execute_SUB_Z_P_ZZ__ VL d.toNat 64 g.toNat m.toNat) (.zp 128 .sub 64 d.toNat g.toNat m.toNat m.toNat) := by
  have hg := g.isLt
  open_z [show ¬ 16 ≤ g.toNat by omega]
  all_goals
    z_loop (fun e => if (Pr σ g.toNat (VL / 8)).extractLsb' (e * 8) 1 = 1#1 then
      (Zr σ d.toNat VL).extractLsb' (e * 64) 64 - (Zr σ m.toNat VL).extractLsb' (e * 64) 64 else (Zr σ d.toNat VL).extractLsb' (e * 64) 64) [eq_self]
    exact hr.active (by omega) (by omega)
theorem zSubP (size : BitVec 2) (Pg : BitVec 3) (Zm Zdn : BitVec 5) (ok : (size == 3#2) = true) :
    Body (decode_SUB_Z_P_ZZ__ size Pg Zm Zdn) [.sve2] (.zp 128 .sub 64 Zdn.toNat Pg.toNat Zm.toNat Zm.toNat) none := by
  obtain rfl := eq_of_beq ok
  refine (xZSubP Zdn Zm Pg).body fun σ c F VL v Q q => ?_
  sve_decode execute_SUB_Z_P_ZZ__
theorem neg_val (x : W) : BitVec.ofInt 64 (-x.toInt) = 0#64 - x := by rw [BitVec.ofInt_neg, BitVec.ofInt_toInt, BitVec.zero_sub]
theorem xZNegP (d n : BitVec 5) (g : BitVec 3) : BodyVL (fun VL => execute_NEG_Z_P_Z__ VL d.toNat 64 g.toNat n.toNat) (.zp 128 .neg 64 d.toNat g.toNat n.toNat n.toNat) := by
  have hg := g.isLt
  open_z [show ¬ 16 ≤ g.toNat by omega]
  all_goals
    z_loop (fun e => if (Pr σ g.toNat (VL / 8)).extractLsb' (e * 8) 1 = 1#1 then
      0#64 - (Zr σ n.toNat VL).extractLsb' (e * 64) 64 else (Zr σ d.toNat VL).extractLsb' (e * 64) 64) [neg_val]
    exact hr.active (by omega) (by omega)
theorem zNegP (size : BitVec 2) (Pg : BitVec 3) (Zn Zd : BitVec 5) (ok : (size == 3#2) = true) :
    Body (decode_NEG_Z_P_Z__ size Pg Zn Zd) [.sve2] (.zp 128 .neg 64 Zd.toNat Pg.toNat Zn.toNat Zn.toNat) none := by
  obtain rfl := eq_of_beq ok
  refine (xZNegP Zd Zn Pg).body fun σ c F VL v Q q => ?_
  sve_decode execute_NEG_Z_P_Z__

theorem xZSmulh (d n m : BitVec 5) : BodyVL (fun VL => execute_SMULH_Z_ZZ__ VL d.toNat 64 m.toNat n.toNat false) (.z3 128 .smulh 64 d.toNat n.toNat m.toNat) := by
  open_z [eq_self]
  z_loop (fun e => BitVec.ofInt 64 (((Zr σ n.toNat VL).extractLsb' (e * 64) 64).toInt * ((Zr σ m.toNat VL).extractLsb' (e * 64) 64).toInt / 2 ^ 64)) [eq_self]
  rfl
theorem zSmulh (size : BitVec 2) (Zm : BitVec 5) (U : BitVec 1) (Zn Zd : BitVec 5) (ok : (size == 3#2) = true) :
    Body (decode_SMULH_Z_ZZ__ size Zm U Zn Zd) [.sve2] (.z3 128 .smulh 64 Zd.toNat Zn.toNat Zm.toNat) none := by
  obtain rfl := eq_of_beq ok
  refine (xZSmulh Zd Zn Zm).body fun σ c F VL v Q q => ?_
  sve_decode execute_SMULH_Z_ZZ__

end SailArm
