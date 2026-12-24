import SailArm.SveBase
import SailArm.LanesMul
/-! # SVE: mul, mla, adr, ptrue -/
noncomputable section
namespace SailArm
open Sail Armv9 Armv9.Functions Register Isa Isa.Core Isa.A64 Isa.A64.Decode

set_option maxHeartbeats 2000000

theorem xZMul (d n m : BitVec 5) : BodyVL (fun VL => execute_MUL_Z_ZZ__ VL d.toNat 64 m.toNat n.toNat) (.z3 anyVl .mul 64 d.toNat n.toNat m.toNat) := by
  open_sve [eq_self]
  sve_loop (fun e => (Zr σ n.toNat VL).extractLsb' (e * 64) 64 * (Zr σ m.toNat VL).extractLsb' (e * 64) 64) [ofInt_mul_nat]
  all_goals rfl
theorem zMul (size : BitVec 2) (Zm Zn Zd : BitVec 5) (ok : (size == 3#2) = true) :
    Body (decode_MUL_Z_ZZ__ size Zm Zn Zd) [.sve2] (.z3 anyVl .mul 64 Zd.toNat Zn.toNat Zm.toNat) none := by
  obtain rfl := eq_of_beq ok
  refine (xZMul Zd Zn Zm).body fun σ c F VL v Q q => ?_
  sve_decode execute_MUL_Z_ZZ__

theorem xZMla (d n m : BitVec 5) (g : BitVec 3) : BodyVL (fun VL => execute_MLA_Z_P_ZZZ__ VL d.toNat 64 g.toNat m.toNat n.toNat false) (.zp anyVl .mla 64 d.toNat g.toNat n.toNat m.toNat) := by
  have hg := g.isLt
  open_sve [show ¬ 16 ≤ g.toNat by omega]
  all_goals
    sve_loop (fun e => if (Pr σ g.toNat (VL / 8)).extractLsb' (e * 8) 1 = 1#1 then
      (Zr σ d.toNat VL).extractLsb' (e * 64) 64 + (Zr σ n.toNat VL).extractLsb' (e * 64) 64 * (Zr σ m.toNat VL).extractLsb' (e * 64) 64 else (Zr σ d.toNat VL).extractLsb' (e * 64) 64) [ofInt_mul_nat]
    all_goals exact hr.active (by omega) (by omega)
theorem zMla (size : BitVec 2) (Zm : BitVec 5) (op : BitVec 1) (Pg : BitVec 3) (Zn Zda : BitVec 5) (ok : (size == 3#2) = true) :
    Body (decode_MLA_Z_P_ZZZ__ size Zm op Pg Zn Zda) [.sve2] (.zp anyVl .mla 64 Zda.toNat Pg.toNat Zn.toNat Zm.toNat) none := by
  obtain rfl := eq_of_beq ok
  refine (xZMla Zda Zn Zm Pg).body fun σ c F VL v Q q => ?_
  sve_decode execute_MLA_Z_P_ZZZ__

theorem adr_val (x : W) (k : Nat) : BitVec.ofInt 64 ((x.toNat : Int) * (2 ^ k : Nat)) = x <<< k := by
  rw [← Int.natCast_mul, BitVec.ofInt_natCast]; apply BitVec.eq_of_toNat_eq; simp [Nat.shiftLeft_eq]
theorem xZAdr (d n m : BitVec 5) (k : BitVec 2) : BodyVL (fun VL => execute_ADR_Z_AZ_SD_same_scaled VL d.toNat 64 m.toNat (2 ^ k.toNat) n.toNat 64 true) (.zadr anyVl 64 d.toNat n.toNat m.toNat k.toNat) := by
  have hk := k.isLt
  open_sve [show ¬ 3 < k.toNat by omega]
  sve_loop (fun e => (Zr σ n.toNat VL).extractLsb' (e * 64) 64 + (Zr σ m.toNat VL).extractLsb' (e * 64) 64 <<< k.toNat) [adr_val]
theorem zAdr (sz : BitVec 1) (Zm : BitVec 5) (msz : BitVec 2) (Zn Zd : BitVec 5) (ok : (sz == 1#1) = true) :
    Body (decode_ADR_Z_AZ_SD_same_scaled sz Zm msz Zn Zd) [.sve2] (.zadr anyVl 64 Zd.toNat Zn.toNat Zm.toNat msz.toNat) none := by
  obtain rfl := eq_of_beq ok
  refine (xZAdr Zd Zn Zm msz).body fun σ c F VL v Q q => ?_
  rcases bv2 msz with rfl | rfl | rfl | rfl <;> sve_decode execute_ADR_Z_AZ_SD_same_scaled

theorem halves16 (x : BitVec n) : @Eq (BitVec 16) (x.extractLsb' (1 * 8) 8 +++ x.extractLsb' (0 * 8) 8) (x.extractLsb' 0 16) := by
  ext i hi; simp only [← BitVec.getLsbD_eq_getElem, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']; grind
theorem xPtrue (d : BitVec 4) (pat : BitVec 5) (hp : pat = 1#5 ∨ pat = 2#5) : BodyVL (fun VL => execute_PTRUE_P_S__ VL d.toNat 64 pat false) (.ptrue anyVl d.toNat 64 pat.toNat) := by
  intro s s' e μ ops sym u h1 h2 T σ M F VL v
  have hd := d.isLt
  have hs := M.sys; have hr := M.regs; have hm := M.mem; have hpc := M.pc; have htk := M.taken; have hc := hs.toCfg; have ht := hc.toTotal
  have k0 : Keeps T σ σ := .refl
  have s0 : Same T σ σ := .refl
  have vl := v.cases
  have c : fdiv_int VL 64 = (VL / 64 : Nat) := by rcases vl with rfl | rfl | rfl | rfl | rfl <;> rfl
  rcases hp with rfl | rfl
  all_goals
    simp [A64.sem, zsem, zsemAt, anyVl, vlOk, ours, show ¬ 16 ≤ d.toNat by omega] at h1
    take_sem
    obtain ⟨rfl, rfl⟩ := step_plain h2
    sail_run [show Int.ediv VL 8 = (VL / 8 : Nat) from rfl, show Int.ediv VL 64 = (VL / 64 : Nat) from rfl, c] using [sveOn_spec hc F, v.2]
    apply WP.elems (N := VL / 8) (k := 8) (n := VL / 64) id
    case hn => omega
    case hs => intro e b he he1 he2; sail_run; exact ⟨rfl, _, rfl, rfl⟩
    intro r hv
    sail_run using [pset_spec ht v]
    post_plain
    ours_simp
    refine hr.setP hd ?_
    have a := hv 0 (by omega); have b := hv 1 (by omega)
    rw [‹BitVec.extractLsb' 0 16 _ = _›, ← halves16 r]; dsimp only [id] at a b; rw [a, b]; rfl
theorem ptrue (size : BitVec 2) (S : BitVec 1) (pat : BitVec 5) (Pd : BitVec 4) (ok : (size == 3#2 && (pat == 1#5 || pat == 2#5)) = true) :
    Body (decode_PTRUE_P_S__ size S pat Pd) [.sve2] (.ptrue anyVl Pd.toNat 64 pat.toNat) none := by
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at ok
  obtain ⟨rfl, hp⟩ := ok
  refine (xPtrue Pd pat hp).body fun σ c F VL v Q q => ?_
  sve_decode execute_PTRUE_P_S__

end SailArm
