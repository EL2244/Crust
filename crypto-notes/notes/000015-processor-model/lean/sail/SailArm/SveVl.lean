import SailArm.SveMove
import SailArm.LanesTbl
/-! # SVE: forms that depend on the length of the vectors, at 128 bits -/
noncomputable section
namespace SailArm
open Sail Armv9 Armv9.Functions Register Isa Isa.Core Isa.A64 Isa.A64.Decode

set_option maxHeartbeats 2000000

theorem nsvl128 (h : Cfg σ) (f : Need.vl128.holds T σ) : CurrentNSVL_read () σ = .ok 128 σ := WP.eq (by
  have a := (_get_ZCR_EL1_Type_LEN (get σ ZCR_EL1)).isLt; have b := (_get_ZCR_EL2_Type_LEN (get σ ZCR_EL2)).isLt; have c := (_get_ZCR_EL3_Type_LEN (get σ ZCR_EL3)).isLt
  have k : ImplementedSVEVectorLength 128 σ = .ok 128 σ := WP.eq (by sail_run; sail_rfl)
  simp only [Need.holds, ← BitVec.toNat_inj, BitVec.toNat_ofNat] at f
  unfold CurrentNSVL_read
  cases e : inHost σ <;> sail_run [h.el, e] until [ImplementedSVEVectorLength] <;> refine .congr (congrArg ImplementedSVEVectorLength (a₂ := (128 : Int)) (by simp [e] at f; omega)) (.of_eq k ?_) <;> sail_run <;> sail_rfl)
theorem at128 (h : Cfg σ) (f : Need.vl128.holds T σ) : AtVL σ 128 := ⟨.inl rfl, WP.eq (by unfold CurrentVL_read; sail_run! [h.sm] using [nsvl128 h f] <;> sail_rfl)⟩
def Body128 (m : SailM Unit) (i : Ins) : Prop :=
  ∀ (s s' : State) (e : Event) (μ : Micro) ops sym u, A64.sem i ops = some μ → μ.step sym (s.rip + 4) u s = some (s', e) →
    ∀ (T : Setup) (σ : St), Mid T s σ → Need.sve2.holds T σ → ∀ VL, AtVL σ VL → VL = 128 → WP m σ (fun _ τ => Post T s s' e σ τ) never
theorem Body128.body (b : Body128 m i) (h : ∀ {T : Setup} σ, Cfg σ → Need.sve2.holds T σ → AtVL σ 128 → ∀ Q, WP m σ Q never → WP m' σ Q never) : Body m' [.sve2, .vl128] i none :=
  fun _ _ _ _ _ _ _ _ x y T σ M F _ _ => let v := at128 M.sys.toCfg (F _ (.tail _ (.head _)))
    h σ M.sys.toCfg (F _ (.head _)) v _ (b _ _ _ _ _ _ _ x y T σ M (F _ (.head _)) _ v rfl)
set_option hygiene false in
macro "open_128" " [" ls:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic| (
  intro s s' e μ ops sym u h1 h2 T σ M F VL v hVL
  subst hVL
  simp [A64.sem, zsem, zsemAt, anyVl, zwrite, vlOk, ours, $ls,*] at h1
  take_sem
  obtain ⟨rfl, rfl⟩ := step_plain h2
  clear h2
  have hs := M.sys; have hr := M.regs; have hm := M.mem; have hpc := M.pc; have htk := M.taken; have hc := hs.toCfg; have ht := hc.toTotal
  have k0 : Keeps T σ σ := .refl
  have s0 : Same T σ σ := .refl
  sail_run using [sveOn_spec hc F, zread_spec ht v] until [SailArm.rounds]))
set_option hygiene false in
macro "decode_128 " f:ident : tactic => `(tactic| (have ht := c.toTotal; sail_run [F.1, F.2.1] using [v.2] until [$f]; exact q))

theorem Zr128 : Zr σ n 128 = V σ n := by unfold Zr V; rfl
theorem ztbl_pick {x : BitVec 8} {tab : BitVec M} {words : List Isa.Core.Src} {A : W} (hc : x.toNat < 16)
    (hw : ∀ w, w * 8 < 16 → Src.eval reg ld (words.getD w (.c 0)) = tab.extractLsb' (64 * w) 64) :
    tab.extractLsb' (x.toNat * 8) 8 = BitVec.setWidth 8 (if Op.ltu.eval (x.setWidth 64) 16#64 0 = 0 then A else
      tr 8 (Op.shr.eval (Src.eval reg ld (words.getD (Op.shr.eval (x.setWidth 64) 3#64 0).toNat (.c 0))) (Op.shl.eval (x.setWidth 64 &&& 7#64) 3#64 0) 0)) := by
  rw [tbl_pick (A := A) hc (by omega) hw, shr_nat _ (k := 3) (by omega), shl_nat _ (k := 3) (by omega), tr,
    (by decide +kernel : ∀ y : BitVec 8, y.setWidth 64 &&& 7#64 = BitVec.setWidth 64 (BitVec.extractLsb' 0 3 (y.setWidth 64))) x]
  simp only [slice0]
theorem xZTbl (d n m : BitVec 5) (tbx : Bool) :
    Body128 (if tbx then execute_TBX_Z_ZZ__ 128 d.toNat 8 m.toNat n.toNat else execute_TBL_Z_ZZ_1 128 d.toNat false 8 m.toNat n.toNat) (.ztbl 128 tbx 8 d.toNat n.toNat m.toNat) := by
  cases tbx
  all_goals
    open_128 [List.range, List.range.loop, show Nat.log2 8 = 3 from rfl]
    apply WP.elems0 (N := 128) (p := id) (k := 8) (n := 16)
    case hn => omega
    case q =>
      intro r hv
      sail_run using [zset_spec ht v]; post_plain
      exact Regs.zvec (k := 8) hr (BitVec.isLt _) (.inl rfl) ‹_› fun j hj => (hv j hj).symm
    intro e b he he1 he2 he0
    sail_run! [Zr128]
    all_goals
      refine ⟨rfl, _, rfl, ?_⟩
      dsimp only [id] at he0 ⊢
      ours_simp [hr.el, hr.lane, E.eval]
      first
      | (refine congrArg _ (ztbl_pick ‹_› fun w hw => ?_)
         rcases (by omega : w = 0 ∨ w = 1) with rfl | rfl
         · exact hr.lo _ n.isLt
         · exact hr.hi _ n.isLt)
      | (rw [tbl_miss (c := 16) ‹_›]; first | rfl | (rw [wide_narrow _ (by omega), ← Zr128, ← he0]; exact (update_self _ he1).symm))
theorem zTbl (size : BitVec 2) (Zm Zn Zd : BitVec 5) (ok : (size == 0#2) = true) :
    Body (decode_TBL_Z_ZZ_1 size Zm Zn Zd) [.sve2, .vl128] (.ztbl 128 false 8 Zd.toNat Zn.toNat Zm.toNat) none := by
  obtain rfl := eq_of_beq ok
  refine (xZTbl Zd Zn Zm false).body fun σ c F v Q q => ?_
  decode_128 execute_TBL_Z_ZZ_1
theorem zTbx (size : BitVec 2) (Zm Zn Zd : BitVec 5) (ok : (size == 0#2) = true) :
    Body (decode_TBX_Z_ZZ__ size Zm Zn Zd) [.sve2, .vl128] (.ztbl 128 true 8 Zd.toNat Zn.toNat Zm.toNat) none := by
  obtain rfl := eq_of_beq ok
  refine (xZTbl Zd Zn Zm true).body fun σ c F v Q q => ?_
  decode_128 execute_TBX_Z_ZZ__

theorem xRdvl (d : BitVec 5) (k : Int) : Body128 (execute_RDVL_R_I__ 128 d.toNat k) (.rdvl 128 d.toNat k) := by
  open_128 [eq_self]
  post_plain
  ours_simp
  exact hr.setX d.isLt (by simp [subr63])
theorem rdvl (imm6 : BitVec 6) (Rd : BitVec 5) (_ : true = true) : Body (decode_RDVL_R_I__ imm6 Rd) [.sve2, .vl128] (.rdvl 128 Rd.toNat imm6.toInt) none := by
  refine (xRdvl Rd _).body fun σ c F v Q q => ?_
  decode_128 execute_RDVL_R_I__

end SailArm
