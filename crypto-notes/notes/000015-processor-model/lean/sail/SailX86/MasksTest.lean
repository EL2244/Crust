import SailX86.MasksVal
/-! # vptestm, vpabs, vpmovm2q by EVEX -/
noncomputable section
namespace SailX86
open Sail Sail.ConcurrencyInterfaceV1 _root_.X86 _root_.X86.Functions Register Isa Isa.Core Isa.X86 Isa.X86.Dec

variable {T : Setup}
set_option maxHeartbeats 2000000
set_option maxRecDepth 20000
attribute [local sail_simp] evex_kreg_dest evex_elem evex_elem_bw
theorem eTestmb (bs h) (H : ehd bs = some h) (ok : (h.map == 2 && h.pp == 1#2 && !h.w && h.z == 0#1 && h.op == 0x26#8 && !h.bc && bs.length == (h.rm bs h.full).fin && evexOk [.avx512] h (bs.getD 5 0#8)) = true) :
    Executes bs [.avx512] (vI .vptestmb [.k (regF bs 5).toNat, .v h.v h.vl, h.op2 (h.rm bs h.full) h.vl] h.aaa) := by
  evex_open
  obtain ⟨⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, hl⟩, ok⟩ := ok
  simp only [EH.rm, regF] at *
  generalize hR : rmo x b bs 5 _ = R at *
  open_exec
  have hd := ((bs.getD 5 0#8).extractLsb' 3 3).isLt
  rcases evex_ll ok with rfl | rfl | rfl <;> rm_cases <;> simp only [EH.full, seval, if_true, if_false, Bool.false_eq_true] at hR
  all_goals
    vec_sem [hv, EH.vl, nb, Vec.testm, Vec.toK, List.tail_cons] at h1
    subst h1
    open_access
    refine evex_spec H hs code p F ok ?_
    run_rm [ptestm_eq' 8 (by decide)]
    to_k
    simp only [Vec.flip]
    elems [hr]
    exact m_test (by decide) _ _
theorem eTestmd (bs h) (H : ehd bs = some h) (ok : (h.map == 2 && h.pp == 1#2 && !h.w && h.z == 0#1 && h.op == 0x27#8 && bs.length == (h.rm bs h.full).fin && evexOk [.avx512] h (bs.getD 5 0#8)) = true) :
    Executes bs [.avx512] (vI .vptestmd [.k (regF bs 5).toNat, .v h.v h.vl, h.op2 (h.rm bs h.full) h.vl] h.aaa) := by
  evex_open
  obtain ⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, hl⟩, ok⟩ := ok
  simp only [EH.rm, regF] at *
  generalize hR : rmo x b bs 5 _ = R at *
  open_exec
  have hd := ((bs.getD 5 0#8).extractLsb' 3 3).isLt
  evex_cases
  all_goals
    vec_sem [hv, EH.vl, nb, Vec.testm, Vec.toK, List.tail_cons] at h1
    subst h1
    open_access
    refine evex_spec H hs code p F ok ?_
    run_rm [ptestm_eq' 32 (by decide)]
    to_k
    simp only [Vec.flip, eval_xor, eval_op1, eval_and, eval_c]
    try rw [el_bcast32 rfl]
    elems [hr]
    exact m_test (by decide) _ _
def evexOkUn (op : Byte) (bs : List Byte) (h : EH) : Bool :=
  h.map == 2 && h.pp == 1#2 && !h.w && h.op == op && h.v == 0 && !h.bc && bs.length == (h.rm bs h.full).fin && evexOk [.avx512] h (bs.getD 5 0#8)
set_option hygiene false in
macro "evex_abs " k:term:max a:term:max : tactic => `(tactic| (
  unfold evexOkUn at ok
  evex_open
  obtain ⟨⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, hl⟩, ok⟩ := ok
  simp only [EH.rm, EH.reg, regF] at *
  generalize hR : rmo x b bs 5 _ = R at *
  open_exec
  rcases evex_ll ok with rfl | rfl | rfl <;> rm_cases <;> simp only [EH.full, seval, if_true, if_false, Bool.false_eq_true] at hR
  all_goals
    vec_sem [EH.vl, nb] at h1
    subst h1
    open_access
    refine evex_spec H hs code p F ok ?_
    run_rm [] using [abs_spec $k]
    post_plain
    masked_write
    rw [slice_lanes hj]
    simp only [Vec.zero]
    elems [hr]
    simpa (disch := omega) only [slice_wide, Nat.reduceSub, BitVec.ofNat_eq_ofNat] using m_abs $a _))
theorem eAbsw (bs h) (H : ehd bs = some h) (ok : evexOkUn 0x1d#8 bs h = true) : Executes bs [.avx512] (vI .vpabsw [.v (h.reg bs) h.vl, h.op2 (h.rm bs h.full) h.vl] h.aaa (h.z == 1#1)) := by
  evex_abs 16 (.inl rfl)
theorem eAbsd (bs h) (H : ehd bs = some h) (ok : evexOkUn 0x1e#8 bs h = true) : Executes bs [.avx512] (vI .vpabsd [.v (h.reg bs) h.vl, h.op2 (h.rm bs h.full) h.vl] h.aaa (h.z == 1#1)) := by
  evex_abs 32 (.inr rfl)
theorem eMovm2q (bs h) (H : ehd bs = some h) (ok : (h.map == 2 && h.pp == 2#2 && h.w && h.op == 0x38#8 && h.aaa == 0 && bs.length == 6 && evexOk [.avx512] h (bs.getD 5 0#8)) = true) :
    Executes bs [.avx512] (vI .vpmovm2q [.v (h.reg bs) h.vl, .k (rmF bs 5).toNat]) := by
  evex_open
  obtain ⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, hl⟩, ok⟩ := ok
  simp only [EH.reg, regF, rmF] at *
  open_exec
  have hb := ((bs.getD 5 0#8).extractLsb' 0 3).isLt
  rcases evex_ll ok with rfl | rfl | rfl
  all_goals
    vec_sem [EH.vl, Vec.maskToVec] at h1
    subst h1
    open_access
    refine evex_spec H hs code p F ok ?_
    sail_run [p, hc.long, movm2_eq]
    post_plain
    simp only [kmask_set]
    rw [ar_unmasked 64 rfl (by omega) (by omega) (by omega)]
    apply Regs.vec (hd := reg5_lt ..)
    case hz => with_reducible first | rfl | exact (BitVec.setWidth_eq _).symm
    case R => sail_inv
    case hn => simp [isVl]
    case hk => simp [isEsize]
    case hc => rfl
    intro j hj
    rw [slice_lanes hj]
    simp only [Vec.mask, Vec.kbit, Vec.zero, ours, hr.k _ hb, set_K]
    generalize BitVec.extractLsb' j 1 _ = y; revert y; decide

end SailX86
