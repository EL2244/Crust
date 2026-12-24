import SailX86.KBase
/-! # ldmxcsr, stmxcsr; pxor and movq of SSE; vzeroupper, vzeroall -/
noncomputable section
namespace SailX86
open Sail Sail.ConcurrencyInterfaceV1 _root_.X86 _root_.X86.Functions Register Isa Isa.Core Isa.X86 Isa.X86.Dec

variable {T : Setup}
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000
theorem Regs.setMx {v : W} {b : BitVec 32} (R : Regs reg σ) (e : v = b.setWidth 64) : Regs (upd reg Loc.mxcsr v) (SailX86.set σ __mxcsr b) := by
  subst e; cases R
  constructor <;> simp only [sail_simp] <;> intros <;> first | exact upd_same | (rw [upd_ne (by loc_omega)]; solve_by_elim)
theorem k_mx (x : BitVec 32) (h : Op.eval .eqz ((x.extractLsb' 16 16).setWidth 64) 0 0 ≠ 0) : x &&& 0xffff0000#32 = 0#32 ∧ x.extractLsb' 16 16 = 0#16 := by
  have a : (x.extractLsb' 16 16).setWidth 64 = 0#64 := by simpa [Op.eval, W.ofBool] using h
  have b : x.extractLsb' 16 16 = 0#16 := by simpa using congrArg (·.setWidth 16) a
  refine ⟨?_, b⟩
  ext i hi
  have := congrArg (·.getLsbD (i - 16)) b
  by_cases l : i < 16 <;> simp only [← BitVec.getLsbD_eq_getElem, BitVec.getLsbD_and, show 0xffff0000#32 = BitVec.allOnes 32 <<< 16 from rfl, BitVec.getLsbD_shiftLeft, l]
  · simp
  · simp only [BitVec.getLsbD_extractLsb', show i - 16 < 16 by omega, show 16 + (i - 16) = i by omega, decide_true, Bool.true_and] at this; simp [this]
@[sail_spec] theorem k_load {v : BitVec 32} (h : Cfg σ) (a : v &&& 0xffff0000#32 = 0#32) : load_mxcsr v σ = .ok () (set σ __mxcsr v) := by
  have m := h.mxMask
  have n : get σ MXCSR_MASK ≠ 0#32 := fun e => by rw [e] at m; cases m
  have z (k : BitVec 32) (m : k &&& 0xffff#32 = 0xffff#32) : v &&& ~~~k = 0#32 := by
    have : ~~~k = 0xffff0000#32 &&& ~~~k := by
      rw [show 0xffff0000#32 = ~~~0xffff#32 from rfl, ← BitVec.not_or, ← m]; congr 1; ext i hi; simp only [BitVec.getElem_or, BitVec.getElem_and]; cases k[i] <;> simp
    rw [this, ← BitVec.and_assoc, a, BitVec.zero_and]
  exact WP.eq (by sail_run [n, z _ m]; sail_rfl)
theorem k_st (x : BitVec 32) (h : x.extractLsb' 16 16 = 0#16) : (((x.setWidth 64).extractLsb' 0 16).setWidth 64).setWidth 32 = x := by
  have := congrArg BitVec.toNat h; have := x.isLt
  apply BitVec.eq_of_toNat_eq; simp [Nat.shiftRight_eq_div_pow] at *; omega
set_option hygiene false in
macro "k_ld" : tactic => `(tactic| (
  have rq := fi.2 _ (.head _)
  ours_simp at rq
  open_access
  obtain ⟨rq', mx'⟩ := k_mx (rdMem s.mem a 4) (by simpa only [slice_slice, seval, Nat.reduceLeDiff] using rq)))
theorem ldmx (bs h) (H : hd bs = some h) (ok : (h.plain && h.op == 0x0f#8 && bs.getD h.k 0#8 == 0xae#8 && regF bs (h.k + 1) == 2#3 && !(h.rm bs (h.k + 1)).isReg &&
      bs.length == (h.rm bs (h.k + 1)).fin) = true) : Executes bs [] (vI .ldmxcsr [.mem (h.rm bs (h.k + 1)).m]) := by
  k_hd
  obtain ⟨⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, o⟩, dg⟩, hm'⟩, hl⟩ := ok
  generalize hR : rmo x b bs (k + 1) 1 = R at *
  k_open
  rm_cases <;> cases hm'
  vec_sem [Vec.ldmxcsr, nb] at h1; subst h1
  k_ld
  sail_run [hc.long, p, o] using [sc] until [fetch_modrm_raw]
  run_rm [dg, rq']
  intros; sail_closed
  exact ⟨Sys.set___mxcsr (by sail_inv) mx', by sail_inv, by sail_inv, Regs.setMx (by sail_inv) (by val_simp []), by sail_inv, fun _ _ => by simp only [sail_simp],
    by simp only [sail_simp, seval, nx, p, Option.getD_none], by post_log⟩
theorem vldmx (bs h) (H : vhd bs = some h) (ok : (h.map == 1 && h.pp == 0#2 && h.op == 0xae#8 && !h.l && h.v == 0 && regF bs h.k == 2#3 && !(h.rm bs).isReg &&
      bs.length == (h.rm bs).fin && vexOk [] h.map h.op h.pfx (bs.getD h.k 0#8)) = true) : Executes bs [] (vI .vldmxcsr [.mem (h.rm bs).m]) := by
  obtain ⟨r, x, b, w, vl, v, pp, map, op, k⟩ := h
  simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, dg⟩, hm'⟩, hl⟩, ok⟩ := ok
  simp only [VH.rm, regF] at *
  generalize hR : rmo x b bs k 1 = R at *
  open_exec
  rm_cases <;> cases hm'
  vec_sem [Vec.ldmxcsr, nb] at h1; subst h1
  k_ld
  refine vex_spec H hs code p (.inl (by dsimp only; omega)) F ok ?_
  run_rm [dg, rq']
  intros; sail_closed
  exact ⟨Sys.set___mxcsr (by sail_inv) mx', by sail_inv, by sail_inv, Regs.setMx (by sail_inv) (by val_simp []), by sail_inv, fun _ _ => by simp only [sail_simp],
    by simp only [sail_simp, seval, nx, p, Option.getD_none], by post_log⟩
theorem stmx (bs h) (H : hd bs = some h) (ok : (h.plain && h.op == 0x0f#8 && bs.getD h.k 0#8 == 0xae#8 && regF bs (h.k + 1) == 3#3 && !(h.rm bs (h.k + 1)).isReg &&
      bs.length == (h.rm bs (h.k + 1)).fin) = true) : Executes bs [] (vI .stmxcsr [.mem (h.rm bs (h.k + 1)).m]) := by
  k_hd
  obtain ⟨⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, o⟩, dg⟩, hm'⟩, hl⟩ := ok
  generalize hR : rmo x b bs (k + 1) 1 = R at *
  k_open
  rm_cases <;> cases hm'
  vec_sem [Vec.stmxcsr, nb, List.range, List.range.loop, List.map] at h1; subst h1
  open_access
  sail_run [hc.long, p, o] using [sc] until [fetch_modrm_raw]
  run_rm [dg]
  post_store
  · exact bytes_one (by omega) (by simp only [Vec.pack, if_true, ours, hr.mxcsr]; exact (k_st _ hc.mx).trans (BitVec.setWidth_eq _).symm)
  · sail_inv
theorem vstmx (bs h) (H : vhd bs = some h) (ok : (h.map == 1 && h.pp == 0#2 && h.op == 0xae#8 && !h.l && h.v == 0 && regF bs h.k == 3#3 && !(h.rm bs).isReg &&
      bs.length == (h.rm bs).fin && vexOk [] h.map h.op h.pfx (bs.getD h.k 0#8)) = true) : Executes bs [] (vI .vstmxcsr [.mem (h.rm bs).m]) := by
  obtain ⟨r, x, b, w, vl, v, pp, map, op, k⟩ := h
  simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, dg⟩, hm'⟩, hl⟩, ok⟩ := ok
  simp only [VH.rm, regF] at *
  generalize hR : rmo x b bs k 1 = R at *
  open_exec
  rm_cases <;> cases hm'
  vec_sem [Vec.stmxcsr, nb, List.range, List.range.loop, List.map] at h1; subst h1
  open_access
  refine vex_spec H hs code p (.inl (by dsimp only; omega)) F ok ?_
  run_rm [dg]
  post_store
  · exact bytes_one (by omega) (by simp only [Vec.pack, if_true, ours, hr.mxcsr]; exact (k_st _ hc.mx).trans (BitVec.setWidth_eq _).symm)
  · sail_inv

end SailX86
