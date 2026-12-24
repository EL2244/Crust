import SailX86.KSse
import SailX86.ArShift
import SailX86.PBase
import SailX86.BMul
/-! # Legacy SSE on registers -/
noncomputable section
namespace SailX86
open Sail Sail.ConcurrencyInterfaceV1 _root_.X86 _root_.X86.Functions Register Isa Isa.Core Isa.X86 Isa.X86.Dec

variable {T : Setup}
set_option maxHeartbeats 2000000
set_option maxRecDepth 20000
theorem Regs.sseVec {d k : Nat} {f : Nat → E} {x : BitVec 128} (R0 : Regs reg σ) (R : Regs reg τ) (hd : d < 32) (hk : isEsize k)
    (h : ∀ j, j < 128 / k → ((f j).eval sym nx r ld).setWidth k = x.extractLsb' (j * k) k) :
    Regs (upd (upd reg (Loc.v d 0) ((Vec.pack k f 0).eval sym nx r ld)) (Loc.v d 1) ((Vec.pack k f 1).eval sym nx r ld))
      (SailX86.set τ ZMM (vectorUpdate (get σ ZMM) d (BitVec.updateSubrange' (get σ ZMM)[d]! 0 128 x))) :=
  Regs.setLow R0 R hd (eval_vpack hk 0 fun j _ a => h j (by rcases hk with rfl | rfl | rfl | rfl <;> omega)) (eval_vpack hk 1 fun j _ a => h j (by rcases hk with rfl | rfl | rfl | rfl <;> omega))
theorem c_not16 (a b) : (16 ≤ reg4 a b) = False := eq_false (Nat.not_le.2 (reg4_lt ..))
set_option hygiene false in
macro "sse_open" : tactic => `(tactic| (
  k_hd
  obtain ⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, o⟩, rg⟩, hl⟩ := ok
  generalize hR : rmo x b bs (k + 1) 1 = R at *
  reg_rm
  k_open))
set_option hygiene false in
/-- the equations of the elements are left -/
macro "sse_run" " [" ls:Lean.Parser.Tactic.simpLemma,* "]" " using " "[" us:term,* "]" : tactic => `(tactic| (
  vec_sem [Vec.sse, Vec.isBcast, Option.any_none, List.any_cons, List.any_nil, c_not16, Vec.setLanes, List.range, List.range.loop, List.map, List.take, Vec.shift, Vec.shuf4, Vec.unpack, reduceCtorEq,
    ar_imm, ne_eq, not_true_eq_false, or_self, Bool.or_self, decide_false] at h1
  subst h1
  ours_simp
  sail_run [hc.long, p, md, $ls,*] using [sc, $us,*]
  post_plain
  refine Regs.sseVec hr (by sail_inv) (reg4_lt32 ..) (by simp [isEsize]) fun j hj => ?_))
theorem c_mul16 (x y : BitVec 16) (σ) : packed_elem_op .PB_MulLow x y σ = .ok (x * y) σ := WP.eq (by
  sail_run; refine ⟨?_, rfl⟩
  exact (trunc_int _).trans (imul_lo ..))
theorem c_mulw (x y : BitVec 16) : (Op.eval .mul (x.setWidth 64) (y.setWidth 64) 0).setWidth 16 = x * y := by
  show (x.setWidth 64 * y.setWidth 64).setWidth 16 = _; rw [BitVec.setWidth_mul _ _ (by decide)]; simp
theorem s_paddw (bs h) (H : hd bs = some h) (ok : (h.o66 && !h.f2 && !h.f3 && h.op == 0x0f#8 && bs.getD h.k 0#8 == 0xfd#8 && (h.rm bs (h.k + 1)).isReg && bs.length == h.k + 2) = true) :
    Executes bs [] (vI .paddw [.v (reg4 h.r (regF bs (h.k + 1))) 128, .v (h.rm bs (h.k + 1)).n 128]) := by
  sse_open
  sse_run [o] using [binop_spec .PB_Add 16 (· + ·) fun _ _ _ => rfl]
  rw [slice_lanes hj]; elems [hr]
  exact ar_add _ _ (by omega)
theorem s_paddd (bs h) (H : hd bs = some h) (ok : (h.o66 && !h.f2 && !h.f3 && h.op == 0x0f#8 && bs.getD h.k 0#8 == 0xfe#8 && (h.rm bs (h.k + 1)).isReg && bs.length == h.k + 2) = true) :
    Executes bs [] (vI .paddd [.v (reg4 h.r (regF bs (h.k + 1))) 128, .v (h.rm bs (h.k + 1)).n 128]) := by
  sse_open
  sse_run [o] using [binop_spec .PB_Add 32 (· + ·) fun _ _ _ => rfl]
  rw [slice_lanes hj]; elems [hr]
  exact ar_add _ _ (by omega)
theorem s_paddq (bs h) (H : hd bs = some h) (ok : (h.o66 && !h.f2 && !h.f3 && h.op == 0x0f#8 && bs.getD h.k 0#8 == 0xd4#8 && (h.rm bs (h.k + 1)).isReg && bs.length == h.k + 2) = true) :
    Executes bs [] (vI .paddq [.v (reg4 h.r (regF bs (h.k + 1))) 128, .v (h.rm bs (h.k + 1)).n 128]) := by
  sse_open
  sse_run [o] using [binop_spec .PB_Add 64 (· + ·) fun _ _ _ => rfl]
  rw [slice_lanes hj]; elems [hr]
theorem s_psubw (bs h) (H : hd bs = some h) (ok : (h.o66 && !h.f2 && !h.f3 && h.op == 0x0f#8 && bs.getD h.k 0#8 == 0xf9#8 && (h.rm bs (h.k + 1)).isReg && bs.length == h.k + 2) = true) :
    Executes bs [] (vI .psubw [.v (reg4 h.r (regF bs (h.k + 1))) 128, .v (h.rm bs (h.k + 1)).n 128]) := by
  sse_open
  sse_run [o] using [binop_spec .PB_Sub 16 (· - ·) fun _ _ _ => rfl]
  rw [slice_lanes hj]; elems [hr]
  exact ar_sub _ _ (by omega)
theorem s_psubd (bs h) (H : hd bs = some h) (ok : (h.o66 && !h.f2 && !h.f3 && h.op == 0x0f#8 && bs.getD h.k 0#8 == 0xfa#8 && (h.rm bs (h.k + 1)).isReg && bs.length == h.k + 2) = true) :
    Executes bs [] (vI .psubd [.v (reg4 h.r (regF bs (h.k + 1))) 128, .v (h.rm bs (h.k + 1)).n 128]) := by
  sse_open
  sse_run [o] using [binop_spec .PB_Sub 32 (· - ·) fun _ _ _ => rfl]
  rw [slice_lanes hj]; elems [hr]
  exact ar_sub _ _ (by omega)
theorem s_psubq (bs h) (H : hd bs = some h) (ok : (h.o66 && !h.f2 && !h.f3 && h.op == 0x0f#8 && bs.getD h.k 0#8 == 0xfb#8 && (h.rm bs (h.k + 1)).isReg && bs.length == h.k + 2) = true) :
    Executes bs [] (vI .psubq [.v (reg4 h.r (regF bs (h.k + 1))) 128, .v (h.rm bs (h.k + 1)).n 128]) := by
  sse_open
  sse_run [o] using [binop_spec .PB_Sub 64 (· - ·) fun _ _ _ => rfl]
  rw [slice_lanes hj]; elems [hr]
theorem s_pmullw (bs h) (H : hd bs = some h) (ok : (h.o66 && !h.f2 && !h.f3 && h.op == 0x0f#8 && bs.getD h.k 0#8 == 0xd5#8 && (h.rm bs (h.k + 1)).isReg && bs.length == h.k + 2) = true) :
    Executes bs [] (vI .pmullw [.v (reg4 h.r (regF bs (h.k + 1))) 128, .v (h.rm bs (h.k + 1)).n 128]) := by
  sse_open
  sse_run [o] using [binop_spec .PB_MulLow 16 _ c_mul16]
  rw [slice_lanes hj]; elems [hr]
  exact c_mulw ..
theorem s_punpcklqdq (bs h) (H : hd bs = some h) (ok : (h.o66 && !h.f2 && !h.f3 && h.op == 0x0f#8 && bs.getD h.k 0#8 == 0x6c#8 && (h.rm bs (h.k + 1)).isReg && bs.length == h.k + 2) = true) :
    Executes bs [] (vI .punpcklqdq [.v (reg4 h.r (regF bs (h.k + 1))) 128, .v (h.rm bs (h.k + 1)).n 128]) := by
  sse_open
  sse_run [o] using []
  rw [slice_unpack _ _ (.inl rfl) (.inl ⟨rfl, .inl rfl⟩) hj]
  split <;> elems [hr] <;> congr 1 <;> omega
theorem s_pshufd (bs h) (H : hd bs = some h) (ok : (h.o66 && !h.f2 && !h.f3 && h.op == 0x0f#8 && bs.getD h.k 0#8 == 0x70#8 && (h.rm bs (h.k + 1)).isReg && bs.length == h.k + 3) = true) :
    Executes bs [] (vI .pshufd [.v (reg4 h.r (regF bs (h.k + 1))) 128, .v (h.rm bs (h.k + 1)).n 128, .imm ((bs.getD (h.k + 2) 0#8).setWidth 64)]) := by
  sse_open
  sse_run [o] using []
  rw [slice_pshufd _ _ rfl hj]; elems [hr]
theorem s_pand (bs h) (H : hd bs = some h) (ok : (h.o66 && !h.f2 && !h.f3 && h.op == 0x0f#8 && bs.getD h.k 0#8 == 0xdb#8 && (h.rm bs (h.k + 1)).isReg && bs.length == h.k + 2) = true) :
    Executes bs [] (vI .pand [.v (reg4 h.r (regF bs (h.k + 1))) 128, .v (h.rm bs (h.k + 1)).n 128]) := by
  sse_open
  vec_sem [Vec.sse2] at h1; subst h1
  ours_simp
  sail_run [hc.long, p, o, md] using [sc, ar_and 32]
  post_plain
  refine Regs.setLow hr (by sail_inv) (reg4_lt32 ..) ?_ ?_ <;> simp (disch := omega) only [ar_slice_and, Vec.lane, ours, hr.z _ (reg4_lt32 ..), slice_wide]
theorem s_por (bs h) (H : hd bs = some h) (ok : (h.o66 && !h.f2 && !h.f3 && h.op == 0x0f#8 && bs.getD h.k 0#8 == 0xeb#8 && (h.rm bs (h.k + 1)).isReg && bs.length == h.k + 2) = true) :
    Executes bs [] (vI .por [.v (reg4 h.r (regF bs (h.k + 1))) 128, .v (h.rm bs (h.k + 1)).n 128]) := by
  sse_open
  vec_sem [Vec.sse2] at h1; subst h1
  ours_simp
  sail_run [hc.long, p, o, md] using [sc, ar_or 32]
  post_plain
  refine Regs.setLow hr (by sail_inv) (reg4_lt32 ..) ?_ ?_ <;> simp (disch := omega) only [ar_slice_or, Vec.lane, ours, hr.z _ (reg4_lt32 ..), slice_wide]
theorem s_movdqa (bs h) (H : hd bs = some h) (ok : (h.o66 && !h.f2 && !h.f3 && h.op == 0x0f#8 && bs.getD h.k 0#8 == 0x6f#8 && (h.rm bs (h.k + 1)).isReg && bs.length == h.k + 2) = true) :
    Executes bs [] (vI .movdqa [.v (reg4 h.r (regF bs (h.k + 1))) 128, .v (h.rm bs (h.k + 1)).n 128]) := by
  sse_open
  vec_sem [Vec.sseMove] at h1; subst h1
  ours_simp
  sail_run [hc.long, p, o, md] using [sc]
  post_plain
  refine Regs.setLow hr (by sail_inv) (reg4_lt32 ..) ?_ ?_ <;> simp (disch := omega) only [Vec.lane, ours, hr.z _ (reg4_lt32 ..), slice_wide]
theorem s_psrlw (bs h) (H : hd bs = some h) (ok : (h.o66 && !h.f2 && !h.f3 && h.op == 0x0f#8 && (bs.getD h.k 0#8 == 0x71#8 && regF bs (h.k + 1) == 2#3) && (h.rm bs (h.k + 1)).isReg && bs.length == h.k + 3) = true) :
    Executes bs [] (vI .psrlw [.v (h.rm bs (h.k + 1)).n 128, .imm ((bs.getD (h.k + 2) 0#8).setWidth 64)]) := by
  sse_open
  sse_run [o.1, o.2] using []
  sh_elems
theorem s_psllw (bs h) (H : hd bs = some h) (ok : (h.o66 && !h.f2 && !h.f3 && h.op == 0x0f#8 && (bs.getD h.k 0#8 == 0x71#8 && regF bs (h.k + 1) == 6#3) && (h.rm bs (h.k + 1)).isReg && bs.length == h.k + 3) = true) :
    Executes bs [] (vI .psllw [.v (h.rm bs (h.k + 1)).n 128, .imm ((bs.getD (h.k + 2) 0#8).setWidth 64)]) := by
  sse_open
  sse_run [o.1, o.2] using []
  sh_elems
theorem s_psrld (bs h) (H : hd bs = some h) (ok : (h.o66 && !h.f2 && !h.f3 && h.op == 0x0f#8 && (bs.getD h.k 0#8 == 0x72#8 && regF bs (h.k + 1) == 2#3) && (h.rm bs (h.k + 1)).isReg && bs.length == h.k + 3) = true) :
    Executes bs [] (vI .psrld [.v (h.rm bs (h.k + 1)).n 128, .imm ((bs.getD (h.k + 2) 0#8).setWidth 64)]) := by
  sse_open
  sse_run [o.1, o.2] using []
  sh_elems
theorem s_pslld (bs h) (H : hd bs = some h) (ok : (h.o66 && !h.f2 && !h.f3 && h.op == 0x0f#8 && (bs.getD h.k 0#8 == 0x72#8 && regF bs (h.k + 1) == 6#3) && (h.rm bs (h.k + 1)).isReg && bs.length == h.k + 3) = true) :
    Executes bs [] (vI .pslld [.v (h.rm bs (h.k + 1)).n 128, .imm ((bs.getD (h.k + 2) 0#8).setWidth 64)]) := by
  sse_open
  sse_run [o.1, o.2] using []
  sh_elems
theorem s_psrlq (bs h) (H : hd bs = some h) (ok : (h.o66 && !h.f2 && !h.f3 && h.op == 0x0f#8 && (bs.getD h.k 0#8 == 0x73#8 && regF bs (h.k + 1) == 2#3) && (h.rm bs (h.k + 1)).isReg && bs.length == h.k + 3) = true) :
    Executes bs [] (vI .psrlq [.v (h.rm bs (h.k + 1)).n 128, .imm ((bs.getD (h.k + 2) 0#8).setWidth 64)]) := by
  sse_open
  sse_run [o.1, o.2] using []
  sh_elems
theorem s_psllq (bs h) (H : hd bs = some h) (ok : (h.o66 && !h.f2 && !h.f3 && h.op == 0x0f#8 && (bs.getD h.k 0#8 == 0x73#8 && regF bs (h.k + 1) == 6#3) && (h.rm bs (h.k + 1)).isReg && bs.length == h.k + 3) = true) :
    Executes bs [] (vI .psllq [.v (h.rm bs (h.k + 1)).n 128, .imm ((bs.getD (h.k + 2) 0#8).setWidth 64)]) := by
  sse_open
  sse_run [o.1, o.2] using []
  sh_elems

end SailX86
