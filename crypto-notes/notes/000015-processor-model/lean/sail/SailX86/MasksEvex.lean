import SailX86.MasksVal
/-! # Comparisons into mask registers, absolute values by EVEX -/
noncomputable section
namespace SailX86
open Sail Sail.ConcurrencyInterfaceV1 _root_.X86 _root_.X86.Functions Register Isa Isa.Core Isa.X86 Isa.X86.Dec

variable {T : Setup}
set_option maxHeartbeats 2000000
set_option maxRecDepth 20000
attribute [local sail_simp] evex_kreg_dest evex_elem evex_elem_bw
def cmpOk (w : Bool) (op : Byte) (bs : List Byte) (h : EH) : Bool :=
  h.map == 3 && h.pp == 1#2 && h.w == w && h.z == 0#1 && h.op == op && h.bc == false && bs.length == (h.rm bs h.full).fin + 1 && evexOk [.avx512] h (bs.getD 5 0#8)
set_option hygiene false in
macro "evex_cmp " e:term:max u:term:max : tactic => `(tactic| (
  unfold cmpOk at ok
  evex_open
  obtain ⟨⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, hl⟩, ok⟩ := ok
  simp only [EH.rm, regF] at *
  generalize hR : rmo x b bs 5 _ = R at *
  open_exec
  have hd := ((bs.getD 5 0#8).extractLsb' 3 3).isLt
  rcases evex_ll ok with rfl | rfl | rfl <;> rm_cases <;> simp only [EH.full, seval, if_true, if_false, Bool.false_eq_true] at hR
  all_goals
    rw [sem_vI] at h1; dsimp only [semRedV] at h1; rw [cmpI_eq, pred3] at h1
    simp (disch := omega) only [vI, Vec.toK, Vec.same, Vec.load, Vec.memOf, EH.op2, EH.vl, hv, nb, List.tail_cons, List.all_cons, List.all_nil, reg5_lt, Option.map_some, Option.map_none, Option.some.injEq, sail_simp, seval] at h1
    subst h1
    open_access
    refine evex_spec H hs code p F ok ?_
    run_rm [$e:term]
    to_k
    refine $u _ ?_ ?_ <;> elems [hr]))
theorem eCmpud (bs h) (H : ehd bs = some h) (ok : cmpOk false 0x1e#8 bs h = true) :
    Executes bs [.avx512] (vI .vpcmpud [.k (regF bs 5).toNat, .v h.v h.vl, h.op2 (h.rm bs h.full) h.vl, .imm ((bs.getD (h.rm bs h.full).fin 0#8).setWidth 64)] h.aaa) := by
  evex_cmp (pcmpu_eq 32 (by decide)) (pred_u (.inr (.inr rfl)))
theorem eCmpd (bs h) (H : ehd bs = some h) (ok : cmpOk false 0x1f#8 bs h = true) :
    Executes bs [.avx512] (vI .vpcmpd [.k (regF bs 5).toNat, .v h.v h.vl, h.op2 (h.rm bs h.full) h.vl, .imm ((bs.getD (h.rm bs h.full).fin 0#8).setWidth 64)] h.aaa) := by
  evex_cmp (pcmps_eq 32 (by decide)) (pred_s (.inr (.inr rfl)))
theorem eCmpub (bs h) (H : ehd bs = some h) (ok : cmpOk false 0x3e#8 bs h = true) :
    Executes bs [.avx512] (vI .vpcmpub [.k (regF bs 5).toNat, .v h.v h.vl, h.op2 (h.rm bs h.full) h.vl, .imm ((bs.getD (h.rm bs h.full).fin 0#8).setWidth 64)] h.aaa) := by
  evex_cmp (pcmpu_eq 8 (by decide)) (pred_u (.inl rfl))
theorem eCmpuw (bs h) (H : ehd bs = some h) (ok : cmpOk true 0x3e#8 bs h = true) :
    Executes bs [.avx512] (vI .vpcmpuw [.k (regF bs 5).toNat, .v h.v h.vl, h.op2 (h.rm bs h.full) h.vl, .imm ((bs.getD (h.rm bs h.full).fin 0#8).setWidth 64)] h.aaa) := by
  evex_cmp (pcmpu_eq 16 (by decide)) (pred_u (.inr (.inl rfl)))
theorem eCmpb (bs h) (H : ehd bs = some h) (ok : cmpOk false 0x3f#8 bs h = true) :
    Executes bs [.avx512] (vI .vpcmpb [.k (regF bs 5).toNat, .v h.v h.vl, h.op2 (h.rm bs h.full) h.vl, .imm ((bs.getD (h.rm bs h.full).fin 0#8).setWidth 64)] h.aaa) := by
  evex_cmp (pcmps_eq 8 (by decide)) (pred_s (.inl rfl))

end SailX86
