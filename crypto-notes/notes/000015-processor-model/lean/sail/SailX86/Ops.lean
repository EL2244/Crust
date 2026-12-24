import SailX86.Evex
/-! # Forms, and the tactics that open and close their proofs -/
noncomputable section
namespace SailX86
open Sail Sail.ConcurrencyInterfaceV1 _root_.X86 _root_.X86.Functions Register Isa Isa.Core Isa.X86 Isa.X86.Dec

variable {T : Setup}
theorem sem_sI : Instr.effect (sI m ops) = semS m ops := rfl
theorem sem_vI : Instr.effect (vI m ops k z) = semV m (vI m ops k z) := rfl

theorem reg5_lt (h a : BitVec 1) (l : BitVec 3) : h.toNat * 16 + reg4 a l < 32 := by have := h.isLt; have := reg4_lt a l; omega
macro_rules | `(tactic| sail_side) => `(tactic| exact reg5_lt _ _ _)
theorem reg4_nat : ∀ (h : BitVec 1) (l : BitVec 3), reg4 h l = h.toNat * 8 + l.toNat := by decide
@[sail_simp] theorem evex_reg {pfx : Prefixes} : evex_reg_idx mr pfx = pfx.evex_rr.toNat * 16 + reg4 pfx.rex_r (mr.extractLsb' 3 3) := by
  simp only [evex_reg_idx, reg4_nat, sail_simp, seval, BitVec.setWidth_eq]; omega
@[sail_simp] theorem evex_rm {pfx : Prefixes} : evex_rm_reg_idx mr pfx = pfx.rex_x.toNat * 16 + reg4 pfx.rex_b (mr.extractLsb' 0 3) := by
  simp only [evex_rm_reg_idx, reg4_nat, sail_simp, seval, BitVec.setWidth_eq]; omega
attribute [sail_simp] modrm_reg modrm_xreg default_prefixes get_mandatory_prefix vex_vl
@[ours] theorem addr_size {m : MemOp} : MemOp.addr { m with size := n } = m.addr := rfl
@[ours] theorem addr_bcast {m : MemOp} : MemOp.addr { m with bcast := n } = m.addr := rfl
attribute [ours] word_eq
macro_rules | `(tactic| sail_side) => `(tactic| with_reducible first | exact Can.first ‹Can _ _ _ _› _ (by omega) | exact Can.sub ‹Can _ _ _ _› _ _ (by omega))
macro_rules | `(tactic| sail_side) => `(tactic| (simp only [length_bytes]; with_reducible first | assumption | exact Can.first ‹Can _ _ _ _› _ (by omega) | exact Can.sub ‹Can _ _ _ _› _ _ (by omega)))

set_option hygiene false in
/-- Opens a goal Executes; hl : bs.length = .. -/
macro "open_exec" : tactic => `(tactic| (
  intro s μ sym h1 fi T σ P F A
  have hs := P.sys; have hr := P.regs; have hm := P.mem; have code := P.code; have p := P.pos; have rel := P.rel; have nx := P.next; have hc := hs.toCfg; have ht := hc.toTotal
  have k0 : Keeps σ σ := .refl
  have s0 : Same T σ σ := .refl
  have len := code.1.1
  have L : At sym (s.rip + BitVec.ofNat 64 bs.length) := ⟨⟩
  rw [hl] at L fi A ⊢))
set_option hygiene false in
/-- Splits hR : rmo .. = R into register (md) and memory (md, kf, nb) -/
macro "rm_cases" : tactic => `(tactic| (
  obtain ⟨isReg, n, m, fin⟩ := R
  cases isReg
  case' true => obtain ⟨md, rfl, rfl, nb⟩ := rmo_reg hR
  case' false => obtain ⟨md, kf, nb⟩ := rmo_mem hR
  all_goals dsimp only at hl L h1 fi A ⊢))
open Lean Meta in
dsimproc_decl semRed (semS _ _) := fun e => do return .done (← withDefault do whnfCore (← unfoldDefinition e))
open Lean Meta in
dsimproc_decl semRedV (semV _ _) := fun e => do return .done (← withDefault do whnfCore (← unfoldDefinition e))
syntax "x86_sem" " [" Lean.Parser.Tactic.simpLemma,* "]" (Lean.Parser.Tactic.location)? : tactic
macro_rules | `(tactic| x86_sem [$ls,*] $[$l:location]?) => `(tactic| (dsimp only [semRed] $[$l]?; simp only [binary, unary, Operand.width, Operand.read, assign, flagsOnly, oneMem, Operand.mem?, loadOf, setReg, okWidth, E.trunc,
  List.filter_cons, List.filter_nil, Option.isSome_none, Option.isSome_some, List.length_cons, List.length_nil, Option.bind_eq_bind, Option.bind_some, Option.some.injEq, Option.pure_def, Bool.not_true, sail_simp, seval, $ls,*] $[$l]?))

syntax "ours_simp" (" [" Lean.Parser.Tactic.simpLemma,* "]")? (Lean.Parser.Tactic.location)? : tactic
macro_rules
  | `(tactic| ours_simp $[$l:location]?) => `(tactic| ours_simp [eq_self] $[$l]?)
  | `(tactic| ours_simp [$ls,*] $[$l:location]?) => `(tactic| simp (disch := first | omega | exact reg4_lt _ _ | exact reg5_lt _ _ _) only [ours, out, touch, addrOf, loaded, List.map, List.map_append, List.cons_append, List.nil_append,
      List.append_nil, List.isEmpty_nil, List.isEmpty_cons, Bool.not_true, Bool.not_false, Bool.false_eq_true, if_true, if_false, $ls,*] $[$l]?)
set_option hygiene false in
/-- After μ is known: names the address a of the access to m (ha), with the permission c and the bound lt -/
macro "open_access" : tactic => `(tactic| (
  ours_simp at A
  ours_simp
  try (
    generalize ha : E.eval sym _ s.reg (fun _ => 0) (MemOp.addr m) = a at *
    have c : Can T _ a _ := A
    simp only [Bool.false_eq_true, if_false, if_true] at c
    have lt := (pa_lt (c.head (by omega))).2)))
/-- Runs through ModRM (hR) to the end -/
syntax "run_rm" " [" Lean.Parser.Tactic.simpLemma,* "]" (" using " "[" term,* "]")? : tactic
set_option hygiene false in
macro_rules
  | `(tactic| run_rm [$ls,*]) => `(tactic| run_rm [$ls,*] using [])
  | `(tactic| run_rm [$ls,*] using [$us,*]) => `(tactic| first
  | (have := kf
     sail_run [p, hc.long, md, $ls,*] until [modrm_rm, modrm_rm_evex]
     first
     | with_reducible show WP (modrm_rm _ _) _ _ _
       refine modrm_mem hR L (fun _ => 0) (by sail_inv) (by sail_inv) (by sail_inv) (by simp only [sail_simp, seval, p]) (by simp only [sail_simp, rel]) rfl rfl (by omega) fun mref bb dd sg hE => ?_
     | refine modrm_mem_evex hR L (fun _ => 0) (by sail_inv) (by sail_inv) (by sail_inv) (by simp only [sail_simp, seval, p]) (by simp only [sail_simp, rel]) rfl rfl (by omega) fun mref bb dd sg hE => ?_
     unfold behind
     try rw [ha] at hE
     simp only [sail_simp] at hE
     sail_run [hc.long, md, sg, hE, $ls,*] using [$us,*])
  | sail_run [p, hc.long, md, $ls,*] using [$us,*])
set_option hygiene false in
/-- Post without a store or a jump: the registers are left -/
macro "post_plain" : tactic => `(tactic| (
  intros; sail_closed
  refine ⟨by sail_inv, by sail_inv, by sail_inv, ?_, by sail_inv, fun _ _ => by simp only [sail_simp], by simp only [sail_simp, seval, nx, p, Option.getD_none, Option.getD_some], by post_log⟩))
theorem Post.stored {ws : List W} (P : Pre T s bs0 σ) (c : Can T (·.w) a n) (l : n ≤ 2 ^ 64) {σ' : St} (h' : σ'.mem = σ.mem) (e : bs = (List.range n).map (byteOf ws)) :
    MemRel T (s.mem.write a n ws) (store σ' T a bs) ∧ Frame T ⟨r, a, n, true, k⟩ σ (store σ' T a bs) :=
  ⟨MemRel.store (m := s.mem) (fun x y => h' ▸ P.mem x y) c l e, fun p h => (mem_store_other _ _ _ (by simpa [e] using h rfl)).trans (by rw [h'])⟩
theorem MemRel.of_mem (h : MemRel T m σ) (e : τ.mem = σ.mem) : MemRel T m τ := fun x y => e ▸ h x y
theorem Frame.of_mem (h : Frame T ev σ ρ) (e : τ.mem = ρ.mem) : Frame T ev σ τ := fun x y => e ▸ h x y
theorem Regs.store (h : Regs reg σ) : Regs reg (store σ T va bs) := by cases h; constructor <;> simp only [sail_simp] <;> assumption
theorem Regs.stored (h : Regs reg σ) : Regs reg (SailX86.store (SailX86.set σ __log v) T va bs) := (h.set (by decide +kernel)).store
theorem Code.store (h : Code T pc bs σ) (c : Can T (·.w) va ws.length) : Code T pc bs (store σ T va ws) := by
  refine ⟨⟨h.1.1, fun i b hb => ⟨(h.1.2 i b hb).1, (mem_store_other _ _ _ fun j hj e => ?_).trans (h.1.2 i b hb).2⟩⟩, (get_store ..).trans h.2⟩
  obtain ⟨x, hx, w⟩ := c j hj; obtain ⟨y, hy, x'⟩ := (h.1.2 i b hb).1
  have := pa_inj ⟨x, hx, w⟩ ⟨y, hy, x'⟩ e.symm
  rw [this, hy] at hx; cases hx; exact (T.wr _ _ hy w).2.1 x'
set_option hygiene false in
/-- Post after one store at a: the equation of the bytes (bytes_one, bytes_words) and then the registers are left -/
macro "post_store" : tactic => `(tactic| (
  intros; sail_closed
  refine ⟨by sail_inv, by sail_inv, by sail_inv, ?_, ?_, fun p h => ?_, by simp only [sail_simp, seval, nx, p, Option.getD_none, Option.getD_some], by post_log⟩
  rotate_right
  · (try simp only [mem_set, mem_setG, mem_setZ, mem_setK]); exact (mem_store_other _ _ _ (by simpa only [length_bytes, seval] using h rfl)).trans (by simp only [sail_simp])
  rotate_left
  unfold MemRel; (try simp only [mem_set, mem_setG, mem_setZ, mem_setK]); refine (Post.stored (r := 0) (k := []) P c (by omega) (by simp only [sail_simp]) ?_).1))
macro "val_simp" " [" ls:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic| simp [slice_zero, -List.getD_eq_getElem?_getD, $ls,*])
/-- the bytes of v are those of the words, if word i is slice i of v -/
theorem bytes_words {v : BitVec k} {ws : List W} (h : ∀ j < n, (ws.getD (j / 8) 0).extractLsb' (8 * (j % 8)) 8 = v.extractLsb' (8 * j) 8) : bytes n v = (List.range n).map (byteOf ws) :=
  List.map_congr_left fun j hj => by rw [byteOf_eq, h j (List.mem_range.1 hj)]
theorem bytes_one {v : BitVec k} {x : W} (hn : n ≤ 8) (h : x.setWidth (8 * n) = v.setWidth (8 * n)) : bytes n v = (List.range n).map (byteOf [x]) := bytes_words fun j hj => by
  rw [show j / 8 = 0 by omega, show j % 8 = j by omega, List.getD_cons_zero, ← slice_wide (m := 8 * n) x (by omega), h, slice_wide _ (by omega)]

end SailX86
