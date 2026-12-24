import SailX86.KBase
/-! # nop, endbr64, prefetches, lfence -/
noncomputable section
namespace SailX86
open Sail Sail.ConcurrencyInterfaceV1 _root_.X86 _root_.X86.Functions Register Isa Isa.Core Isa.X86 Isa.X86.Dec

variable {T : Setup}
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000
set_option hygiene false in
/-- an instruction that only passes its ModRM -/
macro "k_pass" " [" ls:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic| (
  ours_simp
  sail_run [hc.long, p, $ls,*] using [sc] until [modrm_rm]
  run_rm []
  post_plain
  sail_inv))
theorem nop90 (bs h) (H : hd bs = some h) (ok : (!h.f2 && !h.f3 && h.op == 0x90#8 && h.b == 0#1 && bs.length == h.k) = true) : Executes bs [] (sI .nop []) := by
  k_hd
  obtain ⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, hl⟩ := ok
  k_open
  cases h1
  ours_simp
  sail_run [hc.long, p] using [sc]
  post_plain
  sail_inv
/-- 0f 1f, and 0f 1e (endbr64) -/
theorem nopRm (bs h) (H : hd bs = some h) (ok : (h.op == 0x0f#8 && (bs.getD h.k 0#8 == 0x1f#8 || bs.getD h.k 0#8 == 0x1e#8 && bs.getD (h.k + 1) 0#8 == 0xfa#8) && bs.length == (h.rm bs (h.k + 1)).fin) = true) :
    Executes bs [] (sI .nop []) := by
  k_hd
  obtain ⟨⟨rfl, o⟩, hl⟩ := ok
  generalize hR : rmo x b bs (k + 1) 1 = R at *
  k_open
  rcases o with o | ⟨o, -⟩ <;> rm_cases <;> cases h1 <;> k_pass [o]
def csHd (bs : List Byte) : Option Nat :=
  if bs = [0x66#8, 0x2e#8, 0x0f#8, 0x1f#8, 0x84#8, 0#8, 0#8, 0#8, 0#8, 0#8] ∨ bs = [0x66#8, 0x66#8, 0x2e#8, 0x0f#8, 0x1f#8, 0x84#8, 0#8, 0#8, 0#8, 0#8, 0#8] then some 0 else none
theorem nopCs (bs h) (H : csHd bs = some h) (ok : true = true) : Executes bs [] (sI .nop []) := by
  unfold csHd at H; split at H <;> cases H
  rename_i e
  have hl : bs.length = bs.length := rfl
  intro s μ sym h1 fi T σ P F A
  have hs := P.sys; have hr := P.regs; have hm := P.mem; have code := P.code; have p := P.pos; have nx := P.next; have hc := hs.toCfg; have ht := hc.toTotal
  have k0 : Keeps σ σ := .refl
  have s0 : Same T σ σ := .refl
  cases h1
  rcases e with rfl | rfl
  all_goals
    ours_simp [List.length_cons, List.length_nil]
    unfold decode_execute
    sail_run [hc.long, p, List.length_cons, List.length_nil, base_default_seg] until [modrm_rm]
    unfold modrm_rm
    sail_run [hc.long, p, List.length_cons, List.length_nil, base_default_seg]
    post_plain
    sail_inv
theorem prefetchForm (bs h) (H : hd bs = some h) (ok : (h.plain && h.op == 0x0f#8 && (bs.getD h.k 0#8 == 0x18#8 && regF bs (h.k + 1) == 2#3 || bs.getD h.k 0#8 == 0x0d#8 && regF bs (h.k + 1) == 1#3) &&
      !(h.rm bs (h.k + 1)).isReg && bs.length == (h.rm bs (h.k + 1)).fin) = true) :
    Executes bs [] (vI (if bs.getD h.k 0#8 = 0x18#8 then .prefetcht1 else .prefetchw) [.mem (h.rm bs (h.k + 1)).m]) := by
  k_hd
  obtain ⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, o⟩, hm'⟩, hl⟩ := ok
  generalize hR : rmo x b bs (k + 1) 1 = R at *
  k_open
  rm_cases <;> cases hm'
  rcases o with ⟨o, -⟩ | ⟨o, -⟩ <;> simp only [o, seval, if_true, if_false] at h1 <;> cases h1 <;> k_pass [o]
theorem lfenceForm (bs h) (H : hd bs = some h) (ok : (h.plain && h.op == 0x0f#8 && bs.getD h.k 0#8 == 0xae#8 && bs.getD (h.k + 1) 0#8 == 0xe8#8 && bs.length == h.k + 2) = true) :
    Executes bs [] (sI .lfence []) := by
  k_hd
  obtain ⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, o⟩, o'⟩, hl⟩ := ok
  k_open
  cases h1
  ours_simp
  sail_run! [hc.long, p, o, o'] using [sc] <;> post_plain <;> sail_inv

end SailX86
