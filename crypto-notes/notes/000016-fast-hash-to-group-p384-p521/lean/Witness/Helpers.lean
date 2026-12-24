import NistP.Word.HelpersC
import Isa.Run
import Isa.X86.Parse
/-! # The helpers in assembly

The plain C forms of the helpers in code/c/field/helpers.h have the meanings that the reader builds in (note 000002,
`NistP.Word.HelpersC`). Here the instructions of the forms for x86-64, written by hand, run in the model of the processor for
all registers that a compiler may choose, and the chains for gcc on AArch64, which keep the carry in the flag, are compared
with their links. That the constraints of the `asm` statements put the operands in place is left to the eye. -/
namespace HashToGroup.Helpers
open Isa Isa.Core Isa.X86 Isa.X86.Vec NistP.Word.C

/-! ## Products, shifts and loads on x86-64 -/

#guard (parseInstrATT "mulq %rcx").toOption == some { mn := .s .mul, ops := [.r 1 64] }
#guard (parseInstrATT "adc 8(%rsp), %rcx").toOption == some { mn := .s .adc, ops := [.r 1 64, .mem { base := some 4, disp := 8, size := 8 }] }
#guard (parseInstrATT "shldq $6, %rcx, %r8").toOption == some { mn := .s .shld, ops := [.r 8 64, .r 1 64, .imm 6] }
#guard (parseInstrATT "movq 24(,%rsi,1), %rax").toOption ==
  some { mn := .s .mov, ops := [.r 0 64, .mem { index := some (6, 1), disp := 24, size := 8 }] }
#guard (parseInstrATT "movq (%rsi,%rcx,8), %rax").toOption ==
  some { mn := .s .mov, ops := [.r 0 64, .mem { base := some 6, index := some (1, 8), size := 8 }] }

/-- An operand under the constraint `rm`, and the word that it holds. -/
inductive Holds (env : Env) (nx : W) (s : State) : Operand → W → Prop
  | reg {n} : n < 16 → Holds env nx s (.r n 64) (s.reg n)
  | mem {m} : m.size = 8 → Holds env nx s (.mem m) (s.mem.word (m.addr.eval env.sym nx s.reg fun _ => 0) 8 0)
  | imm {v} : Holds env nx s (.imm v) v

variable {env : Env} {u : Loc → W} {s s' : State} {e : Event} {nx b : W} {o : Operand}

/-- A step that reads the operand and no other memory. -/
theorem Holds.reads (ho : Holds env nx s o b) : ∃ v, o.read 64 = some v ∧
    ∀ μ : Micro, μ.acc = loadOf [o] → μ.step env.sym nx u s = some (s', e) → s'.mem = s.mem ∧ ∃ ld, v.eval env.sym nx s.reg ld = b ∧
      s'.reg = setAll s.reg (μ.sets.map (fun p => (p.1, p.2.eval env.sym nx s.reg ld)) ++ μ.undef.map fun l => (l, u l)) ∧
      e.leaks = μ.leaks.map (·.eval env.sym nx s.reg ld) := by
  cases ho with
  | reg k =>
    refine ⟨_, by simp only [Operand.read, bne_self_eq_false, k]; rfl, fun μ a h => ?_⟩
    simp only [Micro.step, a, loadOf] at h
    split at h <;> cases h
    exact ⟨rfl, _, rfl, rfl, rfl⟩
  | mem k =>
    refine ⟨_, by simp only [Operand.read, k]; rfl, fun μ a h => ?_⟩
    simp only [Micro.step, a, loadOf, k, ite_true, List.isEmpty_nil] at h
    split at h <;> cases h
    exact ⟨rfl, _, rfl, rfl, rfl⟩
  | imm =>
    refine ⟨_, rfl, fun μ a h => ?_⟩
    simp only [Micro.step, a, loadOf] at h
    split at h <;> cases h
    exact ⟨rfl, _, BitVec.eq_of_toNat_eq (by simp [E.c, E.eval, Src.eval, W.ext]; exact b.isLt), rfl, rfl⟩

theorem after {i μ} (c : env.code s.rip = some (i, nx)) (h : step env u s = some (s', e)) (m : i.effect = some μ) :
    Micro.step { μ with leaks := μ.leaks ++ i.shown μ } env.sym nx u s = some (s', e) := by simpa only [step, c, sem, m, Option.map_some] using h

/-- Memory and the other general registers stay. -/
def Else (s s' : State) (written : List Nat) : Prop := s'.mem = s.mem ∧ ∀ l, l < 16 → l ∉ written → s'.reg l = s.reg l

theorem not_flag {l : Nat} (a : l < 16) : l ≠ 16 ∧ l ≠ 17 ∧ l ≠ 18 ∧ l ≠ 19 ∧ 16 ≠ l := by omega

macro "others" a:ident z:ident : tactic => `(tactic| (
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or, rax, rdx] at $z:ident
  simp [setAll, addFlags, subFlags, zs, rax, rdx, Loc.cf, Loc.of, Loc.zf, Loc.sf, not_flag $a, $z:ident]))

/-- `mulw` by `mul`: one factor and the low word in rax, the high word in rdx. -/
theorem mul_asm (c : env.code s.rip = some ({ mn := .s .mul, ops := [o] }, nx)) (ho : Holds env nx s o b)
    (w : o.width = some 64) (h : step env u s = some (s', e)) :
    pair (s'.reg rax) (s'.reg rdx) = zext (s.reg rax) * zext b ∧ Else s s' [rax, rdx] := by
  obtain ⟨v, r, k⟩ := ho.reads (u := u) (s' := s') (e := e)
  obtain ⟨m, ld, rfl, q, -⟩ := k _ rfl (after c h (by show (o.width >>= _) = _; rw [w]; show (o.read 64 >>= _) = _; rw [r]; rfl))
  rw [mulw_ok]
  exact ⟨by rw [q]; rfl, m, fun l a z => by rw [q]; others a z⟩

theorem Holds.one (ho : Holds env nx s o b) (d : Nat) : oneMem [.r d 64, o] = true := by cases ho <;> rfl

/-- An operation on a register and an operand. -/
theorem binary_asm {d : Nat} {mn f} (c : env.code s.rip = some ({ mn := .s mn, ops := [.r d 64, o] }, nx)) (ho : Holds env nx s o b)
    (r : d < 16) (m : Instr.effect { mn := .s mn, ops := [.r d 64, o] } = binary (.r d 64) o true f) (h : step env u s = some (s', e)) :
    ∃ ld v, E.eval env.sym nx s.reg ld v = b ∧ s'.mem = s.mem ∧ s'.reg = setAll s.reg
      (((d, (f 64 (.reg d) v).1) :: (f 64 (.reg d) v).2).map fun p => (p.1, p.2.eval env.sym nx s.reg ld)) := by
  obtain ⟨v, a, k⟩ := ho.reads (u := u) (s' := s') (e := e)
  obtain ⟨y, ld, t, q, -⟩ := k _ rfl (after (μ := { acc := loadOf [o], sets := (d, (f 64 (.reg d) v).1) :: (f 64 (.reg d) v).2 }) c h (by
    rw [m, binary, show (Operand.r d 64).width = some 64 by simp [Operand.width, okWidth, r]]
    show ((Operand.r d 64).read 64 >>= _) = _
    rw [show (Operand.r d 64).read 64 = some (.reg d) by simp [Operand.read, r, E.trunc]]
    show (o.read 64 >>= _) = _
    rw [a]
    simp [assign, ho.one, setReg, show ¬ 16 ≤ d by omega, E.trunc]))
  exact ⟨ld, v, t, y, by rw [q, List.map_nil, List.append_nil]⟩

/-- What an addition leaves: the word, the carry flag, and all else. -/
def Leaves (s s' : State) (d : Nat) (x c : W) : Prop := s'.reg d = x ∧ s'.reg Loc.cf = c ∧ Else s s' [d]

macro "leaves" c:ident ho:ident r:ident h:ident : tactic => `(tactic| (
  obtain ⟨ld, v, t, m, q⟩ := binary_asm $c $ho $r rfl $h
  subst t
  refine ⟨?_, ?_, m, fun l a z => by rw [q]; others a z⟩ <;> rw [q] <;>
    simp only [List.map, setAll, addFlags, subFlags, zs, Loc.cf, Loc.of, Loc.zf, Loc.sf, not_flag $r, Nat.reduceEqDiff, ite_false, ite_true] <;> rfl))

section
variable {d : Nat} (ho : Holds env nx s o b) (r : d < 16) (h : step env u s = some (s', e))
include ho r h

theorem add_asm (c : env.code s.rip = some ({ mn := .s .add, ops := [.r d 64, o] }, nx)) :
    Leaves s s' d (Op.eval .add (s.reg d) b 0) (Op.eval (.carry 64) (s.reg d) b 0) := by leaves c ho r h
theorem adc_asm (c : env.code s.rip = some ({ mn := .s .adc, ops := [.r d 64, o] }, nx)) :
    Leaves s s' d (Op.eval .adc (s.reg d) b (s.reg Loc.cf)) (Op.eval (.carry 64) (s.reg d) b (s.reg Loc.cf)) := by leaves c ho r h
end

section
variable {lo hi : Nat} {s₁ s₂ s₃ : State} {e₁ e₂ e₃ : Event} {u₁ u₂ : Loc → W} {n₁ n₂ t₀ t₁ : W} {o₁ : Operand}

/-- An addition of 128 bits: the second operand is read after the low word has been written. -/
theorem add128_asm (c : env.code s.rip = some ({ mn := .s .add, ops := [.r lo 64, o] }, nx))
    (c₁ : env.code s₁.rip = some ({ mn := .s .adc, ops := [.r hi 64, o₁] }, n₁)) (a : Holds env nx s o t₀) (a₁ : Holds env n₁ s₁ o₁ t₁)
    (r : lo < 16 ∧ hi < 16 ∧ lo ≠ hi) (h : step env u s = some (s₁, e₁)) (h₁ : step env u₁ s₁ = some (s₂, e₂)) :
    pair (s₂.reg lo) (s₂.reg hi) = pair (s.reg lo) (s.reg hi) + pair t₀ t₁ ∧ s₂.mem = s.mem := by
  obtain ⟨p, k, m, z⟩ := add_asm a r.1 h c
  obtain ⟨q, -, m₁, z₁⟩ := adc_asm a₁ r.2.1 h₁ c₁
  rw [add128_ok, q, z₁ lo r.1 (by simp [r.2.2]), p, k, z hi r.2.1 (by simp [Ne.symm r.2.2])]
  exact ⟨rfl, m₁.trans m⟩

/-- The end of `mac`: a product in two further registers is added. -/
theorem add_product {p q : Nat} {x : U128} (m : pair (s₁.reg p) (s₁.reg q) = x ∧ Else s s₁ [p, q])
    (c₁ : env.code s₁.rip = some ({ mn := .s .add, ops := [.r lo 64, .r p 64] }, n₁))
    (c₂ : env.code s₂.rip = some ({ mn := .s .adc, ops := [.r hi 64, .r q 64] }, n₂))
    (r : [lo, hi, p, q].Nodup ∧ ∀ l ∈ [lo, hi, p, q], l < 16) (h₁ : step env u₁ s₁ = some (s₂, e₂)) (h₂ : step env u₂ s₂ = some (s₃, e₃)) :
    pair (s₃.reg lo) (s₃.reg hi) = pair (s.reg lo) (s.reg hi) + x ∧ s₃.mem = s.mem := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, forall_eq_or_imp, forall_eq] at r
  obtain ⟨y, z⟩ := add128_asm c₁ c₂ (.reg r.2.2.2.1) (.reg r.2.2.2.2) ⟨r.2.1, r.2.2.1, r.1.1.1⟩ h₁ h₂
  rw [y, (add_asm (.reg r.2.2.2.1) r.2.1 h₁ c₁).2.2.2 q r.2.2.2.2 (by simp; omega), m.1,
    m.2.2 lo r.2.1 (by simp; omega), m.2.2 hi r.2.2.1 (by simp; omega)]
  exact ⟨rfl, z.trans m.2.1⟩

/-- `mac` by `mul`, `add`, `adc`. -/
theorem mac_mul_asm (c : env.code s.rip = some ({ mn := .s .mul, ops := [o] }, nx))
    (c₁ : env.code s₁.rip = some ({ mn := .s .add, ops := [.r lo 64, .r rax 64] }, n₁))
    (c₂ : env.code s₂.rip = some ({ mn := .s .adc, ops := [.r hi 64, .r rdx 64] }, n₂)) (ho : Holds env nx s o b) (w : o.width = some 64)
    (r : [lo, hi, rax, rdx].Nodup ∧ ∀ l ∈ [lo, hi, rax, rdx], l < 16)
    (h : step env u s = some (s₁, e₁)) (h₁ : step env u₁ s₁ = some (s₂, e₂)) (h₂ : step env u₂ s₂ = some (s₃, e₃)) :
    pair (s₃.reg lo) (s₃.reg hi) = pair (s.reg lo) (s.reg hi) + zext (s.reg rax) * zext b ∧ s₃.mem = s.mem :=
  add_product (mul_asm c ho w h) c₁ c₂ r h₁ h₂

/-- `shrd` by `shld` with the count `64 - n`. -/
theorem shrd_asm {n : Nat} (c : env.code s.rip = some ({ mn := .s .shld, ops := [.r hi 64, .r lo 64, .imm (.ofNat 64 (64 - n))] }, nx))
    (r : lo < 16 ∧ hi < 16) (k : 0 < n ∧ n < 64) (h : step env u s = some (s', e)) :
    s'.reg hi = s.reg lo >>> n ||| s.reg hi <<< (64 - n) ∧ s'.mem = s.mem := by
  have z : (BitVec.ofNat 64 (64 - n)).toNat % 64 = 64 - n := by rw [BitVec.toNat_ofNat]; omega
  simp only [step, c, sem] at h
  rw [show Instr.effect _ = doubleShift true (.r hi 64) (.r lo 64) (.ofNat 64 (64 - n)) from rfl, doubleShift] at h
  simp only [Operand.width, okWidth, Operand.read, Operand.mem?, r.1, r.2, z, Option.bind_eq_bind, Option.bind_some, decide_true,
    beq_self_eq_true, Bool.true_or, Bool.true_and, ite_true, bne_self_eq_false, Bool.false_eq_true, ite_false] at h
  simp [show ¬ 64 - n = 0 by omega, assign, oneMem, Operand.mem?, loadOf, Micro.step, setReg, show ¬ 16 ≤ hi by omega, E.trunc] at h
  obtain ⟨rfl, -⟩ := h
  refine ⟨?_, rfl⟩
  have a : (64 - n) % 2 ^ 64 = 64 - n := by omega
  have b : (64 - (64 - n)) % 2 ^ 64 = n := by omega
  have := not_flag r.2
  simp only [setAll, zs, List.map, Loc.cf, Loc.of, Loc.zf, Loc.sf, this, ite_false, ite_true, E.or, E.shl, E.shr, E.op2, E.nat, E.reg, E.eval,
    Src.eval, Op.eval, BitVec.toNat_ofNat, a, b, k.2, show 64 - n < 64 by omega, List.cons_append, List.nil_append]
  exact BitVec.or_comm ..

end

theorem load_asm {x : Nat} {m : MemOp} (c : env.code s.rip = some ({ mn := .s .mov, ops := [.r x 64, .mem m] }, nx))
    (r : x < 16) (k : m.size = 8) (i : m.index.isNone = false) (h : step env u s = some (s', e)) :
    s'.reg x = s.mem.word (m.addr.eval env.sym nx s.reg fun _ => 0) 8 0 ∧ s'.mem = s.mem ∧ e.leaks = [] := by
  obtain ⟨v, a, z⟩ := (Holds.mem (env := env) (nx := nx) (s := s) k).reads (u := u) (s' := s') (e := e)
  obtain ⟨y, ld, t, q, l⟩ := z _ rfl (after (μ := { acc := loadOf [.mem m], sets := [(x, v)] }) c h (by
    show ((Operand.r x 64).width >>= fun w => (Operand.mem m).read w >>= _) = _
    rw [show (Operand.r x 64).width = some 64 by simp [Operand.width, okWidth, r]]
    show ((Operand.mem m).read 64 >>= _) = _
    rw [a]
    show some _ = _
    simp [setReg, show ¬ 16 ≤ x by omega, E.trunc]))
  rw [q, ← t]
  refine ⟨by simp [setAll], y, l.trans ?_⟩
  rw [show Instr.shown _ _ = Shows.reload { mn := .s .mov, ops := [.r x 64, .mem m] } from List.append_nil _]
  simp [Shows.reload, Instr.plainLoad, i]

/-- `ld` at a constant index: the word at `a + d`, which the model of leakage doesn't show. -/
theorem ld_asm {x a : Nat} {d : W}
    (c : env.code s.rip = some ({ mn := .s .mov, ops := [.r x 64, .mem { index := some (a, 1), disp := d, size := 8 }] }, nx))
    (r : x < 16) (h : step env u s = some (s', e)) :
    s'.reg x = s.mem.word (s.reg a + d) 8 0 ∧ s'.mem = s.mem ∧ e.leaks = [] := by
  have := load_asm c r rfl rfl h
  simpa only [MemOp.addr, Bool.false_eq_true, ite_false, E.add, E.op2, E.reg, E.c, E.eval, Src.eval, Op.eval] using this

/-- `ld` at an index in a register: the word at `a + 8 i`. -/
theorem ld_index_asm {x a i : Nat}
    (c : env.code s.rip = some ({ mn := .s .mov, ops := [.r x 64, .mem { base := some a, index := some (i, 8), size := 8 }] }, nx))
    (r : x < 16) (h : step env u s = some (s', e)) :
    s'.reg x = s.mem.word (s.reg a + 8 * s.reg i) 8 0 ∧ s'.mem = s.mem ∧ e.leaks = [] := by
  rw [show s.reg a + 8 * s.reg i = s.reg i * 8 + (s.reg a + 0) by rw [BitVec.add_comm, BitVec.mul_comm]; simp]
  have := load_asm c r rfl rfl h
  simp only [MemOp.addr, Bool.false_eq_true, ite_false, E.add, E.op2, E.reg, E.c, E.nat, E.eval, Src.eval, Op.eval] at this
  exact this

/-! ## Addresses in vector registers -/

#guard (parseInstrATT "movq %rsi, %xmm3").toOption == some { mn := .v .movq, ops := [.v 3 128, .r 6 64] }
#guard (parseInstrATT "vmovq %xmm3, %rsi").toOption == some { mn := .v .vmovq, ops := [.r 6 64, .v 3 128] }
#guard (parseInstrATT "lea 8(%rsp), %rsi").toOption == some { mn := .s .lea, ops := [.r 6 64, .mem { base := some 4, disp := 8 }] }

#guard (parseInstrATT "movq %xmm3, %rsi").toOption == some { mn := .v .movq, ops := [.r 6 64, .v 3 128] }
#guard (parseInstrATT "vmovq %rsi, %xmm3").toOption == some { mn := .v .vmovq, ops := [.v 3 128, .r 6 64] }

/-- Memory and all other registers, flags and lanes of the model stay. -/
def Only (s s' : State) (written : List Loc) : Prop := s'.mem = s.mem ∧ ∀ l, l ∉ written → s'.reg l = s.reg l

variable {p x : Nat} {m : VMn}

theorem movq_sem {o} (k : m = .movq ∨ m = .vmovq := by decide) : Instr.effect { mn := .v m, ops := o } = movScalar { mn := .v m, ops := o } 64 (m == .movq) := by
  rcases k with rfl | rfl <;> rfl

/-- `hold`: the word goes into the first lane. -/
theorem hold_asm (k : m = .movq ∨ m = .vmovq) (c : env.code s.rip = some ({ mn := .v m, ops := [.v x 128, .r p 64] }, nx))
    (r : p < 16) (h : step env u s = some (s', e)) : s'.reg (Loc.v x 0) = s.reg p ∧ Only s s' ((List.range 8).map (Loc.v x)) := by
  rcases k with rfl | rfl <;>
    (simp only [step, c, sem] at h
     rw [movq_sem] at h
     simp only [movScalar, scalar, r] at h
     simp [load, memOf, Micro.step, setLanes, List.range, List.range.loop, E.trunc] at h
     obtain ⟨rfl, -⟩ := h
     refine ⟨by simp [setAll, Loc.v, E.reg, E.eval, Src.eval], rfl, fun l z => ?_⟩
     simp only [List.range, List.range.loop, List.map, List.mem_cons, List.not_mem_nil, or_false, not_or] at z
     simp [setAll, z])

/-- `take`: it comes back. -/
theorem take_asm (k : m = .movq ∨ m = .vmovq) (c : env.code s.rip = some ({ mn := .v m, ops := [.r p 64, .v x 128] }, nx))
    (h : step env u s = some (s', e)) : s'.reg p = s.reg (Loc.v x 0) ∧ Only s s' [p] := by
  rcases k with rfl | rfl <;>
    (simp only [step, c, sem] at h
     rw [movq_sem] at h
     simp only [movScalar] at h
     simp [Micro.step, E.trunc] at h
     obtain ⟨rfl, -⟩ := h
     exact ⟨by simp [setAll, E.reg, E.eval, Src.eval], rfl, fun l z => by simp at z; simp [setAll, z]⟩)

/-- `here`: the address of the operand; nothing is read. -/
theorem here_asm {a : MemOp} (c : env.code s.rip = some ({ mn := .s .lea, ops := [.r p 64, .mem a] }, nx)) (r : p < 16)
    (h : step env u s = some (s', e)) : s'.reg p = a.addr.eval env.sym nx s.reg (fun _ => 0) ∧ Only s s' [p] ∧ e.size = 0 := by
  simp only [step, c, sem] at h
  rw [show Instr.effect _ = assign (.r p 64) false [] a.addr from rfl] at h
  simp [assign, oneMem, Operand.mem?, loadOf, Micro.step, setReg, show ¬ 16 ≤ p by omega, E.trunc] at h
  obtain ⟨rfl, rfl⟩ := h
  exact ⟨by simp [setAll], ⟨rfl, fun l z => by simp at z; simp [setAll, z]⟩, rfl⟩

/-! ## Chains on AArch64 -/

/-- The links as the reader reads them: the words and the last carry. -/
def links (o p : Op) : W → List (W × W) → List W × W
  | c, [] => ([], c)
  | c, (a, b) :: r => let t := links o p (Op.eval p a b c) r; (Op.eval o a b c :: t.1, t.2)

/-- `adcs` for each link, or `sbcs` with `f = ~~~`, from the flag C on. -/
def flagged (f : W → W) : Bool → List (W × W) → List W × Bool
  | c, [] => ([], c)
  | c, (a, b) :: r => let s := addWithCarry a (f b) c; let t := flagged f s.2 r; (s.1 :: t.1, t.2)

theorem flag_in (c : Bool) : (addWithCarry ((W.ofBool c).setWidth 32) (~~~1) true).2 = c ∧
    (addWithCarry 0 (~~~(W.ofBool c).setWidth 32) true).2 = !c ∧ W.ofBool c ≤ 1 := by cases c <;> decide

theorem adcs_ok : ∀ (l : List (W × W)) (c : Bool),
    links .adc (.carry 64) (W.ofBool c) l = ((flagged id c l).1, W.ofBool (flagged id c l).2)
  | [], _ => rfl
  | (a, b) :: r, c => by
    have h := (arm_ok a b (W.ofBool c) (flag_in c).2.2).1
    simp only [(flag_in c).1] at h
    simp only [links, flagged, id, ← h.1, ← h.2, adcs_ok r]

theorem sbcs_ok : ∀ (l : List (W × W)) (c : Bool),
    links .sbb (.borrow 64) (W.ofBool c) l = ((flagged (~~~ ·) (!c) l).1, W.ofBool (!(flagged (~~~ ·) (!c) l).2))
  | [], c => by simp [links, flagged]
  | (a, b) :: r, c => by
    have h := (arm_ok a b (W.ofBool c) (flag_in c).2.2).2
    simp only [(flag_in c).2.1] at h
    simp only [links, flagged, ← h.1, ← h.2, sbcs_ok r, Bool.not_not]

/-- The chains for a carry that is 0 or 1: `cmp wc, 1` and `adcs`, the result by the condition `cs`; `cmp wzr, wc` and `sbcs`, the result by `cc`.
Where the carry is the register `wzr`, the first link is `adds` (the flag taken as 0) or `subs` (taken as 1). -/
theorem chains_ok (l : List (W × W)) (c : W) (h : c ≤ 1) :
    (let r := flagged id (addWithCarry (c.setWidth 32) (~~~1) true).2 l; links .adc (.carry 64) c l = (r.1, W.ofBool r.2)) ∧
    (let r := flagged (~~~ ·) (addWithCarry 0 (~~~c.setWidth 32) true).2 l; links .sbb (.borrow 64) c l = (r.1, W.ofBool (!r.2))) ∧
    (let r := flagged id false l; links .adc (.carry 64) 0 l = (r.1, W.ofBool r.2)) ∧
    (let r := flagged (~~~ ·) true l; links .sbb (.borrow 64) 0 l = (r.1, W.ofBool (!r.2))) := by
  obtain ⟨b, rfl⟩ : ∃ b, c = W.ofBool b := by
    rcases (by bv_omega : c = 0 ∨ c = 1) with rfl | rfl
    · exact ⟨false, rfl⟩
    · exact ⟨true, rfl⟩
  simp only [(flag_in b).1, (flag_in b).2.1]
  exact ⟨adcs_ok l b, sbcs_ok l b, adcs_ok l false, sbcs_ok l false⟩

end HashToGroup.Helpers
