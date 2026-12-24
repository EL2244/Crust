import Spec.SymbolAsm
import Mathlib.Tactic

/-!
# The steps in assembly compute `Symbol.step`
-/
namespace Symbol.Asm
open Isa Isa.Core Isa.X86

/-- An instruction that only sets registers. -/
abbrev plain (undef : List Loc) (sets : List (Loc × E)) : Micro := { sets, undef }

/-- An instruction that shows no word to its observer. -/
theorem silent {i : Instr} {μ : Micro} (h : i.effect = some μ) (k : i.shown μ = [] := by rfl) : sem i = some μ := by
  simp only [sem, h, k, Option.map_some, List.append_nil]

theorem Apart.eq_iff {ρ : Name → Nat} {names : List Name} {k : Nat} (h : Apart ρ names k) {x y : Name}
    (hx : x ∈ names) (hy : y ∈ names) : ρ x = ρ y ↔ x = y :=
  ⟨List.inj_on_of_nodup_map h.1 hx hy, fun e => e ▸ rfl⟩

theorem Runs.nil {env : Env} {s : State} {b : W} {Q : (Loc → W) → Prop} (h : At env [] s.rip b) (q : Q s.reg) :
    Runs env [] s b Q := fun _ => ⟨s, [], rfl, h, rfl, q, rfl⟩

theorem Runs.cons {env : Env} {i : Instr} {l : List Instr} {r : Loc → W} {m : Mem} {a b : W}
    {Q : (Loc → W) → Prop} (S : List (Loc × E)) (U : List Loc) (hs : sem i = some (plain U S))
    (h : At env (i :: l) a b)
    (next : ∀ nx (u : Loc → W), At env l nx b → Runs env l
      ⟨setAll r (S.map (fun p => (p.1, p.2.eval env.sym nx r fun _ => 0)) ++ U.map fun x => (x, u x)), m, nx⟩ b Q) :
    Runs env (i :: l) ⟨r, m, a⟩ b Q := by
  intro u
  obtain ⟨nx, hc, hl⟩ := h
  obtain ⟨s', ev, h1, h2, h3, h4, h5⟩ := next nx (u 0) hl fun t => u (t + 1)
  refine ⟨s', ⟨a, 0, 0, false, []⟩ :: ev, ?_, h2, h3, h4, ?_⟩
  · simp only [List.length_cons, run, Core.step, hc, hs, Micro.step]
    simp only [List.map_nil, List.all_nil, Bool.and_self, ite_true, h1]
  · simp only [List.length_cons, places, hc, h5, Option.map_some, Option.getD_some, List.map_cons]

/-! ## Words -/

theorem ext_zero (x : W) : W.ext x 0 1 = x &&& 1 := by
  apply BitVec.eq_of_toNat_eq
  simp only [W.ext, BitVec.toNat_ofNat, BitVec.toNat_and, Nat.shiftRight_zero,
    show (1 : W).toNat = 1 from rfl, Nat.and_one_is_mod]
  omega

theorem parity (x : W) : x &&& 1#64 = 0#64 ∨ x &&& 1#64 = 1#64 := by
  show x &&& 1 = 0 ∨ x &&& 1 = 1
  rcases Nat.mod_two_eq_zero_or_one x.toNat with h | h
  · left; apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_and, show (1 : W).toNat = 1 from rfl, Nat.and_one_is_mod, h]; rfl
  · right; apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_and, show (1 : W).toNat = 1 from rfl, Nat.and_one_is_mod, h]

theorem sign (x : W) : x.sshiftRight 63 = 0 ∧ W.ext x 63 1 = 0 ∨
    x.sshiftRight 63 = BitVec.allOnes 64 ∧ W.ext x 63 1 = 1 := by
  have hx := x.isLt
  have e : (W.ext x 63 1).toNat = x.toNat / 2 ^ 63 := by
    simp only [W.ext, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]; omega
  have i : (x.sshiftRight 63).toInt = x.toInt / 2 ^ 63 := by
    rw [BitVec.toInt_sshiftRight, Int.shiftRight_eq_div_pow]; norm_cast
  rw [BitVec.toInt_eq_toNat_cond x] at i
  by_cases h : x.toNat < 2 ^ 63
  · left; refine ⟨BitVec.eq_of_toInt_eq ?_, BitVec.eq_of_toNat_eq ?_⟩
    · rw [i, ite_eq_left (by omega)]; show _ = 0; omega
    · rw [e]; show _ = 0; omega
  · right; refine ⟨BitVec.eq_of_toInt_eq ?_, BitVec.eq_of_toNat_eq ?_⟩
    · rw [i, ite_eq_right (by omega)]; show _ = -1; omega
    · rw [e]; show _ = 1; omega

theorem asr_one (x : W) : BitVec.ofInt 64 (W.sval (W.ext x 1 63) 63) = x.sshiftRight 1 := by
  have hx := x.isLt
  have e : (W.ext x 1 63).toNat = x.toNat / 2 := by
    simp only [W.ext, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]; omega
  have i : (x.sshiftRight 1).toInt = x.toInt / 2 := by
    rw [BitVec.toInt_sshiftRight, Int.shiftRight_eq_div_pow]; norm_cast
  rw [← BitVec.ofInt_toInt (x := x.sshiftRight 1), i, BitVec.toInt_eq_toNat_cond x, W.sval, e]
  congr 1
  split_ifs <;> omega

theorem no_overflow (x : W) : Op.eval (.ovfSub 64) x 0 0 = 0 := by
  have hx := x.isLt
  have e : -2 ^ 63 ≤ W.sval x 64 ∧ W.sval x 64 < 2 ^ 63 := by
    simp only [W.sval]; split_ifs <;> omega
  have z : W.sval 0 64 = 0 := by decide
  show W.ofBool (decide _ || decide _) = 0
  rw [decide_eq_false (by rw [z]; simp; omega), decide_eq_false (by rw [z]; simp; omega)]; rfl

/-- The step by cases. -/
theorem step_eq (a g c s t : W) :
    let h := g.sshiftRight 1
    let z := c.sshiftRight 63
    let a' := if g &&& 1 = 1 ∧ z = 0 then h else a
    step ⟨a, g, c, s, t⟩ = ⟨a', h - (if g &&& 1 = 1 then a ^^^ z else 0), if g &&& 1 = 1 ∧ z = 0 then -c else c + 1,
      s ^^^ (a ||| a'), t ^^^ a⟩ := by
  have keep : ∀ x y : W, x ^^^ (y ^^^ x) = y := fun x y => by
    rw [BitVec.xor_comm y, ← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor]
  have ones : 18446744073709551615#64 = BitVec.allOnes 64 := rfl
  have up : -(~~~c) = c + 1#64 := by rw [BitVec.neg_eq_not_add, BitVec.not_not]
  rcases parity g with p | ⟨p⟩ <;> rcases sign c with ⟨q, -⟩ | ⟨q, -⟩ <;> simp [step, sar, p, q] <;>
    simp only [ones, keep, up, BitVec.and_allOnes, BitVec.xor_allOnes, BitVec.or_self, and_self]

/-! ## x86-64 -/

macro "meaning" : tactic => `(tactic|
  simp [binary, unary, shiftImm, assign, Operand.width, Operand.read, okWidth, oneMem, loadOf, Operand.mem?, setReg,
    E.trunc, E.sext, countBits, Shift.value, MemOp.addr, W.ext, Nat.not_le.2, *])

section
variable {d e : Nat} (hd : d < 16) (he : e < 16)
include hd

theorem sem_neg : sem { mn := .s .neg, ops := [.r d 64] } = 
    some (plain [] ((d, .sub (.c 0) (.reg d)) ::
    subFlags 64 (.c 0) (.reg d) (.c 0) (.sub (.c 0) (.reg d)))) := by
  refine silent ?_
  show unary _ _ = _
  meaning
theorem sem_lea : sem { mn := .s .lea, ops := [.r d 64, .mem { base := some e, disp := 1 }] } =
    some (plain [] ([(d, .add (.reg e) (.c 1))])) := by
  refine silent ?_
  show assign (.r d 64) false [] (MemOp.addr { base := some e, disp := 1 }) = _
  meaning
theorem sem_sar63 : sem { mn := .s .sar, ops := [.r d 64, .imm 63] } = 
    some (plain [.of] ((d, .op2 .sar (.reg d) (.nat 63)) :: (.cf, (E.reg d).ext 62 1) :: zs 64 (.op2 .sar (.reg d) (.nat 63)))) := by
  refine silent ?_
  show shiftImm _ _ _ = _
  meaning
theorem sem_sar1 : sem { mn := .s .sar, ops := [.r d 64, .imm 1] } = 
    some (plain [] ((d, .op2 .sar (.reg d) (.nat 1)) :: (.of, .c 0) :: (.cf, (E.reg d).ext 0 1) ::
      zs 64 (.op2 .sar (.reg d) (.nat 1)))) := by
  refine silent ?_
  show shiftImm _ _ _ = _
  meaning
theorem sem_sbb : sem { mn := .s .sbb, ops := [.r d 64, .imm 0] } = 
    some (plain [] ((d, .op .sbb (.reg d) (.c 0) (.reg .cf)) ::
      subFlags 64 (.reg d) (.c 0) (.reg .cf) (.op .sbb (.reg d) (.c 0) (.reg .cf)))) := by
  refine silent ?_
  show binary _ _ _ _ = _
  meaning

include he
theorem sem_mov : sem { mn := .s .mov, ops := [.r d 64, .r e 64] } = some (plain [] ([(d, .reg e)])) := by
  refine silent ?_
  show ((Operand.r d 64).width.bind fun w => ((Operand.r e 64).read w).bind fun v => assign _ false _ v) = _
  meaning
theorem sem_cmov (c : CC) : sem { mn := .s (.cmov c), ops := [.r d 64, .r e 64] } =
    some (plain [] ([(d, .mux c.holds (.reg e) (.reg d))])) := by
  refine silent ?_
  show (if 64 < 16 || (Operand.r e 64).width.isNone then none else binary _ _ _ _) = _
  meaning
theorem sem_xor : sem { mn := .s .xor, ops := [.r d 64, .r e 64] } =
    some (plain [] ((d, .xor (.reg d) (.reg e)) :: logicFlags 64 (.xor (.reg d) (.reg e)))) := by
  refine silent ?_
  show binary _ _ _ _ = _
  meaning
theorem sem_or : sem { mn := .s .or, ops := [.r d 64, .r e 64] } =
    some (plain [] ((d, .or (.reg d) (.reg e)) :: logicFlags 64 (.or (.reg d) (.reg e)))) := by
  refine silent ?_
  show binary _ _ _ _ = _
  meaning
theorem sem_sub : sem { mn := .s .sub, ops := [.r d 64, .r e 64] } =
    some (plain [] ((d, .sub (.reg d) (.reg e)) :: subFlags 64 (.reg d) (.reg e) (.c 0) (.sub (.reg d) (.reg e)))) := by
  refine silent ?_
  show binary _ _ _ _ = _
  meaning
end

set_option hygiene false in
/-- One instruction: the registers after it get a name, and `h` says what they hold. -/
macro "ins " h:ident t:term : tactic => `(tactic| (
  refine Runs.cons _ _ $t code ?_
  clear code
  intro _ _ code
  generalize $h : setAll _ _ = r'
  replace $h := fun l => congrFun (Eq.symm $h) l
  simp only [setAll, List.map, List.cons_append, List.nil_append, List.append_nil, logicFlags,
    subFlags, zs, A64.subFlags, A64.nz, E.eval, E.reg, E.c, E.nat, E.op1, E.op2, E.add, E.sub, E.xor, E.or, E.and, E.mux,
    E.ext, E.trunc, Nat.lt_irrefl, ↓reduceIte, Src.eval, CC.holds, flagNot, A64.Cond.holds, A64.flagNot, A64.nLoc, A64.zLoc, A64.cLoc, A64.vLoc,
    Loc.cf, Loc.zf, Loc.sf, Loc.of] at $h:ident))

theorem x86_step {env : Env} {ρ : Name → Nat} (hρ : Apart ρ x86Names 16) {s : State} {b : W}
    (code : At env (x86 ρ) s.rip b) (zero : s.reg (ρ .zero) = 0) :
    Runs env (x86 ρ) s b fun reg => regs ρ .a reg = step (regs ρ .a s.reg) ∧
      ∀ l, l ∉ [.a, .g, .c, .s, .t, .z, .p, .i, Name.o].map ρ ++ flags → reg l = s.reg l := by
  obtain ⟨r, m, a⟩ := s
  have hl := hρ.2
  simp only [x86Names, List.forall_mem_cons] at hl
  obtain ⟨l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, -⟩ := hl
  have same := @Apart.eq_iff _ _ _ hρ
  have flag : ∀ {x k}, x ∈ x86Names → 16 ≤ k → (ρ x = k ↔ False) ∧ (k = ρ x ↔ False) := fun hx hk => by
    have := hρ.2 _ hx; simp only [iff_false]; omega
  simp only [x86] at code ⊢
  ins h1 sem_mov l6 l3
  ins h2 sem_lea l8
  ins h3 sem_xor l5 l1
  ins h4 sem_sar63 l6
  ins h5 sem_mov l7 l1
  ins h6 sem_xor l7 l6
  ins h7 sem_neg l3
  ins h8 sem_sar1 l2
  ins h9 sem_mov l9 l1
  ins h10 sem_cmov l7 l10 _
  ins h11 sem_sbb l6
  ins h12 sem_cmov l3 l8 _
  ins h13 sem_cmov l1 l2 _
  ins h14 sem_sub l2 l7
  ins h15 sem_or l9 l1
  ins h16 sem_xor l4 l9
  refine Runs.nil (by assumption) ?_
  constructor
  · simp (disch := decide) only [regs, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16,
      same, flag, reduceCtorEq, ↓reduceIte, Nat.reduceEqDiff]
    clear h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16
    rw [step_eq, show r (ρ .zero) = 0 from zero]
    generalize r (ρ .a) = a, r (ρ .g) = g, r (ρ .c) = c
    simp only [Op.eval, ext_zero]
    rcases parity g with p | ⟨p⟩ <;> rcases sign c with ⟨q, -⟩ | ⟨q, -⟩ <;> simp [p, q, W.ofBool]
  · intro l hl
    simp only [List.map, flags, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false, not_or,
      Loc.cf, Loc.zf, Loc.sf, Loc.of] at hl
    simp only [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, hl, ↓reduceIte]

/-! ## AArch64 -/

open A64 in
macro "meaning64" : tactic => `(tactic|
  simp [Instr.effect, A64.sem, A64.width, rd, wr, src, shifted, E.trunc, E.sext, A64.zr, Nat.ne_of_lt, Nat.lt_succ_of_lt,
    A64.subFlags, nz, List.lookup, nLoc, zLoc, cLoc, vLoc, Loc.cf, Loc.zf, Loc.sf, Loc.of, *])

section
open A64
variable {d n m : Nat} (hd : d < 31) (hn : n < 31) (hm : m < 31)

include hn in
theorem sem_tst : sem { mn := .a (.logic .and true false true zr n (.imm 1)) } = some (plain []
    (nz 64 (.and (.reg (xLoc n)) (.c 1)) ++ [(cLoc, .c 0), (vLoc, .c 0)])) := silent (by meaning64)
include hn in
theorem sem_ccmp : sem { mn := .a (.ccmp false true n (.imm 0) 8 .ne) } = some (plain []
    [(nLoc, .mux Cond.ne.holds ((E.sub (.reg (xLoc n)) (.c 0)).ext 63 1) (.c 1)),
     (zLoc, .mux Cond.ne.holds (.op1 .eqz (E.sub (.reg (xLoc n)) (.c 0))) (.c 0)),
     (cLoc, .mux Cond.ne.holds (A64.flagNot (.op (.borrow 64) (.reg (xLoc n)) (.c 0) (.c 0))) (.c 0)),
     (vLoc, .mux Cond.ne.holds (.op (.ovfSub 64) (.reg (xLoc n)) (.c 0) (.c 0)) (.c 0))]) := silent (by meaning64)
include hd hn
theorem sem_cselz (c : Cond) : sem { mn := .a (.csel .csel true d n zr c) } = some (plain []
    [(xLoc d, .mux c.holds (.reg (xLoc n)) (.c 0))]) := silent (by meaning64)
theorem sem_asr : sem { mn := .a (.bitfield .sbfm true d n 1 63) } = some (plain []
    [(xLoc d, .op1 (.sext 63) ((E.reg (xLoc n)).ext 1 63))]) := silent (by meaning64)
theorem sem_add : sem { mn := .a (.addsub false false true d n (.imm 1)) } = some (plain []
    [(xLoc d, .add (.reg (xLoc n)) (.c 1))]) := silent (by meaning64)
include hm
theorem sem_eorasr : sem { mn := .a (.logic .eor false false true d n (.reg m .asr 63)) } = some (plain []
    [(xLoc d, .xor (.reg (xLoc n)) (.op2 .sar (.reg (xLoc m)) (.nat 63)))]) := silent (by meaning64)
theorem sem_eor : sem { mn := .a (.logic .eor false false true d n (.reg m .lsl 0)) } = some (plain []
    [(xLoc d, .xor (.reg (xLoc n)) (.reg (xLoc m)))]) := silent (by meaning64)
theorem sem_orr : sem { mn := .a (.logic .orr false false true d n (.reg m .lsl 0)) } = some (plain []
    [(xLoc d, .or (.reg (xLoc n)) (.reg (xLoc m)))]) := silent (by meaning64)
theorem sem_sub64 : sem { mn := .a (.addsub true false true d n (.reg m .lsl 0)) } = some (plain []
    [(xLoc d, .sub (.reg (xLoc n)) (.reg (xLoc m)))]) := silent (by meaning64)
theorem sem_csel (c : Cond) : sem { mn := .a (.csel .csel true d n m c) } = some (plain []
    [(xLoc d, .mux c.holds (.reg (xLoc n)) (.reg (xLoc m)))]) := silent (by meaning64)
theorem sem_csneg (c : Cond) : sem { mn := .a (.csel .csneg true d n m c) } = some (plain []
    [(xLoc d, .mux c.holds (.reg (xLoc n)) (.sub (.c 0) (.reg (xLoc m))))]) := silent (by meaning64)
end

theorem a64_step {env : Env} {ρ : Name → Nat} (hρ : Apart ρ a64Names 31) {s : State} {b : W}
    (code : At env (a64 ρ) s.rip b) :
    Runs env (a64 ρ) s b fun reg => regs (A64.xLoc ∘ ρ) .n reg = step (regs (A64.xLoc ∘ ρ) .a s.reg) ∧
      ∀ l, l ∉ [.g, .c, .s, .t, .n, .h, .p, Name.i].map (A64.xLoc ∘ ρ) ++ flags → reg l = s.reg l := by
  obtain ⟨r, m, a⟩ := s
  have hl := hρ.2
  simp only [a64Names, List.forall_mem_cons] at hl
  obtain ⟨a, g, c, s, t, n, h, p, i, -⟩ := hl
  have same : ∀ {x y}, x ∈ a64Names → y ∈ a64Names → (A64.xLoc (ρ x) = A64.xLoc (ρ y) ↔ x = y) := fun hx hy => by
    rw [← hρ.eq_iff hx hy]; show @Eq Nat (32 + 8 * _ + 7) (32 + 8 * _ + 7) ↔ _; omega
  have flag : ∀ {x k : Nat}, k < 32 → (A64.xLoc x = k ↔ False) ∧ (k = A64.xLoc x ↔ False) := fun hk => by
    show (@Eq Nat (32 + 8 * _ + 7) _ ↔ _) ∧ (@Eq Nat _ (32 + 8 * _ + 7) ↔ _); simp only [iff_false]; omega
  simp only [a64, List.map] at code ⊢
  ins h1 sem_tst g
  ins h2 sem_eorasr p a c
  ins h3 sem_cselz p p _
  ins h4 sem_asr h g
  ins h5 sem_add i c
  ins h6 sem_ccmp c
  ins h7 sem_csel n h a _
  ins h8 sem_eor t t a
  ins h9 sem_sub64 g h p
  ins h10 sem_csneg c i c _
  ins h11 sem_orr i a n
  ins h12 sem_eor s s i
  refine Runs.nil code ?_
  constructor
  · simp (disch := decide) only [regs, Function.comp, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12,
      same, flag, reduceCtorEq, ↓reduceIte, Nat.reduceEqDiff]
    clear h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12
    rw [step_eq, no_overflow]
    generalize r (A64.xLoc (ρ .a)) = a, r (A64.xLoc (ρ .g)) = g, r (A64.xLoc (ρ .c)) = c
    simp only [Op.eval, asr_one]
    rcases parity g with p | ⟨p⟩ <;> rcases sign c with ⟨q, q'⟩ | ⟨q, q'⟩ <;> simp [p, q, q', W.ofBool]
  · intro l hl
    simp only [Function.comp, flags, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false, not_or,
      Loc.cf, Loc.zf, Loc.sf, Loc.of] at hl
    simp only [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, hl, ↓reduceIte]

end Symbol.Asm
