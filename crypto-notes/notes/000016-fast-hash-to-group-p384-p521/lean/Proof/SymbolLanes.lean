import Proof.SymbolAsm

/-! # The step on vectors computes `Symbol.step` in both halves -/
namespace Symbol.Asm
open Isa Isa.Core Isa.X86

abbrev v (n : Nat) : Operand := .v n 128
abbrev x (n j : Nat) : E := .reg (.v n j)

/-- Both halves get `f`, and the lanes above are cleared. -/
def both (d : Nat) (f : Nat → E) : Micro := plain [] (Vec.setLanes d 2 f)

macro "meaningV" : tactic => `(tactic|
  simp [both, Vec.map2, Vec.map2', Vec.bin, Vec.binI, Vec.ternlog, Vec.shift, Vec.same, Vec.vec, Vec.load, Vec.memOf,
    Vec.pack, Vec.el, Vec.lane, Vec.bitW, Vec.isBcast, Vec.imm8, Vec.tern, Vec.setLanes, List.range, List.range.loop, E.sext, *])

section
variable {d a b : Nat} (hd : d < 32) (ha : a < 32) (hb : b < 32)
include hd ha
theorem sem_vpsraq (k : W) (hk : k = 1 ∨ k = 63) : sem { mn := .v .vpsraq, ops := [v d, v a, .imm k] } =
    some (both d fun j => .op2 .sar (x a j) (.nat k.toNat)) := by
  refine silent ?_
  rw [show ∀ o, Instr.effect { mn := .v .vpsraq, ops := o } = Vec.shift { mn := .v .vpsraq, ops := o } 64 .sar from fun _ => rfl]
  rcases hk with rfl | rfl <;> meaningV
include hb
theorem sem_vpternlogq (k : W) (hk : k = 0x60 ∨ k = 0xca ∨ k = 0x1e) :
    sem { mn := .v .vpternlogq, ops := [v d, v a, v b, .imm k] } =
    some (both d fun j => .op (.tern k.toNat) (x d j) (x a j) (x b j)) := by
  refine silent ?_
  rw [show ∀ o, Instr.effect { mn := .v .vpternlogq, ops := o } = Vec.ternlog { mn := .v .vpternlogq, ops := o } 64 from fun _ => rfl]
  rcases hk with rfl | rfl | rfl <;> meaningV
theorem sem_vpand : sem { mn := .v .vpandq, ops := [v d, v a, v b] } = some (both d fun j => .and (x a j) (x b j)) := by
  refine silent ?_
  rw [show ∀ o, Instr.effect { mn := .v .vpandq, ops := o } = Vec.map2 { mn := .v .vpandq, ops := o } 64 .and from fun _ => rfl]
  meaningV
variable (ne : a ≠ b)
include ne
theorem sem_vpsubq : sem { mn := .v .vpsubq, ops := [v d, v a, v b] } = some (both d fun j => .sub (x a j) (x b j)) := by
  refine silent ?_
  rw [show ∀ o, Instr.effect { mn := .v .vpsubq, ops := o } = Vec.map2' { mn := .v .vpsubq, ops := o } 64 Vec.zero .sub from fun _ => rfl]
  meaningV
theorem sem_vpxor : sem { mn := .v .vpxorq, ops := [v d, v a, v b] } = some (both d fun j => .xor (x a j) (x b j)) := by
  refine silent ?_
  rw [show ∀ o, Instr.effect { mn := .v .vpxorq, ops := o } = Vec.map2' { mn := .v .vpxorq, ops := o } 64 Vec.zero .xor from fun _ => rfl]
  meaningV
theorem sem_vpandn : sem { mn := .v .vpandn, ops := [v d, v a, v b] } = some (both d fun j => Vec.andn (x a j) (x b j)) := by
  refine silent ?_
  rw [show ∀ o, Instr.effect { mn := .v .vpandn, ops := o } = Vec.map2' { mn := .v .vpandn, ops := o } 64 Vec.zero Vec.andn from fun _ => rfl]
  meaningV
end

theorem Runs.both {env : Env} {i : Instr} {l : List Instr} {r : Loc → W} {m : Mem} {a b : W} {Q : (Loc → W) → Prop}
    {d : Nat} {f : Nat → E} (hs : sem i = some (both d f)) (h : At env (i :: l) a b)
    (next : ∀ nx r', At env l nx b →
      (∀ e, ∀ j < 2, r' (.v e j) = if e = d then (f j).eval env.sym nx r fun _ => 0 else r (.v e j)) →
      (∀ l, (∀ j < 8, l ≠ Loc.v d j) → r' l = r l) → Runs env l ⟨r', m, nx⟩ b Q) :
    Runs env (i :: l) ⟨r, m, a⟩ b Q := by
  refine Runs.cons _ _ hs h fun nx u code => next nx _ code (fun e j hj => ?_) fun l hl => ?_
  · have v : ∀ k < 8, Loc.v e j = Loc.v d k ↔ e = d ∧ j = k := fun k hk => by
      show @Eq Nat (32 + 8 * e + j) (32 + 8 * d + k) ↔ _; omega
    simp (disch := decide) only [Vec.setLanes, List.range, List.range.loop, List.map, List.append_nil, setAll, v]
    interval_cases j <;> simp
  · simp (disch := decide) only [Vec.setLanes, List.range, List.range.loop, List.map, List.append_nil, setAll, hl,
      ↓reduceIte]

theorem tern (a b c : W) : Op.eval (.tern 0x60) a b c = a &&& (b ^^^ c) ∧
    Op.eval (.tern 0xca) a b c = c ^^^ (a &&& (b ^^^ c)) ∧ Op.eval (.tern 0x1e) a b c = a ^^^ (b ||| c) := by
  have : ∀ i k (v : W), ternBit i k v = if Nat.testBit i k then v else 0 := fun _ _ _ => rfl
  refine ⟨?_, ?_, ?_⟩ <;> simp only [Op.eval, this] <;> refine BitVec.eq_of_getLsbD_eq fun i hi => ?_ <;>
    simp (decide := true) [hi] <;> cases a[i] <;> cases b[i] <;> cases c[i] <;> rfl

set_option hygiene false in
macro "vec " h:ident k:ident t:term : tactic => `(tactic| (
  refine Runs.both $t code ?_
  clear code
  intro _ _ code $h $k
  simp only [E.eval, E.reg, E.c, E.nat, E.op2, E.add, E.sub, E.xor, E.and, E.not, Vec.andn, Src.eval] at $h:ident))

theorem lanes_step {env : Env} {ρ : Name → Nat} (hρ : Apart ρ laneNames 16) {s : State} {b : W}
    (code : At env (lanes ρ) s.rip b)
    (consts : ∀ j < 2, s.reg (.v (ρ .zero) j) = 0 ∧ s.reg (.v (ρ .one) j) = 1 ∧ s.reg (.v (ρ .ones) j) = -1) :
    Runs env (lanes ρ) s b fun reg =>
      (∀ j < 2, regs (fun x => .v (ρ x) j) .n reg = step (regs (fun x => .v (ρ x) j) .a s.reg)) ∧
      ∀ l, (∀ x ∈ [.g, .c, .s, .t, .z, .o, Name.n], ∀ j < 8, l ≠ Loc.v (ρ x) j) → reg l = s.reg l := by
  obtain ⟨r, m, a⟩ := s
  have lt : ∀ x ∈ laneNames, ρ x < 32 := fun x hx => (hρ.2 x hx).trans (by decide)
  have same := @Apart.eq_iff _ _ _ hρ
  have ne : ∀ {x y}, x ∈ laneNames → y ∈ laneNames → x ≠ y → ρ x ≠ ρ y := fun hx hy h e => h ((same hx hy).1 e)
  simp only [lanes] at code ⊢
  vec h1 k1 sem_vpand (lt _ (by decide)) (lt _ (by decide)) (lt _ (by decide))
  vec h2 k2 sem_vpsraq (lt _ (by decide)) (lt _ (by decide)) _ (.inr rfl)
  vec h3 k3 sem_vpsubq (lt _ (by decide)) (lt _ (by decide)) (lt _ (by decide)) (ne (by decide) (by decide) (by decide))
  vec h4 k4 sem_vpsraq (lt _ (by decide)) (lt _ (by decide)) _ (.inl rfl)
  vec h5 k5 sem_vpandn (lt _ (by decide)) (lt _ (by decide)) (lt _ (by decide)) (ne (by decide) (by decide) (by decide))
  vec h6 k6 sem_vpternlogq (lt _ (by decide)) (lt _ (by decide)) (lt _ (by decide)) _ (.inl rfl)
  vec h7 k7 sem_vpxor (lt _ (by decide)) (lt _ (by decide)) (lt _ (by decide)) (ne (by decide) (by decide) (by decide))
  vec h8 k8 sem_vpternlogq (lt _ (by decide)) (lt _ (by decide)) (lt _ (by decide)) _ (.inr (.inl rfl))
  vec h9 k9 sem_vpsubq (lt _ (by decide)) (lt _ (by decide)) (lt _ (by decide)) (ne (by decide) (by decide) (by decide))
  vec h10 k10 sem_vpsubq (lt _ (by decide)) (lt _ (by decide)) (lt _ (by decide)) (ne (by decide) (by decide) (by decide))
  vec h11 k11 sem_vpxor (lt _ (by decide)) (lt _ (by decide)) (lt _ (by decide)) (ne (by decide) (by decide) (by decide))
  vec h12 k12 sem_vpternlogq (lt _ (by decide)) (lt _ (by decide)) (lt _ (by decide)) _ (.inr (.inr rfl))
  refine Runs.nil code ⟨fun j hj => ?_, fun l hl => ?_⟩
  · simp (disch := first | exact hj | decide) only [regs, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, same,
      reduceCtorEq, ↓reduceIte]
    rw [step_eq, show r (.v (ρ .zero) j) = 0 from (consts j hj).1, show r (.v (ρ .one) j) = 1 from (consts j hj).2.1,
      show r (.v (ρ .ones) j) = -1 from (consts j hj).2.2]
    clear h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 k1 k2 k3 k4 k5 k6 k7 k8 k9 k10 k11 k12
    generalize r (.v (ρ .a) j) = a, r (.v (ρ .g) j) = g, r (.v (ρ .c) j) = c
    simp only [show (0x60 : W).toNat = 0x60 from rfl, show (0xca : W).toNat = 0xca from rfl,
      show (0x1e : W).toNat = 0x1e from rfl, (tern ..).1, (tern ..).2.1, (tern ..).2.2]
    have up : ∀ y : W, y - -1 = y + 1 := fun y => by rw [BitVec.sub_eq_add_neg, BitVec.neg_neg]
    simp only [Op.eval, up]
    have ones : 18446744073709551615#64 = BitVec.allOnes 64 := rfl
    have keep : ∀ x y : W, y ^^^ (x ^^^ y) = x := fun x y => by
      rw [BitVec.xor_comm x, ← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor]
    rcases parity g with p | ⟨p⟩ <;> rcases sign c with ⟨q, -⟩ | ⟨q, -⟩ <;> simp [p, q] <;>
      simp only [ones, keep, BitVec.allOnes_and, BitVec.xor_allOnes, BitVec.neg_eq_not_add, BitVec.xor_comm a, BitVec.or_comm a,
        BitVec.allOnes_xor, and_self]
  · simp only [List.forall_mem_cons] at hl
    obtain ⟨g, c, s, t, z, o, n, -⟩ := hl
    show _ = r l
    simp only []
    rw [k12 l s, k11 l t, k10 l c, k9 l g, k8 l n, k7 l c, k6 l o, k5 l n, k4 l g, k3 l o, k2 l z, k1 l o]

end Symbol.Asm
