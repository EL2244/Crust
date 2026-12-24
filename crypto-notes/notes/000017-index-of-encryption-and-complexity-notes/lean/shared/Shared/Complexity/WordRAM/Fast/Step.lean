import Shared.Complexity.WordRAM.Fast.Rules
import Shared.Complexity.WordRAM.Basic

/-! # Simulating one step of a given program, at any word length -/

noncomputable section

namespace Complexity.WordRAM

instance {w : ℕ} : Scalar (BitVec w) := ⟨BitVec.toNat, fun _ _ => BitVec.eq_of_toNat_eq⟩
instance {w : ℕ} : Stored (Config w) := .comap fun c : Config w => (c.pc, c.reg, c.mem, c.stream, c.output.reverse)

/-- A left shift in terms of the other operations. -/
theorem shiftLeft_mod_eq (a s w : ℕ) : (a <<< s) % 2 ^ w = a * (2 ^ w / ((2 ^ w) >>> s)) % 2 ^ w := by
  rw [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
  rcases Nat.lt_or_ge w s with lt | le
  · rw [Nat.div_eq_of_lt (Nat.pow_lt_pow_right Nat.one_lt_two lt), Nat.div_zero, Nat.mul_zero, Nat.zero_mod]
    exact Nat.mod_eq_zero_of_dvd (Nat.dvd_trans (Nat.pow_dvd_pow 2 lt.le) (Nat.dvd_mul_left ..))
  · rw [Nat.pow_div le Nat.two_pos, Nat.pow_div (Nat.sub_le ..) Nat.two_pos, Nat.sub_sub_self le]

variable {α : Type} [Stored α] {T w n : α → ℕ} {c : ∀ a, Config (w a)} {x : α → List ℕ}

theorem Fast.word (hM : Fast T fun a => 2 ^ w a) (hn : Fast T n) : Fast T fun a => BitVec.ofNat (w a) (n a) :=
  (hn.modNat hM).ofToNat fun _ => BitVec.toNat_ofNat ..

theorem Fast.wordOp (hM : Fast T fun a => 2 ^ w a) (o : Op) {u v : ∀ a, BitVec (w a)} (hu : Fast T u) (hv : Fast T v) :
    Fast T fun a => o.eval (u a) (v a) := by
  replace hu : Fast T fun a => (u a).toNat := hu.toNat
  replace hv : Fast T fun a => (v a).toNat := hv.toNat
  cases o with
  | add => exact ((hu.addNat hv).modNat hM).ofToNat fun _ => BitVec.toNat_add ..
  | sub => exact (((hM.subNat hv).addNat hu).modNat hM).ofToNat fun _ => BitVec.toNat_sub ..
  | mul => exact ((hu.mulNat hv).modNat hM).ofToNat fun _ => BitVec.toNat_mul ..
  | div => exact (hu.divNat hv).ofToNat fun _ => BitVec.toNat_udiv
  | mod => exact (hu.modNat hv).ofToNat fun _ => BitVec.toNat_umod
  | and => exact (hu.andNat hv).ofToNat fun _ => BitVec.toNat_and ..
  | or => exact (hu.orNat hv).ofToNat fun _ => BitVec.toNat_or ..
  | xor => exact (hu.xorNat hv).ofToNat fun _ => BitVec.toNat_xor ..
  | shiftLeft =>
    exact ((hu.mulNat (hM.divNat (hM.shiftRight hv))).modNat hM).ofToNat fun _ => BitVec.toNat_shiftLeft.trans (shiftLeft_mod_eq ..)
  | shiftRight => exact (hu.shiftRight hv).ofToNat fun _ => BitVec.toNat_ushiftRight ..
  | less => exact Fast.ite (p := fun a => u a < v a) (FastDec.ltNat hu hv) (hM.word (.const 1)) (hM.word (.const 0))

theorem Fast.parts (hc : Fast T c) : Fast T fun a => ((c a).pc, (c a).reg, (c a).mem, (c a).stream, (c a).output.reverse) := hc.same
@[fast_rule] theorem Fast.pc (hc : Fast T c) : Fast T fun a => (c a).pc := hc.parts.fst
theorem Fast.ofParts (hc : Fast T fun a => ((c a).pc, (c a).reg, (c a).mem, (c a).stream, (c a).output.reverse)) : Fast T c := hc.same

variable (hM : Fast T fun a => 2 ^ w a) (hx : Fast T fun a => ((x a).length, fun i : ℕ => (x a)[i]?)) (hc : Fast T c)
include hM hx hc

theorem Fast.exec (i : Instr) : Fast T fun a => i.exec (x a) (c a) := by
  have pc : Fast T fun a => (c a).pc + 1 := hc.parts.fst.addNat (.const 1)
  have regs : Fast T fun a => (c a).reg := hc.parts.snd.fst
  have mem : Fast T fun a => (c a).mem := hc.parts.snd.snd.fst
  have stream : Fast T fun a => (c a).stream := hc.parts.snd.snd.snd.fst
  have out : Fast T fun a => (c a).output.reverse := hc.parts.snd.snd.snd.snd
  have reg (r : ℕ) : Fast T fun a => (c a).reg r := .app _ _ regs (.const r)
  have update (d : ℕ) {v : ∀ a, BitVec (w a)} (hv : Fast T v) : Fast T fun a r => if r = d then v a else (c a).reg r :=
    (regs.update (.const d) hv).congr fun _ => funext fun _ => (Function.update_apply ..).symm
  have assign (d : ℕ) {v : ∀ a, BitVec (w a)} (hv : Fast T v) : Fast T fun a => (c a).assign d (v a) :=
    .ofParts (pc.pair ((update d hv).pair (mem.pair (stream.pair out))))
  cases i with
  | const d v => exact assign d (hM.word (.const v))
  | op o d a b => exact assign d (hM.wordOp o (reg a) (reg b))
  | load d a => exact assign d (.app _ _ mem (reg a))
  | store a b =>
    exact .ofParts (pc.pair (regs.pair (.pair
      ((mem.update (reg a) (reg b)).congr fun _ => funext fun _ => (Function.update_apply ..).symm) (stream.pair out))))
  | input d a => exact assign d (hM.word ((Fast.app _ _ hx.snd (reg a).toNat).optionGetD (.const 0)))
  | length d => exact assign d (hM.word hx.fst)
  | draw d => exact .ofParts (pc.pair ((update d (hM.word (stream.headD (.const 0)))).pair (mem.pair (stream.tail.pair out))))
  | print a => exact .ofParts (pc.pair (regs.pair (mem.pair (stream.pair (((reg a).toNat.cons out).congr fun _ => List.reverse_concat)))))
  | jumpIfZero r target =>
    exact .ofParts ((Fast.ite (p := fun a => (c a).reg r = 0) (.eq (reg r) (hM.word (.const 0))) (.const target) pc).pair
      (regs.pair (mem.pair (stream.pair out))))

theorem Fast.next (p : Program) : Fast T fun a => p.next (x a) (c a) := by
  have cases (k : ℕ) : Fast T fun a => if (c a).pc < k then p.next (x a) (c a) else c a := by
    induction k with
    | zero => exact hc.congr fun _ => ite_eq_right (Nat.not_lt_zero _)
    | succ k ih =>
      have one : Fast T fun a => (p[k]?.map (Instr.exec (x a) (c a))).getD (c a) := by
        cases p[k]?
        exacts [hc, hM.exec hx hc _]
      refine (Fast.ite (p := fun a => (c a).pc = k) (.eq hc.parts.fst (.const k)) one ih).congr fun a => ?_
      by_cases eq : (c a).pc = k
      · rw [ite_eq_left eq, ite_eq_left (by omega), Program.next, eq]
        cases p[k]? <;> rfl
      · rw [ite_eq_right eq]
        exact if_congr (by omega) rfl rfl
  refine (cases p.length).congr fun a => ?_
  split_ifs with lt
  exacts [rfl, Program.next_of_halted (not_lt.1 lt)]

omit hM hx hc

/-- A bound on the positions that a program can reach. -/
def Program.reach (p : Program) : ℕ := p.length + (p.map fun | .jumpIfZero _ target => target | _ => 0).sum

theorem Program.fits_next {p : Program} {x : List ℕ} {w B : ℕ} {c : Config w} (h : Fits B c) (words : 2 ^ w ≤ B) (reach : p.reach ≤ B) :
    Fits B (p.next x c) := by
  have word (u : BitVec w) : u.toNat ≤ B := u.isLt.le.trans words
  unfold Program.next
  rcases eq : p[c.pc]? with _ | i
  · exact h
  have succ : c.pc + 1 ≤ B := (Nat.add_one_le_of_lt (List.getElem?_eq_some_iff.1 eq).1).trans ((Nat.le_add_right ..).trans reach)
  refine ⟨?_, fun _ => word _, fun _ => word _, ?_, ?_⟩
  · cases i with
    | jumpIfZero r target =>
      obtain ⟨l, l', rfl⟩ := List.append_of_mem (List.mem_of_getElem? eq)
      simp only [Program.reach, List.map_append, List.map_cons, List.sum_append, List.sum_cons] at reach
      change (if _ then _ else _) ≤ B
      split_ifs <;> omega
    | _ => exact succ
  · cases i with
    | draw => exact fun n mem => h.2.2.2.1 n (List.mem_of_mem_tail mem)
    | _ => exact h.2.2.2.1
  · cases i with
    | print r =>
      change Fits B (c.output ++ [_]).reverse
      rw [List.reverse_concat]
      exact List.forall_mem_cons.2 ⟨word _, h.2.2.2.2⟩
    | _ => exact h.2.2.2.2

theorem Program.fits_run {p : Program} {x r : List ℕ} {w B : ℕ} (h : Fits B r) (words : 2 ^ w ≤ B) (reach : p.reach ≤ B) (t : ℕ) :
    Fits B (p.run w x r t) := by
  induction t with
  | zero => exact ⟨Nat.zero_le _, fun _ => (BitVec.isLt _).le.trans words, fun _ => (BitVec.isLt _).le.trans words, h, nofun⟩
  | succ t ih => exact fits_next ih words reach

theorem Program.length_output_le (p : Program) (w : ℕ) (x r : List ℕ) (t : ℕ) : (p.run w x r t).output.length ≤ t := by
  induction t with
  | zero => exact le_rfl
  | succ t ih =>
    rw [run_succ, next]
    rcases p[(p.run w x r t).pc]? with _ | i
    · exact ih.trans t.le_succ
    cases i with
    | print => simpa [Instr.exec] using ih
    | _ => exact ih.trans t.le_succ

theorem Fast.start (p : Program) {r : α → List ℕ} (hr : Fast T r) : Fast T fun a => p.run (w a) (x a) (r a) 0 :=
  have zero (w : ℕ) : IsBlank (0 : BitVec w) := ⟨congrArg Val.num (Nat.zero_mod _).symm, (Nat.zero_mod _).le⟩
  .ofParts ((Fast.const 0).pair ((Fast.blank fun _ => (zero _).const).pair ((Fast.blank fun _ => (zero _).const).pair (hr.pair .nil))))

end Complexity.WordRAM
