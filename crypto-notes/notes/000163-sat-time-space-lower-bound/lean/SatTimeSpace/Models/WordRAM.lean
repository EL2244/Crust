import SatTimeSpace.Definitions.OtherModels
import SatTimeSpace.Models.Simulable
import SatTimeSpace.Models.Memory
/-!
# Simulating a word RAM

The registers and the memory are kept as lists of their nonzero words. A subroutine puts a word of
the input together from its bits.
-/
namespace SatTimeSpace.Words
open Complexity.WordRAM

/-! ## Programs as data -/

/-- The kind of an instruction, its destination and two more numbers. -/
abbrev InstructionCode := ℕ × ℕ × ℕ × ℕ

def opCode : Op → ℕ
  | .add => 0 | .sub => 1 | .mul => 2 | .div => 3 | .mod => 4 | .and => 5 | .or => 6 | .xor => 7
  | .shiftLeft => 8 | .shiftRight => 9 | .less => 10

def code : Instr → InstructionCode
  | .op o d a b => (opCode o, d, a, b)
  | .const d c => (11, d, 0, c)
  | .load d a => (12, d, a, 0)
  | .input d a => (13, d, a, 0)
  | .length d => (14, d, 0, 0)
  | .draw d => (11, d, 0, 0)
  | .store a b => (15, 0, a, b)
  | .print a => (16, 0, a, 0)
  | .jumpIfZero a target => (17, 0, a, target)

/-! ## One step -/

/-- What an instruction assigns. The `others` are the constant, the words of the memory and of the
input at `u`, and the length of the input. -/
def result (w kind u v : ℕ) (others : List ℕ) : ℕ :=
  ([u + v, 2 ^ w - v + u, u * v, u / v, u % v, u &&& v, u ||| v, u ^^^ v, u <<< min v w, u >>> v,
    if u < v then 1 else 0] ++ others).getD kind 0 % 2 ^ w

theorem result_op {w : ℕ} (o : Op) (u v : BitVec w) (others : List ℕ) :
    result w (opCode o) u.toNat v.toNat others = (o.eval u v).toNat := by
  rw [← Nat.mod_eq_of_lt (o.eval u v).isLt]
  cases o
  case shiftLeft =>
    show u.toNat <<< min v.toNat w % _ = (u <<< v.toNat).toNat % _
    rw [BitVec.toNat_shiftLeft, Nat.mod_mod]
    rcases le_total v.toNat w with low | high
    · rw [min_eq_left low]
    · rw [min_eq_right high, Nat.shiftLeft_eq, Nat.shiftLeft_eq, Nat.mul_mod_left,
        Nat.mod_eq_zero_of_dvd (Dvd.dvd.mul_left (Nat.pow_dvd_pow 2 high) _)]
  case less => by_cases less : u.toNat < v.toNat <;> simp [result, opCode, Op.eval, BitVec.lt_def, less]
  all_goals first | rfl | exact (Nat.mod_mod _ _).symm

/-- The number of the instruction, the last word printed, the registers and the memory. -/
abbrev ConfigCode := ℕ × ℕ × Memory × Memory

def next (w length : ℕ) (i : InstructionCode) (C : ConfigCode) (word : ℕ) : ConfigCode :=
  let u := C.2.2.1.load i.2.2.1
  let v := C.2.2.1.load i.2.2.2
  if i.1 = 15 then (C.1 + 1, C.2.1, C.2.2.1, C.2.2.2.store u v)
  else if i.1 = 16 then (C.1 + 1, u, C.2.2)
  else if i.1 = 17 then (if u = 0 then i.2.2.2 else C.1 + 1, C.2)
  else (C.1 + 1, C.2.1, C.2.2.1.store i.2.1 (result w i.1 u v [i.2.2.2, C.2.2.2.load u, word, length]),
    C.2.2.2)

section
variable {α : Type} [Enc α] {w n u v : α → ℕ}

@[pt] theorem result_pt {l : α → List ℕ} (hw : Small w) (hn : PolyTime n) (hu : PolyTime u)
    (hv : PolyTime v) (hl : PolyTime l) : PolyTime fun x => result (w x) (n x) (u x) (v x) (l x) := by
  unfold result; pt

@[pt] theorem next_pt {i : α → InstructionCode} {C : α → ConfigCode} (hw : Small w) (hn : PolyTime n)
    (hi : PolyTime i) (hC : PolyTime C) (hv : PolyTime v) :
    PolyTime fun x => next (w x) (n x) (i x) (C x) (v x) := by
  dsimp only [next]; pt

end

/-- The parameter is the program, the space, the word length and the number of input words. -/
def simulator : Process (List InstructionCode × Unary × Unary × ℕ) ℕ ℕ Bool ConfigCode where
  start _ := (0, 0, [], [])
  halted p C := p.1.length ≤ C.1
  ask p C := C.2.2.1.load (p.1.getD C.1 default).2.2.1
  step p C := next p.2.2.1.val p.2.2.2 (p.1.getD C.1 default) C
  out _ C := C.2.1 = 1

/-! ## It follows the word RAM -/

variable {w : ℕ} {P : Program} {x : List ℕ} {C : Config w} {D : ConfigCode}

def Describes (D : ConfigCode) (C : Config w) : Prop :=
  D.1 = C.pc ∧ D.2.1 = C.output.getLastD 0 ∧ (D.2.2.1.Lists fun r => (C.reg r).toNat) ∧
    D.2.2.2.Lists fun a => if a < 2 ^ w then (C.mem (.ofNat w a)).toNat else 0

theorem next_correct (h : Describes D C) (deterministic : C.stream = []) (i : Instr) :
    Describes (next w x.length (code i) D (x.getD (D.2.2.1.load (code i).2.2.1) 0)) (i.exec x C) := by
  obtain ⟨_, _, registers, memory⟩ := D
  obtain ⟨rfl, rfl, hr, hm⟩ := h
  dsimp only at hr hm
  have assign : ∀ d {n} {v : BitVec w}, n = v.toNat →
      Describes (C.pc + 1, C.output.getLastD 0, registers.store d n, memory) (C.assign d v) := by
    rintro d _ v rfl
    exact ⟨rfl, rfl, hr.store fun _ => apply_ite .., hm⟩
  cases i <;> simp only [next, code, hr.load, hm.load, Nat.reduceEqDiff, ite_false, ite_true]
  case op o d a b =>
    rw [ite_eq_right (by cases o <;> decide), ite_eq_right (by cases o <;> decide), ite_eq_right (by cases o <;> decide)]
    exact assign d (result_op ..)
  case const d _ | input d _ | length d => exact assign d rfl
  case load d _ => exact assign d (by simp [result, BitVec.isLt])
  case draw d => exact assign d (by rw [deterministic]; rfl)
  case print a => exact ⟨rfl, by simp [Instr.exec], hr, hm⟩
  case jumpIfZero a target => exact ⟨by simp [Instr.exec, BitVec.toNat_eq], rfl, hr, hm⟩
  case store a b =>
    refine ⟨rfl, rfl, hr, hm.store fun j => ?_⟩
    by_cases inside : j < 2 ^ w
    · simp [Instr.exec, inside, BitVec.toNat_eq, Nat.mod_eq_of_lt inside, apply_ite BitVec.toNat]
    · rw [ite_eq_right inside, ite_eq_right inside, ite_eq_right (by have := (C.reg a).isLt; omega)]

/-- Only registers that the program names are written, and all numbers are short. -/
structure Tame (P : Program) (C : Config w) : Prop where
  stream : C.stream = []
  pc : C.pc < 2 ^ sz (P.map code)
  output : C.output.getLastD 0 < 2 ^ w
  named : ∀ r, (C.reg r).toNat ≠ 0 → r ∈ P.map fun i => (code i).2.1

theorem numbers_short {i : Instr} (mem : i ∈ P) :
    (code i).2.1 < 2 ^ sz (P.map code) ∧ (code i).2.2.2 < 2 ^ sz (P.map code) := by
  have size := sz_mem (List.mem_map_of_mem (f := code) mem)
  change sz (code i).1 + (sz (code i).2.1 + (sz (code i).2.2.1 + sz (code i).2.2.2 + 1) + 1) + 1 ≤ _
    at size
  exact ⟨lt_two_pow_of_sz_le (by omega), lt_two_pow_of_sz_le (by omega)⟩

theorem tame (P : Program) (w : ℕ) (x : List ℕ) (t : ℕ) : Tame P (P.run w x [] t) := by
  induction t with
  | zero => exact ⟨rfl, Nat.two_pow_pos _, Nat.two_pow_pos _, fun _ h => absurd rfl h⟩
  | succ t ih =>
    rw [Program.run]
    generalize P.run w x [] t = C at *
    cases found : P[C.pc]? with
    | none => exact ih
    | some i =>
      obtain ⟨stream, -, output, named⟩ := ih
      have mem := List.mem_of_getElem? found
      have target := (numbers_short mem).2
      have destination := List.mem_map_of_mem (f := fun i => (code i).2.1) mem
      have following : C.pc + 1 < 2 ^ sz (P.map code) := by
        have := (List.getElem?_eq_some_iff.1 found).1
        have := List.length_map code ▸ length_le_sz (P.map code)
        have := (sz (P.map code)).lt_two_pow_self
        omega
      have assign : ∀ v r, ((C.assign (code i).2.1 v).reg r).toNat ≠ 0 →
          r ∈ P.map fun i => (code i).2.1 := by
        intro v r
        dsimp only [Config.assign]
        split
        · exact fun _ => ‹r = _› ▸ destination
        · exact named r
      cases i
      case store => exact ⟨stream, following, output, named⟩
      case print => exact ⟨stream, following, by simp [Instr.exec, BitVec.isLt], named⟩
      case jumpIfZero => exact ⟨stream, by dsimp only [Instr.exec]; split <;> assumption, output, named⟩
      case draw => exact ⟨congrArg List.tail stream, following, output, assign _⟩
      all_goals exact ⟨stream, following, output, assign _⟩

theorem run_halted {t T : ℕ} (halted : P.length ≤ (P.run w x [] t).pc) (later : t ≤ T) :
    P.run w x [] T = P.run w x [] t := by
  induction T, later using Nat.le_induction with
  | base => rfl
  | succ T _ ih => simp only [Program.run, ih, List.getElem?_eq_none halted]

theorem Describes.size_le (h : Describes D C) (tame : Tame P C) {s W : ℕ}
    (space : ∀ i, s ≤ i.toNat → C.mem i = 0) (large : sz (P.map code) + s + w ≤ W) :
    sz D ≤ 8 * (W + 1) ^ 2 := by
  obtain ⟨_, _, registers, memory⟩ := D
  obtain ⟨rfl, rfl, hr, hm⟩ := h
  have program := Nat.pow_le_pow_right (n := 2) (by decide) (show sz (P.map code) ≤ W by omega)
  have words := Nat.pow_le_pow_right (n := 2) (by decide) (show w ≤ W by omega)
  have := sz_nat_le (tame.pc.trans_le program)
  have := sz_nat_le (tame.output.trans_le words)
  have := hr.size_le (s := W) (w := W) (P.map fun i => (code i).2.1).toFinset
    (by grw [List.toFinset_card_le, ← large, ← length_le_sz]; simp [add_assoc]) fun r nonzero => by
      obtain ⟨i, mem, rfl⟩ := List.mem_map.1 (tame.named r nonzero)
      exact ⟨List.mem_toFinset.2 (tame.named _ nonzero), (numbers_short mem).1.trans_le program,
        (BitVec.isLt _).trans_le words⟩
  have := hm.size_le (s := W) (w := W) (.range s) (by simp; omega) fun a nonzero => by
    split_ifs at nonzero ⊢ with inside
    · refine ⟨Finset.mem_range.2 (not_le.1 fun far => nonzero ?_), by omega,
        (BitVec.isLt _).trans_le words⟩
      rw [space _ (by rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt inside])]
      rfl
    · exact absurd rfl nonzero
  simp only [sz_pair] at *
  nlinarith

/-- One process simulates every program, for every word length, when it can ask for words. -/
theorem universal :
    SmallSpace fun (p : List InstructionCode × Unary × Unary × ℕ) (X : ℕ → ℕ) (b : Bool) T =>
      ∃ (P : Program) (x : List ℕ) (w s S : ℕ), s ≤ S ∧ p = (P.map code, ⟨S⟩, ⟨w⟩, x.length) ∧
        X = (x.getD · 0) ∧ P.Outputs w x [] [b.toNat] T ∧ P.UsesSpace w x [] s := by
  refine ⟨_, _, inferInstance, simulator, fun p => 8 * (sz p.1 + p.2.1.val + p.2.2.1.val + 1) ^ 2,
    by constructor <;> dsimp only [simulator] <;> pt, Small.poly (by pt), ?_⟩
  rintro _ _ b T ⟨P, x, w, s, S, room, rfl, rfl, ⟨halts, output⟩, space⟩
  refine .mono (t := T) ?_ le_rfl ((Nat.le_succ T).trans (Nat.le_mul_of_pos_right _ (by positivity)))
  refine .of_invariant (fun t D => Describes D (P.run w x [] t))
    ⟨rfl, rfl, .nil fun _ => rfl, .nil fun _ => by simp [Program.run]⟩ ?short ?follows ?answers ?stops
  case short => exact fun t _ D h => h.size_le (tame P w x t) (space t) (by dsimp only; omega)
  case follows =>
    intro t _ D h running
    have inside : (P.run w x [] t).pc < P.length := by simpa [simulator, h.1] using running
    simpa [simulator, Program.run, h.1, inside] using
      next_correct (x := x) h (tame P w x t).stream P[(P.run w x [] t).pc]
  case answers =>
    intro t ht D h halted
    rw [run_halted (by simpa [simulator, h.1] using halted) ht] at output
    cases b <;> simp [simulator, h.2.1, output]
  case stops => exact fun D h => by simpa [simulator, h.1] using halts

/-! ## Reading a word -/

/-- The `w` bits from a given position on are collected one at a time. -/
theorem read_word : SmallSpace fun (p : Unary × ℕ) (X : ℕ → Bool) word _ =>
    word = ∑ i ∈ Finset.range p.1.val, (X (p.2 + i)).toNat * 2 ^ i := by
  refine ⟨ℕ × ℕ, _, inferInstance,
    ⟨fun _ => (0, 0), fun p C => C.1 = p.1.val, fun p C => p.2 + C.1,
      fun p C bit => (C.1 + 1, C.2 + bit.toNat * 2 ^ min C.1 p.1.val), fun _ C => C.2⟩,
    fun p => 4 * p.1.val + 1, by constructor <;> dsimp only <;> pt, Small.poly (by pt), ?_⟩
  rintro ⟨⟨w⟩, first⟩ X _ T rfl
  refine .mono (t := w) ?_ le_rfl (by dsimp only; nlinarith)
  refine .of_invariant
    (fun t C => C.1 = t ∧ C.2 < 2 ^ t ∧ C.2 = ∑ i ∈ Finset.range t, (X (first + i)).toNat * 2 ^ i)
    (by simp) ?_ ?_ ?_ ?_
  · rintro _ ht ⟨t, word⟩ ⟨rfl, short, -⟩
    have := sz_nat_le short
    have := sz_nat_le_self t
    simp only [sz_pair] at *
    omega
  · rintro _ ht ⟨t, word⟩ ⟨rfl, short, sum⟩ -
    dsimp only at *
    rw [min_eq_left ht.le, Finset.sum_range_succ, ← sum]
    exact ⟨rfl, by cases X (first + t) <;> simp [pow_succ] <;> omega, rfl⟩
  · rintro _ - ⟨t, word⟩ ⟨rfl, -, sum⟩ halted
    obtain rfl : t = w := of_decide_eq_true halted
    exact sum
  · exact fun C h => decide_eq_true h.1

theorem simulable : wordRAM.Simulable := by
  -- The parameter: the program with its κ, the space, and the number of input bits.
  let α := (List InstructionCode × Unary) × Unary × ℕ
  let w (p : α) := p.1.2.val * (p.2.2.log2 + 1)
  let words (p : α) := (p.2.2 + w p - 1) / w p
  have program := universal.comp (fun p : α => (p.1.1, p.2.1, ⟨w p⟩, words p + 1))
    (by dsimp only [words, w]; pt)
  have input := read_word.reduce
    (task' := fun (p : α × ℕ) X word _ => ∃ x, X = bitAt x ∧ p.1.2.2 = x.length ∧
      word = (packed (w p.1) x).getD p.2 0)
    (fun p => (⟨w p.1⟩, (p.2 - 1) * w p.1))
    (fun p word => if p.2 = 0 then p.1.2.2 else if p.2 - 1 < words p.1 then word else 0) (fun _ => 0)
    (by dsimp only [w]; pt) (by dsimp only [words, w]; pt) (by pt) (by
      rintro ⟨p, j⟩ _ _ T ⟨x, rfl, length : p.2.2 = _, rfl⟩
      refine ⟨_, T, rfl, ?_, le_rfl⟩
      rcases j with _ | j
      · exact length
      · by_cases inside : j < (x.length + w p - 1) / w p <;>
          simp [packed, Nat.ceilDiv_eq_add_pred_div, words, bitAt, length, inside])
  refine ⟨_, _, inferInstance, fun P : Program × ℕ => (P.1.map code, Unary.mk P.2),
    (program.subroutine input).mono ?_⟩
  rintro _ _ b T ⟨⟨P, κ⟩, x, s, S, room, rfl, rfl, answers⟩
  exact ⟨_, ⟨P, packed _ x, _, s, S, room, by simp [packed, Nat.ceilDiv_eq_add_pred_div, words, w],
    rfl, answers⟩, fun _ => ⟨x, rfl, rfl, rfl⟩⟩

end SatTimeSpace.Words
