import RamLinearTime.InMemory.OnLibrary

/-!
# The library's word RAM on the machine of Definition 4.1

The simulating machine has words of twice the length. With `W` for the number of words of the simulated machine, the input stays in the
cells below `W`, and the simulated memory begins at `W`. The registers 0 to 3 and 5 hold the length of the input, `W`, `W - 1`, 0 and 1,
and register 4 is for intermediate results. Register 6 says whether something has been printed, and register 7 is zero as long as the
output is `[]` or `[1]`. The registers 8 and 9 hold an offset for the addresses of the input and a mask for its entries. The simulated
register `r` is the register `r + 10`. Every instruction becomes four.
-/

namespace RamLinearTime.InMemory

namespace OfLibrary

open Complexity

variable {w V : ℕ}

/-! ## Running a piece of a program -/

def step (p : Program) (c : Config V) : Config V := (p.fetch c).exec c

theorem run_add (p : Program) (x : Input) (r : List ℕ) (s t : ℕ) : p.run V x r (s + t) = (step p)^[t] (p.run V x r s) := by
  induction t with
  | zero => rfl
  | succ t ih => rw [Function.iterate_succ_apply', ← ih]; rfl

theorem iterate_of_halted {p : Program} {c : Config V} (halted : p.fetch c = .accept ∨ p.fetch c = .reject) (t : ℕ) :
    (step p)^[t] c = c :=
  Function.iterate_fixed (by rcases halted with eq | eq <;> rw [step, eq, Instr.exec]) t

/-- The instruction always goes on to the next. -/
def straight : Instr → Bool
  | .const .. | .op .. | .load .. | .store .. | .guess .. => true
  | _ => false

theorem pc_exec {i : Instr} (h : straight i = true) (c : Config V) : (i.exec c).pc = c.pc + 1 := by
  cases i <;> first | rfl | cases h

/-- The list `l` stands in the program at the position `k`. -/
def Placed (p : Program) (k : ℕ) (l : List Instr) : Prop := ∃ front back, p = front ++ l ++ back ∧ front.length = k

theorem Placed.fetch {p : Program} {i : Instr} {l : List Instr} {c : Config V} (h : Placed p c.pc (i :: l)) : p.fetch c = i := by
  obtain ⟨front, back, rfl, eq⟩ := h
  simp [Program.fetch, ← eq]

theorem Placed.tail {p : Program} {k : ℕ} {i : Instr} {l : List Instr} (h : Placed p k (i :: l)) : Placed p (k + 1) l := by
  obtain ⟨front, back, rfl, rfl⟩ := h
  exact ⟨front ++ [i], back, by simp, by simp⟩

theorem Placed.iterate {p : Program} {l : List Instr} {c : Config V} (h : Placed p c.pc l) (lines : l.dropLast.all straight = true) :
    (step p)^[l.length] c = l.foldl (fun c i => i.exec c) c := by
  induction l generalizing c with
  | nil => rfl
  | cons i l ih =>
    rw [List.length_cons, Function.iterate_succ_apply, step, h.fetch, List.foldl_cons]
    rcases l with _ | ⟨j, l⟩
    · rfl
    · rw [List.dropLast_cons_cons, List.all_cons, Bool.and_eq_true] at lines
      exact ih (pc_exec lines.1 c ▸ h.tail) lines.2

/-! ## The compiler -/

def idle : Instr := .const 4 0

/-- An operation, whose result is then cut down to a simulated word. -/
def masked (o : Op) (d a b : ℕ) : List Instr := [.op o (d + 10) (a + 10) (b + 10), .op .and (d + 10) (d + 10) 2, idle, idle]

def operation (d a b : ℕ) : WordRAM.Op → List Instr
  | .add => masked .add d a b
  | .sub => masked .sub d a b
  | .mul => masked .mul d a b
  | .div => masked .div d a b
  | .and => masked .and d a b
  | .or => masked .or d a b
  | .xor => masked .xor d a b
  | .shiftLeft => masked .shiftLeft d a b
  | .shiftRight => masked .shiftRight d a b
  | .mod => [.op .div 4 (a + 10) (b + 10), .op .mul 4 4 (b + 10), .op .sub (d + 10) (a + 10) 4, idle]
  | .less => [.op .add 4 (b + 10) 2, .op .sub 4 4 (a + 10), .op .div (d + 10) 4 1, idle]

/-- The line `k` of the simulated program begins at `position k`. -/
def block (guessing : Bool) (position : ℕ → ℕ) : WordRAM.Instr → List Instr
  | .const d v => [.const (d + 10) v, .op .and (d + 10) (d + 10) 2, idle, idle]
  | .op o d a b => operation d a b o
  | .load d a => [.op .add 4 (a + 10) 1, .load (d + 10) 4, idle, idle]
  | .store a b => [.op .add 4 (a + 10) 1, .store 4 (b + 10), idle, idle]
  | .input d a => [.op .sub 4 (a + 10) 8, .op .and 4 4 2, .load (d + 10) 4, .op .and (d + 10) (d + 10) 9]
  | .length d => [.op .add (d + 10) 0 3, idle, idle, idle]
  | .draw d => [bif guessing then .guess (d + 10) else .const (d + 10) 0, .op .and (d + 10) (d + 10) 2, idle, idle]
  | .print a => [.op .xor 4 (a + 10) 5, .op .or 7 7 4, .op .or 7 7 6, .const 6 1]
  | .jumpIfZero a target => [idle, idle, idle, .branchIfEq (a + 10) 3 (position target)]

theorem length_block (g : Bool) (position : ℕ → ℕ) (i : WordRAM.Instr) : (block g position i).length = 4 := by
  rcases i with _ | ⟨o, _⟩ | _ | _ | _ | _ | _ | _ | _ <;> first | rfl | (cases o <;> rfl)

theorem straight_block (g : Bool) (position : ℕ → ℕ) (i : WordRAM.Instr) : (block g position i).dropLast.all straight = true := by
  cases g <;> rcases i with _ | ⟨o, _⟩ | _ | _ | _ | _ | _ | _ | _ <;> first | rfl | (cases o <;> rfl)

/-- Double until `n` is passed. -/
def doubling : List Instr := [.const 4 1, .branchIfLess 0 4 4, .op .add 4 4 4, .branchIfEq 3 3 1]

/-- Raise to the power `c`. -/
def raising (c : ℕ) : List Instr := .const 1 1 :: (List.replicate c (.op .mul 1 1 4) ++ [.const 5 1, .op .sub 2 1 5])

def position (b : ℕ) (p : WordRAM.Program) (k : ℕ) : ℕ := b + 4 * min k p.length

def closing (k : ℕ) : List Instr := [.branchIfLess 3 7 (k + 3), .branchIfEq 6 3 (k + 3), .accept]

/-- The list `front` prepares the registers. -/
def compile (g : Bool) (front : List Instr) (p : WordRAM.Program) : Program :=
  front ++ p.flatMap (block g (position front.length p)) ++ closing (position front.length p p.length)

theorem length_flatMap (g : Bool) (f : ℕ → ℕ) (l : WordRAM.Program) : (l.flatMap (block g f)).length = 4 * l.length := by
  induction l with
  | nil => rfl
  | cons i l ih => simp [length_block, ih]; omega

variable {front : List Instr}

theorem placed_block {g : Bool} {k : ℕ} {p : WordRAM.Program} (lt : k < p.length) :
    Placed (compile g front p) (position front.length p k) (block g (position front.length p) p[k]) := by
  refine ⟨front ++ (p.take k).flatMap (block g (position front.length p)),
    (p.drop (k + 1)).flatMap (block g (position front.length p)) ++ closing (position front.length p p.length), ?_, ?_⟩
  · have split : p.flatMap (block g (position front.length p)) =
        (p.take k ++ p[k] :: p.drop (k + 1)).flatMap (block g (position front.length p)) := by simp
    rw [compile, split, List.flatMap_append, List.flatMap_cons]
    simp only [List.append_assoc]
  · rw [List.length_append, length_flatMap]
    simp [position]

theorem placed_closing {g : Bool} {p : WordRAM.Program} :
    Placed (compile g front p) (position front.length p p.length) (closing (position front.length p p.length)) :=
  ⟨_, [], (List.append_nil _).symm, by rw [List.length_append, length_flatMap]; simp [position]⟩

theorem length_compile {g : Bool} {p : WordRAM.Program} : (compile g front p).length = position front.length p p.length + 3 := by
  rw [compile, List.length_append, List.length_append, length_flatMap]
  simp [position, closing]

theorem guess_not_mem {d : ℕ} (h : .guess d ∉ front) (p : WordRAM.Program) : .guess d ∉ compile false front p := by
  have (i : WordRAM.Instr) : .guess d ∉ block false (position front.length p) i := by
    rcases i with _ | ⟨o, _⟩ | _ | _ | _ | _ | _ | _ | _ <;> (try cases o) <;> simp [block, operation, masked, idle]
  simp [compile, closing, this, h]

/-! ## Arithmetic on longer words -/

theorem square_le (fits : 2 * w ≤ V) : 2 ^ w * 2 ^ w ≤ 2 ^ V := by
  rw [← pow_add]
  exact Nat.pow_le_pow_right Nat.two_pos (by omega)

theorem double_le (pos : 0 < w) (fits : 2 * w ≤ V) : 2 ^ w + 2 ^ w ≤ 2 ^ V := by
  rw [← two_mul, ← pow_succ']
  exact Nat.pow_le_pow_right Nat.two_pos (by omega)

theorem toNat_mask {z m : BitVec V} (mask : m.toNat = 2 ^ w - 1) : (z &&& m).toNat = z.toNat % 2 ^ w := by
  rw [BitVec.toNat_and, mask, Nat.and_two_pow_sub_one_eq_mod]

theorem eval_mod (le : w ≤ V) (o : Op) {a b : BitVec w} {a' b' : BitVec V} (ha : a'.toNat = a.toNat) (hb : b'.toNat = b.toNat) :
    (o.eval a' b').toNat % 2 ^ w = (o.library.eval a b).toNat := by
  have dvd : 2 ^ w ∣ 2 ^ V := pow_dvd_pow 2 le
  have word {n : ℕ} {v : BitVec w} (eq : n = v.toNat) : n % 2 ^ w = v.toNat := by rw [eq, Nat.mod_eq_of_lt v.isLt]
  cases o <;> simp only [Op.eval, Op.library, WordRAM.Op.eval]
  · rw [BitVec.toNat_add, BitVec.toNat_add, Nat.mod_mod_of_dvd _ dvd, ha, hb]
  · rw [BitVec.toNat_sub, BitVec.toNat_sub, Nat.mod_mod_of_dvd _ dvd, ha, hb]
    obtain ⟨k, eq⟩ := dvd
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (n := k) (by rintro rfl; simp at eq)
    have := b.isLt
    rw [eq, show 2 ^ w * (k + 1) - b.toNat + a.toNat = 2 ^ w - b.toNat + a.toNat + 2 ^ w * k by rw [Nat.mul_add_one]; omega,
      Nat.add_mul_mod_self_left]
  · rw [BitVec.toNat_mul, BitVec.toNat_mul, Nat.mod_mod_of_dvd _ dvd, ha, hb]
  · exact word (by rw [BitVec.toNat_udiv, BitVec.toNat_udiv, ha, hb])
  · rw [BitVec.toNat_shiftLeft, BitVec.toNat_shiftLeft, Nat.mod_mod_of_dvd _ dvd, ha, hb]
  · exact word (by rw [BitVec.toNat_ushiftRight, BitVec.toNat_ushiftRight, ha, hb])
  · exact word (by rw [BitVec.toNat_and, BitVec.toNat_and, ha, hb])
  · exact word (by rw [BitVec.toNat_or, BitVec.toNat_or, ha, hb])
  · exact word (by rw [BitVec.toNat_xor, BitVec.toNat_xor, ha, hb])

theorem toNat_add_of_lt {a b : BitVec V} (lt : a.toNat + b.toNat < 2 ^ V) : (a + b).toNat = a.toNat + b.toNat := by
  rw [BitVec.toNat_add, Nat.mod_eq_of_lt lt]

theorem toNat_remainder (a b : BitVec V) : (a - a / b * b).toNat = a.toNat % b.toNat := by
  have le := Nat.div_mul_le_self a.toNat b.toNat
  have product : (a / b * b).toNat = a.toNat / b.toNat * b.toNat := by
    rw [BitVec.toNat_mul, BitVec.toNat_udiv, Nat.mod_eq_of_lt (le.trans_lt a.isLt)]
  rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, product]; exact le), product, Nat.mod_eq_sub, mul_comm]

theorem toNat_less {a b m W : BitVec V} (room : 2 ^ w + 2 ^ w ≤ 2 ^ V) (ha : a.toNat < 2 ^ w) (hb : b.toNat < 2 ^ w)
    (mask : m.toNat = 2 ^ w - 1) (words : W.toNat = 2 ^ w) : ((b + m - a) / W).toNat = if a.toNat < b.toNat then 1 else 0 := by
  have sum : (b + m).toNat = b.toNat + m.toNat := toNat_add_of_lt (by omega)
  rw [BitVec.toNat_udiv, BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; omega), sum, mask, words]
  split_ifs
  exacts [Nat.div_eq_of_lt_le (by omega) (by omega), Nat.div_eq_of_lt (by omega)]

/-! ## The simulation -/

/-- The configuration `c'` stands for `c`. The entry `a` of the input `z` is in the lowest `ρ` bits of the cell `a - offset`. -/
structure Follows (g : Bool) (z : List ℕ) (offset : BitVec w) (ρ : ℕ) (c : WordRAM.Config w) (c' : Config V) : Prop where
  length : (c'.reg 0).toNat = z.length % 2 ^ w
  words : (c'.reg 1).toNat = 2 ^ w
  mask : (c'.reg 2).toNat = 2 ^ w - 1
  zero : (c'.reg 3).toNat = 0
  one : (c'.reg 5).toNat = 1
  printed : (c'.reg 6).toNat = if c.output = [] then 0 else 1
  wrong : (c'.reg 7).toNat = 0 ↔ c.output = [] ∨ c.output = [1]
  shift : (c'.reg 8).toNat = offset.toNat
  cut : (c'.reg 9).toNat = 2 ^ ρ - 1
  reg : ∀ r, (c'.reg (r + 10)).toNat = (c.reg r).toNat
  input : ∀ i a, i.toNat = (a - offset).toNat → (c'.mem i).toNat % 2 ^ ρ = z.getD a.toNat 0 % 2 ^ w
  mem : ∀ i a, i.toNat = a.toNat + 2 ^ w → (c'.mem i).toNat = (c.mem a).toNat
  stream : c'.guesses = c.stream
  silent : g = false → c.stream = []

variable {g : Bool} {z : List ℕ} {offset : BitVec w} {ρ : ℕ} {c : WordRAM.Config w} {c' c'' : Config V}

/-- A block that writes one simulated register. -/
theorem Follows.assign (h : Follows g z offset ρ c c') {d : ℕ} {v : BitVec w} {s : List ℕ} (mem : c''.mem = c'.mem)
    (others : ∀ r, r ≠ 4 → r ≠ d + 10 → c''.reg r = c'.reg r) (value : (c''.reg (d + 10)).toNat = v.toNat) (stream : c''.guesses = s)
    (silent : g = false → s = []) : Follows g z offset ρ { c.assign d v with stream := s } c'' := by
  have low (r) (lt : r < 10) (ne : r ≠ 4) : c''.reg r = c'.reg r := others r ne (by omega)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun r => ?_, mem ▸ h.input, mem ▸ h.mem, stream, silent⟩
  on_goal 10 =>
    rcases eq_or_ne r d with rfl | ne
    · simpa [WordRAM.Config.assign] using value
    · simpa [WordRAM.Config.assign, ne, others (r + 10) (by omega) (by omega)] using h.reg r
  all_goals rw [low _ (by omega) (by omega)]
  exacts [h.length, h.words, h.mask, h.zero, h.one, h.printed, h.wrong, h.shift, h.cut]

theorem Follows.block (h : Follows g z offset ρ c c') (pos : 0 < w) (fits : 2 * w ≤ V) (f : ℕ → ℕ)
    (i : WordRAM.Instr) : Follows g z offset ρ (i.exec z c) ((block g f i).foldl (fun c i => i.exec c) c') := by
  have le : w ≤ V := by omega
  have dvd : 2 ^ w ∣ 2 ^ V := pow_dvd_pow 2 le
  have room := double_le pos fits
  have address (a : ℕ) : (c'.reg (a + 10) + c'.reg 1).toNat = (c.reg a).toNat + 2 ^ w := by
    have := (c.reg a).isLt
    rw [toNat_add_of_lt (by rw [h.reg, h.words]; omega), h.reg, h.words]
  have cut (o : Op) (d a b : ℕ) : Follows g z offset ρ (c.assign d (o.library.eval (c.reg a) (c.reg b)))
      ((masked o d a b).foldl (fun c i => i.exec c) c') := by
    refine h.assign rfl (fun r _ _ => ?_) ?_ h.stream h.silent
    · simp [masked, idle, Instr.exec, Config.assign, *]
    · simpa [masked, idle, Instr.exec, Config.assign, Op.eval, -BitVec.toNat_and, toNat_mask h.mask] using
        eval_mod le o (h.reg a) (h.reg b)
  cases i with
  | const d v =>
    refine h.assign rfl (fun r _ _ => ?_) ?_ h.stream h.silent
    · simp [OfLibrary.block, idle, Instr.exec, Config.assign, *]
    · simp [OfLibrary.block, idle, Instr.exec, Config.assign, Op.eval, -BitVec.toNat_and, toNat_mask h.mask, Nat.mod_mod_of_dvd _ dvd]
  | op o d a b =>
    cases o
    case mod =>
      refine h.assign rfl (fun r _ _ => ?_) ?_ h.stream h.silent
      · simp [OfLibrary.block, operation, idle, Instr.exec, Config.assign, *]
      · simpa [OfLibrary.block, operation, idle, Instr.exec, Config.assign, Op.eval, WordRAM.Op.eval, -BitVec.toNat_sub, ← h.reg] using
          toNat_remainder (c'.reg (a + 10)) (c'.reg (b + 10))
    case less =>
      refine h.assign rfl (fun r _ _ => ?_) ?_ h.stream h.silent
      · simp [OfLibrary.block, operation, idle, Instr.exec, Config.assign, *]
      · have := toNat_less room (h.reg a ▸ (c.reg a).isLt) (h.reg b ▸ (c.reg b).isLt) h.mask h.words
        rw [h.reg, h.reg] at this
        simp only [WordRAM.Op.eval, BitVec.lt_def, apply_ite BitVec.toNat]
        simpa [OfLibrary.block, operation, idle, Instr.exec, Config.assign, Op.eval, -BitVec.toNat_udiv,
          Nat.mod_eq_of_lt (Nat.one_lt_two_pow pos.ne')] using this
    exacts [cut .add .., cut .sub .., cut .mul .., cut .div .., cut .and .., cut .or .., cut .xor .., cut .shiftLeft ..,
      cut .shiftRight ..]
  | load d a =>
    refine h.assign rfl (fun r _ _ => ?_) ?_ h.stream h.silent
    · simp [OfLibrary.block, idle, Instr.exec, Config.assign, *]
    · simpa [OfLibrary.block, idle, Instr.exec, Config.assign, Op.eval] using h.mem _ _ (address a)
  | input d a =>
    refine h.assign rfl (fun r _ _ => ?_) ?_ h.stream h.silent
    · simp [OfLibrary.block, idle, Instr.exec, Config.assign, *]
    · have cell := h.input ((c'.reg (a + 10) - c'.reg 8) &&& c'.reg 2) (c.reg a)
        ((toNat_mask h.mask).trans (eval_mod le .sub (h.reg a) h.shift))
      simpa [OfLibrary.block, Instr.exec, Config.assign, Op.eval, -BitVec.toNat_and, toNat_mask h.cut] using cell
  | length d =>
    refine h.assign rfl (fun r _ _ => ?_) ?_ h.stream h.silent
    · simp [OfLibrary.block, idle, Instr.exec, Config.assign, *]
    · simp [OfLibrary.block, idle, Instr.exec, Config.assign, Op.eval, h.length, h.zero,
        Nat.mod_eq_of_lt (show z.length % 2 ^ w < 2 ^ V by have := Nat.mod_lt z.length (Nat.two_pow_pos w); omega)]
  | draw d =>
    cases g
    · have none := h.silent rfl
      refine h.assign rfl (fun r _ _ => ?_) ?_ (h.stream.trans (by simp [none])) fun _ => by simp [none]
      · simp [OfLibrary.block, idle, Instr.exec, Config.assign, *]
      · simp [OfLibrary.block, idle, Instr.exec, Config.assign, Op.eval, none]
    · refine h.assign rfl (fun r _ _ => ?_) ?_ (congrArg List.tail h.stream) nofun
      · simp [OfLibrary.block, idle, Instr.exec, Config.assign, *]
      · simp [OfLibrary.block, idle, Instr.exec, Config.assign, Op.eval, -BitVec.toNat_and, toNat_mask h.mask, Nat.mod_mod_of_dvd _ dvd,
          h.stream]
  | store a b =>
    have kept (r) (ne : r ≠ 4) : ((OfLibrary.block g f (.store a b)).foldl (fun c i => i.exec c) c').reg r = c'.reg r := by
      simp [OfLibrary.block, idle, Instr.exec, Config.assign, ne]
    have mem : ((OfLibrary.block g f (.store a b)).foldl (fun c i => i.exec c) c').mem =
        Function.update c'.mem (c'.reg (a + 10) + c'.reg 1) (c'.reg (b + 10)) := by
      simp [OfLibrary.block, idle, Instr.exec, Config.assign, Op.eval]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun r => ?_, fun i j eq => ?_, fun i j eq => ?_, h.stream, h.silent⟩
    on_goal 11 => rw [mem, Function.update_of_ne (by rintro rfl; have := (j - offset).isLt; rw [address] at eq; omega), h.input i j eq]
    on_goal 11 =>
      rw [mem, Function.update_apply]
      simp only [WordRAM.Instr.exec, ← BitVec.toNat_inj, eq, address, Nat.add_right_cancel_iff]
      split_ifs
      exacts [h.reg b, h.mem i j eq]
    all_goals rw [kept _ (by omega)]
    exacts [h.length, h.words, h.mask, h.zero, h.one, h.printed, h.wrong, h.shift, h.cut, h.reg r]
  | print a =>
    have kept (r) (_ : r ≠ 4) (_ : r ≠ 6) (_ : r ≠ 7) :
        ((OfLibrary.block g f (.print a)).foldl (fun c i => i.exec c) c').reg r = c'.reg r := by
      simp [OfLibrary.block, Instr.exec, Config.assign, *]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun r => ?_, h.input, h.mem, h.stream, h.silent⟩
    on_goal 6 => simp [OfLibrary.block, Instr.exec, Config.assign, WordRAM.Instr.exec, BitVec.toNat_one (show 0 < V by omega)]
    on_goal 6 =>
      have wrong := h.wrong
      simp only [OfLibrary.block, Instr.exec, Config.assign, WordRAM.Instr.exec, List.foldl, Op.eval]
      simp [h.reg, h.one, h.printed, h.wrong]
      rcases c.output with _ | ⟨_, _ | _⟩ <;> simp
    all_goals rw [kept _ (by omega) (by omega) (by omega)]
    exacts [h.length, h.words, h.mask, h.zero, h.one, h.shift, h.cut, h.reg r]
  | jumpIfZero a target =>
    have kept (r) (ne : r ≠ 4) : ((OfLibrary.block g f (.jumpIfZero a target)).foldl (fun c i => i.exec c) c').reg r = c'.reg r := by
      simp [OfLibrary.block, idle, Instr.exec, Config.assign, ne]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun r => ?_, h.input, h.mem, h.stream, h.silent⟩
    all_goals rw [kept _ (by omega)]
    exacts [h.length, h.words, h.mask, h.zero, h.one, h.printed, h.wrong, h.shift, h.cut, h.reg r]

theorem Follows.pc_block (h : Follows g z offset ρ c c') {k : ℕ} {p : WordRAM.Program} (lt : c.pc < p.length)
    (pc : c'.pc = position k p c.pc) (i : WordRAM.Instr) :
    ((OfLibrary.block g (position k p) i).foldl (fun c i => i.exec c) c').pc = position k p (i.exec z c).pc := by
  have next : c'.pc + 1 + 1 + 1 + 1 = position k p (c.pc + 1) := by rw [pc, position, position]; omega
  cases i with
  | op o => cases o <;> exact next
  | draw => cases g <;> exact next
  | jumpIfZero a target =>
    have test : c'.reg (a + 10) = c'.reg 3 ↔ c.reg a = 0 := by rw [← BitVec.toNat_inj, ← BitVec.toNat_inj, h.reg, h.zero]; rfl
    simp only [OfLibrary.block, idle, Instr.exec, Config.assign, List.foldl, WordRAM.Instr.exec]
    simp only [ne_eq, Nat.reduceEqDiff, not_false_eq_true, Function.update_of_ne, test, apply_ite (position k p), next]
  | _ => exact next

/-- The start `c`, but for the position and the register 4. -/
def early (c : Config V) (pc : ℕ) (v : BitVec V) : Config V := { c with pc, reg := Function.update c.reg 4 v }

theorem step_compare {p : Program} (placed : Placed p 0 doubling) (c : Config V) (v : BitVec V) :
    step p (early c 1 v) = early c (if c.reg 0 < v then 4 else 2) v := by
  rw [step, Placed.fetch (c := early c 1 v) placed.tail]
  simp [Instr.exec, early]

theorem step_double {p : Program} (placed : Placed p 0 doubling) (c : Config V) (v : BitVec V) :
    (step p)^[2] (early c 2 v) = early c 1 (v + v) :=
  (Placed.iterate (c := early c 2 v) placed.tail.tail rfl).trans (by simp [Instr.exec, early, Config.assign, Op.eval])

/-- After `j` rounds of doubling. -/
theorem iterate_doubling {p : Program} (placed : Placed p 0 doubling) {n : ℕ} (pos : n ≠ 0) (start : c'.pc = 0)
    (length : (c'.reg 0).toNat = n) (long : n.log2 + 1 < V) {j : ℕ} (le : j ≤ n.log2 + 1) :
    (step p)^[3 * j + 1] c' = early c' 1 (.ofNat V (2 ^ j)) := by
  induction j with
  | zero =>
    change (p.fetch c').exec c' = _
    rw [Placed.fetch (c := c') (start ▸ placed)]
    simp [Instr.exec, Config.assign, early, start]
  | succ j ih =>
    have below : 2 ^ j ≤ n := (Nat.le_log2 pos).1 (by omega)
    have stays : ¬ c'.reg 0 < .ofNat V (2 ^ j) := by
      rw [BitVec.lt_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.pow_lt_pow_right Nat.one_lt_two (by omega))]
      omega
    rw [show 3 * (j + 1) + 1 = 3 + (3 * j + 1) by omega, Function.iterate_add_apply, ih (by omega), Function.iterate_succ_apply,
      step_compare placed, ite_eq_right stays, step_double placed, pow_succ, mul_two, BitVec.ofNat_add]

/-- The preparation takes `O(log n)` steps. -/
theorem iterate_front {p : WordRAM.Program} {l : List Instr} (lines : l.all straight = true) {e n : ℕ} (count : l.length = e) (pos : n ≠ 0)
    (start : c'.pc = 0) (length : (c'.reg 0).toNat = n) (long : n.log2 + 1 < V) :
    (step (compile g (doubling ++ l) p))^[e + (3 * (n.log2 + 1) + 1 + 1)] c' =
      l.foldl (fun c i => i.exec c) (early c' 4 (.ofNat V (2 ^ (n.log2 + 1)))) := by
  have placed : Placed (compile g (doubling ++ l) p) 0 doubling :=
    ⟨[], _, by rw [compile, List.append_assoc, List.append_assoc]; rfl, rfl⟩
  have leaves : c'.reg 0 < .ofNat V (2 ^ (n.log2 + 1)) := by
    rw [BitVec.lt_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.pow_lt_pow_right Nat.one_lt_two long), length]
    exact Nat.lt_log2_self
  rw [Function.iterate_add_apply, Function.iterate_succ_apply', iterate_doubling placed pos start length long le_rfl,
    step_compare placed, ite_eq_left leaves]
  exact count ▸ Placed.iterate ⟨doubling, _, by rw [compile, List.append_assoc], rfl⟩
    (List.all_eq_true.2 fun i mem => List.all_eq_true.1 lines i (List.mem_of_mem_dropLast mem))

theorem foldl_replicate {d : ℕ} (ne : 4 ≠ d) (k : ℕ) (c : Config V) :
    (List.replicate k (Instr.op .mul d d 4)).foldl (fun c i => i.exec c) c =
      { c with pc := c.pc + k, reg := Function.update c.reg d (c.reg d * c.reg 4 ^ k) } := by
  induction k generalizing c with
  | zero => simp
  | succ k ih =>
    rw [List.replicate_succ, List.foldl_cons, ih]
    simp [Instr.exec, Config.assign, Op.eval, pow_succ', mul_assoc, Nat.add_assoc, Nat.add_comm 1, ne]

theorem ofNat_two_pow_pow (l k : ℕ) : BitVec.ofNat V (2 ^ l) ^ k = .ofNat V (2 ^ (k * l)) := by
  rw [mul_comm, pow_mul]
  exact (Nat.cast_pow (α := BitVec V) ..).symm

variable {p : WordRAM.Program} {r : List ℕ}

/-- Without further arguments, the input is read as it stands. -/
theorem follows_start {k : ℕ} {x : Input} (pos : 0 < k) (word : w = k * (x.length.log2 + 1)) (fits : 2 * w ≤ V)
    (silent : g = false → r = []) :
    let front := doubling ++ (raising k ++ [.op .or 9 2 2])
    let c' := (step (compile g front p))^[k + 4 + (3 * (x.length.log2 + 1) + 1 + 1)] ((compile g front p).run V x r 0)
    Follows g x.entries 0 w (p.run w x.entries r 0) c' ∧ c'.pc = front.length := by
  have two : 2 ≤ x.length := x.two_le
  have bits : x.length.log2 + 1 ≤ w := word ▸ Nat.le_mul_of_pos_left _ pos
  have short : x.length < 2 ^ w := Nat.lt_log2_self.trans_le (Nat.pow_le_pow_right Nat.two_pos bits)
  have room := double_le (show 0 < w by omega) fits
  have words : (BitVec.ofNat V (2 ^ w)).toNat = 2 ^ w := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have one : (1#V).toNat = 1 := BitVec.toNat_one (by omega)
  have mask : (BitVec.ofNat V (2 ^ w) - 1#V).toNat = 2 ^ w - 1 := by
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; omega), words, one]
  have length : (BitVec.ofNat V x.length).toNat = x.length := Nat.mod_eq_of_lt (by omega)
  intro front c'
  have raised : c' = _ := iterate_front (by simp [raising, straight]) (by simp [raising]) (by omega) rfl length (by omega)
  rw [raised]
  simp only [raising, List.foldl_append, List.foldl_cons, List.foldl_nil, foldl_replicate (d := 1) (by omega)]
  simp only [Instr.exec, Config.assign, early, WordRAM.Program.run, Program.run, Op.eval, ne_eq, Nat.reduceEqDiff,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ofNat_two_pow_pow, ← word, BitVec.one_mul, BitVec.or_self]
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun j => ?_, fun i a eq => ?_, fun i a eq => ?_, rfl, silent⟩,
    by simp [front, doubling, raising]; omega⟩
  · simpa [Nat.mod_eq_of_lt short] using length
  · simpa using words
  · simpa using mask
  · simp
  · simpa using one
  · simp
  · simp
  · simp
  · simpa using mask
  · simp
  · rw [sub_zero] at eq
    simp only [BitVec.toNat_ofNat, eq, Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 (show w ≤ V by omega))]
  · simp [show x.entries.length ≤ i.toNat by change x.length ≤ _; omega]

/-- Each step takes four steps, or none if the simulated machine has halted. -/
theorem exists_follows (pos : 0 < w) (fits : 2 * w ≤ V) (start : Follows g z offset ρ (p.run w z r 0) c') (pc : c'.pc = front.length)
    (t : ℕ) : ∃ s ≤ 4 * t, Follows g z offset ρ (p.run w z r t) ((step (compile g front p))^[s] c') ∧
      ((step (compile g front p))^[s] c').pc = position front.length p (p.run w z r t).pc := by
  induction t with
  | zero => exact ⟨0, le_rfl, start, by simpa [position, WordRAM.Program.run] using pc⟩
  | succ t ih =>
    obtain ⟨s, le, follows, pc⟩ := ih
    rw [WordRAM.Program.run_succ, WordRAM.Program.next]
    rcases Nat.lt_or_ge (p.run w z r t).pc p.length with lt | ge
    · refine ⟨4 + s, by omega, ?_⟩
      rw [List.getElem?_eq_getElem lt, Function.iterate_add_apply, ← length_block g (position front.length p) p[(p.run w z r t).pc],
        Placed.iterate (pc ▸ placed_block lt) (straight_block ..)]
      exact ⟨follows.block pos fits .., follows.pc_block lt pc _⟩
    · rw [List.getElem?_eq_none ge]
      exact ⟨s, by omega, follows, pc⟩

/-- Two more steps give the verdict. -/
theorem Follows.closing (h : Follows g z offset ρ c c') (pc : c'.pc = position front.length p p.length) :
    (compile g front p).fetch ((step (compile g front p))^[2] c') = if c.output = [1] then .accept else .reject := by
  have placed : Placed (compile g front p) c'.pc (OfLibrary.closing (position front.length p p.length)) := by
    rw [pc]
    exact placed_closing
  have outside {c : Config V} (eq : c.pc = position front.length p p.length + 3) : (compile g front p).fetch c = .reject := by
    simp [Program.fetch, eq, ← length_compile (g := g)]
  have wrong : c'.reg 3 < c'.reg 7 ↔ ¬ (c.output = [] ∨ c.output = [1]) := by rw [BitVec.lt_def, h.zero, ← h.wrong]; omega
  have silent : c'.reg 6 = c'.reg 3 ↔ c.output = [] := by rw [← BitVec.toNat_inj, h.zero, h.printed]; simp
  change (compile g front p).fetch (step _ (step _ c')) = _
  rw [step.eq_1 _ c', placed.fetch, Instr.exec]
  by_cases good : c.output = [] ∨ c.output = [1]
  · rw [ite_eq_right (wrong.not_left.2 good), step, Placed.fetch (c := ⟨c'.pc + 1, _, _, _⟩) placed.tail, Instr.exec]
    rcases good with eq | eq
    · rw [ite_eq_left (silent.2 eq), outside rfl, ite_eq_right (by simp [eq])]
    · rw [ite_eq_right (mt silent.1 (by simp [eq])), ite_eq_left eq]
      exact Placed.fetch (c := ⟨c'.pc + 1 + 1, _, _, _⟩) placed.tail.tail
  · rw [ite_eq_left (wrong.2 good), step, outside (c := ⟨_ + 3, _, _, _⟩) rfl, Instr.exec, outside rfl, ite_eq_right fun eq => good (.inr eq)]

/-- Once it is prepared, the compiled program gives the verdict of `p`. -/
theorem Follows.verdict (pos : 0 < w) (fits : 2 * w ≤ V) (start : Follows g z offset ρ (p.run w z r 0) c') (pc : c'.pc = front.length)
    {y : List ℕ} {t s : ℕ} (out : p.Outputs w z r y t) (late : 4 * t + 2 ≤ s) :
    (compile g front p).fetch ((step (compile g front p))^[s] c') = if y = [1] then .accept else .reject := by
  obtain ⟨halted, rfl⟩ := out
  obtain ⟨s₀, le, follows, pc⟩ := exists_follows pos fits start pc t
  have verdict := follows.closing (pc.trans (by rw [position, position, min_eq_right halted, min_self]))
  rw [← Function.iterate_add_apply] at verdict
  obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le' (show 2 + s₀ ≤ s by omega)
  rw [Function.iterate_add_apply, iterate_of_halted (by rw [verdict]; split_ifs <;> simp), verdict]

end OfLibrary

open OfLibrary

/-- **The machine of Definition 4.1 simulates the library's.** It need not guess if nothing is drawn. -/
theorem exists_simulator (M : Complexity.WordRAM.Machine) (guessing : Bool) : ∃ (M' : Machine) (K : ℕ),
    (guessing = false → ∀ d, .guess d ∉ M'.program) ∧ ∀ (x : Input) (r y : List ℕ) (t : ℕ), (guessing = false → r = []) →
      M.program.Outputs (M.wordLength x.entries) x.entries r y t →
        ∀ s, K * (t + x.length.log2 + 1) ≤ s → M'.after x r s = if y = [1] then .accept else .reject := by
  refine ⟨⟨compile guessing (doubling ++ (raising (M.factor + 1) ++ [.op .or 9 2 2])) M.program, 2 * M.factor + 1⟩, M.factor + 12,
    by rintro rfl d; exact guess_not_mem (by simp [doubling, raising]) _, fun x r y t silent out s late => ?_⟩
  have word : M.wordLength x.entries = (M.factor + 1) * (x.length.log2 + 1) := by
    rw [Complexity.WordRAM.Machine.wordLength, x.scale_eq]
  have fits : 2 * M.wordLength x.entries ≤ (2 * M.factor + 1 + 1) * (x.length.log2 + 1) := by rw [word]; exact le_of_eq (by ring)
  obtain ⟨follows, pc⟩ := follows_start (p := M.program) M.factor.succ_pos word fits silent
  obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le' (show M.factor + 1 + 4 + (3 * (x.length.log2 + 1) + 1 + 1) + (4 * t + 2) ≤ s by
    nlinarith [Nat.zero_le (M.factor * (t + x.length.log2))])
  have := follows.verdict (by rw [word]; positivity) fits pc out (Nat.le_add_left _ u)
  rw [← Function.iterate_add_apply, ← run_add] at this
  rw [Machine.after, ← this]
  congr 2
  omega

theorem Decides.of_library {M : Complexity.WordRAM.Machine} {L : Language} {T : ℕ → ℕ} (h : RamLinearTime.Decides M L T) :
    ∃ (M' : Machine) (K : ℕ), ∀ T' : ℕ → ℕ, (∀ n, 2 ≤ n → K * (T n + n.log2 + 1) ≤ T' n) → Decides M' L T' := by
  obtain ⟨M', K, deterministic, simulates⟩ := exists_simulator M false
  refine ⟨M', K, fun T' le => ⟨deterministic rfl, fun x => ?_⟩⟩
  rw [simulates x [] _ _ (fun _ => rfl) (h x) _ (le _ x.two_le)]
  by_cases mem : x ∈ L <;> simp [verdict, mem]

theorem linear_time (K K' : ℕ) {n : ℕ} (two : 2 ≤ n) : K' * (K * n + n.log2 + 1) ≤ K' * (K + 2) * n := by
  rw [mul_assoc, add_mul]
  exact Nat.mul_le_mul_left _ (by have := n.log2_le_self; omega)

theorem Easy.of_library {L : Language} : RamLinearTime.Easy L → Easy L := by
  rintro ⟨M, T, decides, small⟩
  obtain ⟨M', K, h⟩ := Decides.of_library decides
  refine ⟨M', fun n => K * (T n + 2 * n), h _ fun n two => Nat.mul_le_mul_left K ?_, (Small.add small (small_id.const_mul 2)).const_mul K⟩
  have := n.log2_le_self
  omega

theorem subset_DTIME : (RamLinearTime.DTIME fun n => n) ⊆ DTIME fun n => n := by
  rintro L ⟨M, K, decides⟩
  obtain ⟨M', K', h⟩ := Decides.of_library decides
  exact ⟨M', K' * (K + 2), h _ fun _ => linear_time K K'⟩

theorem subset_NTIME : (RamLinearTime.NTIME fun n => n) ⊆ NTIME fun n => n := by
  rintro L ⟨M, K, accepts⟩
  obtain ⟨M', K', -, simulates⟩ := exists_simulator M true
  refine ⟨M', K' * (K + 2), fun x => ?_⟩
  obtain ⟨halts, iff⟩ := accepts x
  have after (r y) (out) := simulates x r y _ nofun out _ (linear_time K K' x.two_le)
  refine ⟨fun r => ?_, iff.trans (exists_congr fun r => ⟨fun out => after r _ out, fun accepted => ?_⟩)⟩
  · obtain ⟨y, out⟩ := halts r
    rw [after r y out]
    split_ifs <;> simp
  · obtain ⟨y, out⟩ := halts r
    rw [after r y out] at accepted
    split_ifs at accepted with eq
    exact eq ▸ out

end RamLinearTime.InMemory
