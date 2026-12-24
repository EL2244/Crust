import SatTimeSpace.Programs.OtherExamples
import SatTimeSpace.Programs.RAMExamples
import SatTimeSpace.Models.RAM
import SatTimeSpace.Models.WordRAM
/-!
# The word RAM does what the RAM does with short words

The registers of the RAM are kept in the memory, and each instruction becomes a block of 20.
-/
namespace SatTimeSpace.Programs
namespace Words
open Complexity.WordRAM

/-! ## The translation

Registers 0 to 3 hold 0, 1, the length of the input and the length of a word. -/

/-- The word length is recovered from the number of words, as in `middleBit`. -/
def prologue : Program :=
  [.const 1 1, .input 2 0, .length 3, .op .sub 3 3 1, .op .sub 4 2 1, .op .div 4 4 3, .op .add 3 4 1]

def address (d : ℕ) : RAM.Operand → Program
  | .direct r => [.const d r, .const d r]
  | .indirect r => [.const d r, .load d d]

/-- Register 4 becomes the result of the operation on the registers 4 and 5. -/
def operate : RAM.Operation → Program
  | .add => [.op .add 4 4 5]
  | .sub => [.op .less 7 5 4, .op .sub 4 4 5, .op .mul 4 4 7]
  | .mul => [.op .mul 4 4 5]
  | .div => [.op .div 4 4 5]
  | .shl => [.op .shiftLeft 4 4 5]
  | .shr => [.op .shiftRight 4 4 5]
  | .and => [.op .and 4 4 5]
  | .or => [.op .or 4 4 5]
  | .xor => [.op .xor 4 4 5]

/-- Register 4 becomes the input bit at the position that it holds, or 2. -/
def readBit : Program :=
  [.op .less 7 4 2, .op .div 8 4 3, .op .add 8 8 1, .input 8 8, .op .mod 4 4 3, .op .shiftRight 8 8 4,
    .op .and 8 8 1, .op .add 5 1 1, .op .sub 8 5 8, .op .mul 8 8 7, .op .sub 4 5 8]

/-- Fetch two operands and an address, compute, and fill up to 19 instructions. -/
def body (dst a b : RAM.Operand) (compute : Program) : Program :=
  address 4 a ++ .load 4 4 :: address 5 b ++ .load 5 5 :: address 6 dst ++ compute ++
    List.replicate (11 - compute.length) (.const 9 0)

/-- The first 19 instructions of a block, and the last one. -/
def block (stop : ℕ) : RAM.Instruction → Program × Instr
  | .const dst c => (body dst dst dst [.const 4 c], .store 6 4)
  | .bin op dst a b => (body dst a b (operate op), .store 6 4)
  | .read dst a => (body dst a a readBit, .store 6 4)
  | .length dst => (body dst dst dst [.op .add 4 2 0], .store 6 4)
  | .jumpIfZero a target => (body a a a [], .jumpIfZero 4 (7 + 20 * target))
  | .halt b => (.const 4 b.toNat :: .print 4 :: List.replicate 17 (.const 9 0), .jumpIfZero 0 stop)

def translate (P : List RAM.Instruction) : Program :=
  prologue ++ P.flatMap fun i => (block (7 + 20 * P.length) i).1 ++ [(block (7 + 20 * P.length) i).2]

/-! ## Code without jumps and stores -/

def Plain : Instr → Bool
  | .store .. | .jumpIfZero .. => false
  | _ => true

variable {w : ℕ} {y : List ℕ} {Q : Program} {t stop : ℕ}

def after (y : List ℕ) (code : Program) (D : Config w) : Config w := code.foldl (fun D i => i.exec y D) D

theorem block_plain (i : RAM.Instruction) :
    (block stop i).1.length = 19 ∧ (block stop i).1.all Plain := by
  rcases i with ⟨_ | _, _⟩ | ⟨op, _ | _, _ | _, _ | _⟩ | ⟨_ | _, _ | _⟩ | (_ | _) | ⟨_ | _, _⟩ | _ <;>
    (try cases op) <;> exact ⟨rfl, rfl⟩

theorem run_plain {code : Program} (plain : code.all Plain)
    (there : ∀ j < code.length, Q[(Q.run w y [] t).pc + j]? = code[j]?) :
    Q.run w y [] (t + code.length) = after y code (Q.run w y [] t) ∧
      (Q.run w y [] (t + code.length)).pc = (Q.run w y [] t).pc + code.length ∧
      ∀ j ≤ code.length, (Q.run w y [] (t + j)).mem = (Q.run w y [] t).mem := by
  induction code generalizing t with
  | nil => exact ⟨rfl, rfl, fun j hj => by rw [Nat.le_zero.1 hj, add_zero]⟩
  | cons i code ih =>
    rw [List.all_cons, Bool.and_eq_true] at plain
    have next : Q.run w y [] (t + 1) = i.exec y (Q.run w y [] t) := by
      simpa [Program.run] using by rw [show Q[(Q.run w y [] t).pc]? = some i from there 0 (by simp)]
    have same : (Q.run w y [] (t + 1)).pc = (Q.run w y [] t).pc + 1 ∧
        (Q.run w y [] (t + 1)).mem = (Q.run w y [] t).mem := by
      rw [next]
      cases i <;> first | exact ⟨rfl, rfl⟩ | exact absurd plain.1 nofun
    obtain ⟨result, pc, mem⟩ := ih (t := t + 1) plain.2 fun j hj => by
      rw [same.1, add_assoc, add_comm 1 j]
      exact there (j + 1) (by simpa using hj)
    rw [List.length_cons, add_comm code.length 1, ← add_assoc, ← add_assoc]
    refine ⟨by rw [result, next]; rfl, by rw [pc, same.1], fun j hj => ?_⟩
    rcases j with _ | j
    · rfl
    · rw [add_comm j 1, ← add_assoc, mem j (by omega), same.2]

theorem getElem?_flatMap {α β : Type} {f : α → List β} {K : ℕ} (length : ∀ a, (f a).length = K)
    {l : List α} {i j : ℕ} {a : α} (found : l[i]? = some a) (hj : j < K) :
    (l.flatMap f)[K * i + j]? = (f a)[j]? := by
  induction l generalizing i with
  | nil => simp at found
  | cons first l ih =>
    rw [List.flatMap_cons]
    rcases i with _ | i
    · obtain rfl : first = a := by simpa using found
      simpa using List.getElem?_append_left (by rwa [length])
    · rw [List.getElem?_append_right (by rw [length, mul_add]; omega), length,
        show K * (i + 1) + j - K = K * i + j by rw [mul_add]; omega]
      exact ih (by simpa using found)

variable {P : List RAM.Instruction}

theorem length_translate : (translate P).length = 7 + 20 * P.length := by
  simp [translate, prologue, List.length_flatMap, (block_plain _).1]
  omega

/-- A whole block. -/
theorem run_block {pc : ℕ} {i : RAM.Instruction} (found : P[pc]? = some i)
    (here : ((translate P).run w y [] t).pc = 7 + 20 * pc) :
    (translate P).run w y [] (t + 20) = (block (7 + 20 * P.length) i).2.exec y
        (after y (block (7 + 20 * P.length) i).1 ((translate P).run w y [] t)) ∧
      ∀ j < 20, ((translate P).run w y [] (t + j)).mem = ((translate P).run w y [] t).mem := by
  obtain ⟨length, plain⟩ := block_plain (stop := 7 + 20 * P.length) i
  have there : ∀ j < 20, (translate P)[7 + 20 * pc + j]? =
      ((block (7 + 20 * P.length) i).1 ++ [(block (7 + 20 * P.length) i).2])[j]? := fun j hj => by
    rw [translate, List.getElem?_append_right (by simp [prologue]; omega),
      show 7 + 20 * pc + j - prologue.length = 20 * pc + j by simp [prologue]; omega]
    exact getElem?_flatMap (fun _ => by simp [(block_plain _).1]) found hj
  obtain ⟨result, pc', mem⟩ := run_plain (w := w) (y := y) (Q := translate P) (t := t) plain fun j hj => by
    rw [here, there j (by omega), List.getElem?_append_left hj]
  rw [length] at result pc' mem
  refine ⟨?_, fun j hj => mem j (by omega)⟩
  rw [show t + 20 = t + 19 + 1 from rfl, Program.run]
  simp only [pc', here, there 19 (by omega), List.getElem?_append_right length.le, length]
  rw [result]
  rfl

/-! ## One step of the RAM -/

/-- The word RAM is at the block of the current instruction, with the registers in its memory. -/
structure Holds (n : ℕ) (C : RAM.Config) (D : Config w) : Prop where
  pc : D.pc = 7 + 20 * C.pc
  zero : D.reg 0 = 0
  one : D.reg 1 = 1
  length : D.reg 2 = .ofNat w n
  width : D.reg 3 = .ofNat w w
  mem : ∀ a, D.mem a = .ofNat w (C.reg a.toNat)
  output : D.output = []

def name : RAM.Operand → ℕ
  | .direct r | .indirect r => r

def locate (D : Config w) : RAM.Operand → BitVec w
  | .direct r => .ofNat w r
  | .indirect r => D.mem (.ofNat w r)

variable {x : List Bool} {C : RAM.Config} {D : Config w} {n u v : ℕ}

theorem toNat_ofNat (small : u < 2 ^ w) : (BitVec.ofNat w u).toNat = u := Nat.mod_eq_of_lt small

theorem Holds.locate (h : Holds n C D) (short : ∀ r, C.reg r < 2 ^ w) {a : RAM.Operand}
    (named : name a < 2 ^ w) : (locate D a).toNat = C.addr a ∧ D.mem (locate D a) = .ofNat w (C.get a) := by
  have : (Words.locate D a).toNat = C.addr a := by
    cases a
    · exact toNat_ofNat named
    · rw [Words.locate, h.mem, toNat_ofNat (short _), toNat_ofNat (u := _) (by exact named)]
      rfl
  exact ⟨this, by rw [h.mem, this]; rfl⟩

/-- What `operate` computes. -/
def onWords : RAM.Operation → BitVec w → BitVec w → BitVec w
  | .add, u, v => u + v
  | .sub, u, v => (u - v) * if v < u then 1 else 0
  | .mul, u, v => u * v
  | .div, u, v => u / v
  | .shl, u, v => u <<< v.toNat
  | .shr, u, v => u >>> v.toNat
  | .and, u, v => u &&& v
  | .or, u, v => u ||| v
  | .xor, u, v => u ^^^ v

theorem onWords_ofNat (op : RAM.Operation) (hu : u < 2 ^ w) (hv : v < 2 ^ w) :
    onWords op (.ofNat w u) (.ofNat w v) = .ofNat w (op.eval u v) := by
  apply BitVec.eq_of_toNat_eq
  cases op <;> simp only [onWords, RAM.Operation.eval]
  case sub =>
    split_ifs with less
    · rw [mul_one, BitVec.toNat_sub_of_le (BitVec.le_of_lt less), toNat_ofNat hu, toNat_ofNat hv, toNat_ofNat (by omega)]
    · rw [BitVec.lt_def, toNat_ofNat hu, toNat_ofNat hv] at less
      simp [show u - v = 0 by omega]
  case div => rw [BitVec.toNat_udiv, toNat_ofNat hu, toNat_ofNat hv,
    toNat_ofNat ((Nat.div_le_self _ _).trans_lt hu)]
  case shr => rw [BitVec.toNat_ushiftRight, toNat_ofNat hu, toNat_ofNat hv,
    toNat_ofNat ((Nat.shiftRight_le _ _).trans_lt hu)]
  case shl => rw [BitVec.toNat_shiftLeft, toNat_ofNat hu, toNat_ofNat hv, BitVec.toNat_ofNat]
  all_goals simp [Nat.and_mod_two_pow, Nat.or_mod_two_pow, Nat.xor_mod_two_pow]

/-- What `readBit` computes. -/
def bitAt (y : List ℕ) (one length width p : BitVec w) : BitVec w :=
  let word := BitVec.ofNat w (y.getD (p / width + one).toNat 0)
  one + one - (one + one - (word >>> (p % width).toNat &&& one)) * if p < length then 1 else 0

theorem read_packed (two : 2 ≤ w) (fits : x.length < 2 ^ w) (hu : u < 2 ^ w) :
    bitAt (packed w x) 1 (.ofNat w x.length) (.ofNat w w) (.ofNat w u) =
      .ofNat w (x[u]?.elim 2 Bool.toNat) := by
  unfold bitAt
  extract_lets word
  have hw : w < 2 ^ w := w.lt_two_pow_self
  have hone : (1 : BitVec w).toNat = 1 := Nat.mod_eq_of_lt (show 1 < _ by omega)
  simp only [BitVec.lt_def, toNat_ofNat hu, toNat_ofNat fits]
  split_ifs with inside
  · have few : u / w < u ∨ u = 0 := (Nat.eq_zero_or_pos u).symm.imp_left (Nat.div_lt_self · two)
    have words : u / w < (x.length + w - 1) / w := by
      rw [show x.length + w - 1 = x.length - 1 + w by omega, Nat.add_div_right _ (by omega)]
      exact Nat.lt_succ_of_le (Nat.div_le_div_right (by omega))
    have hword : word.toNat = Nat.ofBits fun i : Fin w => x.getD (u / w * w + i) false := by
      rw [BitVec.toNat_ofNat, BitVec.toNat_add, BitVec.toNat_udiv, toNat_ofNat hu, toNat_ofNat hw, hone,
        Nat.mod_eq_of_lt (a := _ + 1) (by rcases few with _ | rfl <;> [omega; (simp; omega)]), packed,
        List.getD_cons_succ, List.getD_eq_getElem?_getD, List.getElem?_map,
        Nat.ceilDiv_eq_add_pred_div, List.getElem?_range words]
      simp only [Option.map_some, Option.getD_some, sum_digits]
      exact Nat.mod_eq_of_lt (Nat.ofBits_lt_two_pow _)
    rw [mul_one, sub_sub_cancel]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, BitVec.toNat_ushiftRight, BitVec.toNat_umod, toNat_ofNat hu, toNat_ofNat hw, hone,
      hword, Nat.and_one_is_mod, Nat.shiftRight_eq_div_pow, ← Nat.toNat_testBit,
      Nat.testBit_ofBits_lt _ _ (Nat.mod_lt _ (by omega)), Nat.div_add_mod',
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem inside]
    exact (toNat_ofNat (x[u].toNat_le.trans_lt (by omega))).symm
  · rw [mul_zero, sub_zero, List.getElem?_eq_none (by omega)]
    exact (BitVec.ofNat_add 1 1).symm

theorem Holds.store {E : Config w} {dst : RAM.Operand} (h : Holds n C D)
    (kept : E.pc = D.pc + 19 ∧ E.reg 0 = D.reg 0 ∧ E.reg 1 = D.reg 1 ∧ E.reg 2 = D.reg 2 ∧
      E.reg 3 = D.reg 3 ∧ E.mem = D.mem ∧ E.output = D.output)
    (place : (E.reg 6).toNat = C.addr dst) (value : E.reg 4 = .ofNat w v) :
    Holds n (C.put dst v) ((Instr.store 6 4).exec y E) := by
  obtain ⟨pc, r₀, r₁, r₂, r₃, mem, output⟩ := kept
  refine ⟨?_, r₀.trans h.zero, r₁.trans h.one, r₂.trans h.length, r₃.trans h.width, fun a => ?_,
    output.trans h.output⟩
  · simp only [Instr.exec, RAM.Config.put, pc, h.pc]
    omega
  · simp only [Instr.exec, RAM.Config.put, ← place, Function.update_apply, BitVec.toNat_inj, value, mem,
      h.mem]
    split_ifs <;> rfl

theorem Holds.exec (h : Holds x.length C D) (two : 2 ≤ w) (fits : x.length < 2 ^ w)
    (short : ∀ r, C.reg r < 2 ^ w) {i : RAM.Instruction} (named : ∀ a ∈ i.operands, name a < 2 ^ w)
    (running : ∀ b, i ≠ .halt b) :
    Holds x.length (i.exec x C) ((block stop i).2.exec (packed w x)
      (after (packed w x) (block stop i).1 D)) := by
  have at' := fun a ha => h.locate short (named a ha)
  cases i with
  | halt b => exact absurd rfl (running b)
  | const dst c =>
    refine h.store ?_ (Eq.trans ?_ (at' dst (by simp [RAM.Instruction.operands])).1) ?_ <;>
      cases dst <;> first | rfl | exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | length dst =>
    refine h.store ?_ (Eq.trans ?_ (at' dst (by simp [RAM.Instruction.operands])).1)
      (Eq.trans (b := D.reg 2 + D.reg 0) ?_ (by rw [h.length, h.zero, add_zero])) <;>
      cases dst <;> first | rfl | exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | bin op dst a b =>
    refine h.store ?_ (Eq.trans ?_ (at' dst (by simp [RAM.Instruction.operands])).1)
      (Eq.trans (b := onWords op (D.mem (Words.locate D a)) (D.mem (Words.locate D b))) ?_ (by
        rw [(at' a (by simp [RAM.Instruction.operands])).2, (at' b (by simp [RAM.Instruction.operands])).2]
        exact onWords_ofNat op (short _) (short _))) <;>
      cases op <;> cases dst <;> cases a <;> cases b <;>
      first | rfl | exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | read dst a =>
    have value := read_packed (x := x) (u := C.get a) two fits (short _)
    rw [← (at' a (by simp [RAM.Instruction.operands])).2, ← h.one, ← h.length, ← h.width] at value
    refine h.store ?_ (Eq.trans ?_ (at' dst (by simp [RAM.Instruction.operands])).1)
      (Eq.trans ?_ value) <;>
      cases dst <;> cases a <;> first | rfl | exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | jumpIfZero a target =>
    have test : (after (packed w x) (block stop (.jumpIfZero a target)).1 D).reg 4 = 0 ↔ C.get a = 0 := by
      rw [show (after _ _ D).reg 4 = D.mem (Words.locate D a) by cases a <;> rfl,
        (at' a (by simp [RAM.Instruction.operands])).2, ← BitVec.toNat_inj,
        toNat_ofNat (u := C.get a) (short _)]
      rfl
    refine ⟨?_, Eq.trans ?_ h.zero, Eq.trans ?_ h.one, Eq.trans ?_ h.length, Eq.trans ?_ h.width,
      fun r => Eq.trans ?_ (h.mem r), Eq.trans ?_ h.output⟩
    · refine (if_congr test rfl (show _ = D.pc + 20 by cases a <;> rfl)).trans ?_
      rw [h.pc, RAM.Instruction.exec]
      split_ifs <;> simp only [] <;> omega
    all_goals cases a <;> rfl

theorem Holds.halt (h : Holds n C D) (two : 2 ≤ w) (b : Bool) :
    let E := (block stop (.halt b)).2.exec y (after y (block stop (.halt b)).1 D)
    E.pc = stop ∧ E.output = [b.toNat] ∧ E.mem = D.mem := by
  refine ⟨ite_eq_left h.zero, Eq.trans (b := D.output ++ [(BitVec.ofNat w b.toNat).toNat]) rfl ?_, rfl⟩
  rw [h.output, toNat_ofNat (b.toNat_lt.trans_le (Nat.pow_le_pow_right two_pos (by omega : 1 ≤ w)))]
  rfl

/-! ## Whole runs -/

theorem holds_start (two : 2 ≤ w) (long : w * w ≤ x.length) (fits : x.length < 2 ^ w) :
    Holds x.length (.initial 0) ((translate P).run w (packed w x) [] 7) ∧
      ∀ j ≤ 7, ((translate P).run w (packed w x) [] j).mem = fun _ => 0 := by
  obtain ⟨result, -, mem⟩ := run_plain (w := w) (y := packed w x) (Q := translate P) (t := 0)
    (code := prologue) rfl fun j hj => by
      rw [show ((translate P).run w _ [] 0).pc = 0 from rfl, zero_add, translate,
        List.getElem?_append_left hj]
  refine ⟨?_, fun j hj => (zero_add j ▸ mem j hj).trans rfl⟩
  rw [show 7 = 0 + prologue.length from rfl, result]
  refine ⟨rfl, rfl, rfl, (congrArg fun p => BitVec.ofNat w ((packed w x).getD p 0)) BitVec.toNat_zero, ?_,
    fun a => by simp [RAM.Config.initial]; rfl, rfl⟩
  have := Nat.le_mul_self w
  have one : (BitVec.ofNat w 1).toNat = 1 := toNat_ofNat (by omega)
  have words : (x.length + w - 1) / w = (x.length - 1) / w + 1 := by
    rw [← Nat.add_div_right _ (by omega : 0 < w)]; congr 1; omega
  have few := Nat.div_le_self (x.length - 1) w
  have count : BitVec.ofNat w (packed w x).length - .ofNat w 1 = .ofNat w ((x.length + w - 1) / w) := by
    simp [packed, Nat.ceilDiv_eq_add_pred_div, BitVec.ofNat_add, BitVec.add_sub_cancel]
  change (BitVec.ofNat w ((packed w x).getD (0#w).toNat 0) - .ofNat w 1) /
    (.ofNat w (packed w x).length - .ofNat w 1) + .ofNat w 1 = _
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_zero, show (packed w x).getD 0 0 = x.length from rfl, BitVec.toNat_add,
    BitVec.toNat_udiv, count, BitVec.toNat_sub_of_le (by rw [BitVec.le_def, one, toNat_ofNat fits]; omega),
    one, toNat_ofNat fits, toNat_ofNat (u := _ / w) (by omega), width_of_words (by omega) long]
  rfl

theorem outputs_mono {z : List ℕ} {T : ℕ} (h : Q.Outputs w y [] z t) (later : t ≤ T) :
    Q.Outputs w y [] z T := by
  rwa [Program.Outputs, SatTimeSpace.Words.run_halted h.1 later]

theorem answers {b : Bool} {T s : ℕ} (two : 2 ≤ w) (long : w * w ≤ x.length) (fits : x.length < 2 ^ w)
    (named : ∀ i ∈ P, ∀ a ∈ i.operands, name a < 2 ^ w) (halts : P[(RAM.run P x 0 T).pc]? = some (.halt b))
    (short : ∀ t ≤ T, ∀ r, (RAM.run P x 0 t).reg r < 2 ^ w)
    (first : ∀ t ≤ T, ∀ r, s ≤ r → (RAM.run P x 0 t).reg r = 0) :
    (translate P).Outputs w (packed w x) [] [b.toNat] (20 * T + 27) ∧
      (translate P).UsesSpace w (packed w x) [] s := by
  -- It is enough to consider the first time at which the RAM halts.
  induction T using Nat.strong_induction_on with | _ T earlier =>
  by_cases sooner : ∃ t < T, RAM.run P x 0 t = RAM.run P x 0 T
  · obtain ⟨t, ht, same⟩ := sooner
    exact (earlier t ht (same ▸ halts) (fun u hu => short u (by omega))
      fun u hu => first u (by omega)).imp_left (outputs_mono · (by omega))
  have moves : ∀ t < T, ∃ i, P[(RAM.run P x 0 t).pc]? = some i ∧ ∀ b, i ≠ .halt b := fun t ht => by
    by_contra stuck
    refine sooner ⟨t, ht, (RAM.run_halted ?_ ht.le).symm⟩
    rcases found : P[(RAM.run P x 0 t).pc]? with _ | i
    · rfl
    · cases i <;> first | rfl | exact absurd ⟨_, found, nofun⟩ stuck
  obtain ⟨start, blank⟩ := holds_start (P := P) two long fits
  have small : ∀ t ≤ T, ∀ D : Config w, Holds x.length (RAM.run P x 0 t) D →
      ∀ i : BitVec w, s ≤ i.toNat → D.mem i = 0 := fun t ht D h i hi => by
    rw [h.mem, first t ht _ hi]
    rfl
  have follows : ∀ t ≤ T, Holds x.length (RAM.run P x 0 t) ((translate P).run w (packed w x) [] (7 + 20 * t)) ∧
      ∀ u ≤ 7 + 20 * t, ∀ i : BitVec w, s ≤ i.toNat → ((translate P).run w (packed w x) [] u).mem i = 0 := by
    intro t ht
    induction t with
    | zero => exact ⟨start, fun u hu i _ => by rw [blank u hu]⟩
    | succ t ih =>
      obtain ⟨h, space⟩ := ih (by omega)
      obtain ⟨i, found, running⟩ := moves t ht
      obtain ⟨result, mem⟩ := run_block found h.pc
      have next := h.exec (stop := 7 + 20 * P.length) two fits (short t (by omega))
        (named i (List.mem_of_getElem? found)) running
      rw [← result, show i.exec x _ = RAM.run P x 0 (t + 1) by simp only [RAM.run, found]] at next
      refine ⟨next, fun u hu => ?_⟩
      obtain early | rfl | ⟨j, hj, rfl⟩ :
          u ≤ 7 + 20 * t ∨ u = 7 + 20 * t + 20 ∨ ∃ j < 20, u = 7 + 20 * t + j := by
        rw [or_iff_not_imp_left, or_iff_not_imp_left]
        exact fun _ _ => ⟨u - (7 + 20 * t), by omega, by omega⟩
      · exact space u early
      · exact small _ ht _ next
      · rw [mem j hj]
        exact space _ le_rfl
  obtain ⟨h, space⟩ := follows T le_rfl
  obtain ⟨result, mem⟩ := run_block halts h.pc
  obtain ⟨pc, output, kept⟩ := h.halt (y := packed w x) (stop := 7 + 20 * P.length) two b
  rw [← result] at pc output kept
  have done : (translate P).Outputs w (packed w x) [] [b.toNat] (7 + 20 * T + 20) :=
    ⟨(length_translate.trans pc.symm).le, output⟩
  refine ⟨outputs_mono done (by omega), fun u => ?_⟩
  obtain early | late | ⟨j, hj, rfl⟩ :
      u ≤ 7 + 20 * T ∨ 7 + 20 * T + 20 ≤ u ∨ ∃ j < 20, u = 7 + 20 * T + j := by
    rw [or_iff_not_imp_left, or_iff_not_imp_left]
    exact fun _ _ => ⟨u - (7 + 20 * T), by omega, by omega⟩
  · exact space u early
  · rw [SatTimeSpace.Words.run_halted done.1 late, kept]
    exact space _ le_rfl
  · rw [mem j hj]
    exact space _ le_rfl

end Words

/-- **The word RAM does whatever the RAM does with numbers of O(log n) bits in its first `s` registers**,
in about 20 steps for one. -/
theorem word_ram_simulates (P : List RAM.Instruction) (κ : ℕ) :
    ∃ Q n₀, ∀ x b T s, n₀ ≤ x.length → P[(RAM.run P x 0 T).pc]? = some (.halt b) →
      (∀ t ≤ T, ∀ r, (RAM.run P x 0 t).reg r ≤ x.length ^ κ) →
      (∀ t ≤ T, ∀ r, s ≤ r → (RAM.run P x 0 t).reg r = 0) → wordRAM.Answers Q x b (20 * T + 27) s := by
  obtain ⟨n₀, long⟩ : ∃ n₀ : ℕ, ∀ n ≥ n₀,
    (((κ + 2) * (Nat.log 2 n + 1) * ((κ + 2) * (Nat.log 2 n + 1)) : ℕ) : ℝ) ≤ (n : ℝ) ^ (1 : ℝ) := by growth
  refine ⟨(Words.translate P, κ + 2), n₀ + ((P.flatMap RAM.Instruction.operands).map Words.name).sum + 1,
    fun x b T s hn halts short first => ?_⟩
  have words : ∀ k ≤ κ + 1, x.length ^ k < 2 ^ ((κ + 2) * (x.length.log2 + 1)) := fun k hk => by
    rw [mul_comm, pow_mul]
    exact (Nat.pow_le_pow_left Nat.lt_log2_self.le k).trans_lt
      (Nat.pow_lt_pow_right (Nat.one_lt_two_pow (by omega)) (by omega))
  have fits := pow_one x.length ▸ words 1 (by omega)
  refine Words.answers (by nlinarith) ?_ fits (fun i hi a ha => lt_of_le_of_lt ?_ fits) halts
    (fun t ht r => (short t ht r).trans_lt (words κ (by omega))) first
  · rw [Nat.log2_eq_log_two]
    simpa only [Real.rpow_one, Nat.cast_le] using long x.length (by omega)
  · exact (List.single_le_sum (by simp) _
      (List.mem_map_of_mem (List.mem_flatMap.2 ⟨i, hi, ha⟩))).trans (by omega)

/-- So it recognizes palindromes within the bounds of the theorem, with seven words of memory. -/
theorem word_ram_palindromes {c : ℝ} (hc : 1 < c) :
    wordRAM.Solves (fun x b => b = true ↔ x.reverse = x) (fun n => (n : ℝ) ^ c) fun _ => 7 := by
  obtain ⟨Q, n₀, simulates⟩ := word_ram_simulates palindrome.deterministic 2
  obtain ⟨n₁, within⟩ : ∃ n₁ : ℕ, ∀ n ≥ n₁, ((20 * (8 * n + 5) + 27 : ℕ) : ℝ) ≤ (n : ℝ) ^ c := by growth
  refine ⟨Q, n₀ + n₁ + 2, fun x b correct long => ⟨_, 7, within _ (by omega), by simp, ?_⟩⟩
  obtain rfl : b = decide (x.reverse = x) := Bool.eq_iff_iff.2 (by simpa using correct)
  have fits := (runs_palindrome x).fits_on_ram
  refine simulates x _ _ _ (by omega) ((runs_palindrome x).answers (by omega) (logarithmic_space _)).1
    (fun t _ r => (fits t r).1.trans ?_) fun t _ r far => ?_
  · nlinarith [show 2 ≤ x.length by omega]
  · by_contra used
    exact ((fits t r).2 used).not_ge far

end SatTimeSpace.Programs
