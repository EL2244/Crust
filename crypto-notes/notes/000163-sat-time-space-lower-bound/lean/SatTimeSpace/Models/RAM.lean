import SatTimeSpace.Models.Simulable
import SatTimeSpace.Models.Memory
/-!
# Simulating the RAM (Lemma 6.4)
-/
namespace SatTimeSpace.RAM

/-! ## Programs as data -/

/-- Whether an operand is indirect, and its number. -/
abbrev OperandCode := Bool × ℕ

/-- The kind of an instruction, a constant, the destination and two operands. -/
abbrev InstructionCode := ℕ × ℕ × OperandCode × OperandCode × OperandCode

def Operand.code : Operand → OperandCode
  | .direct r => (false, r)
  | .indirect r => (true, r)

def Operation.code : Operation → ℕ
  | .add => 0 | .sub => 1 | .mul => 2 | .div => 3 | .shl => 4 | .shr => 5
  | .and => 6 | .or => 7 | .xor => 8

def Instruction.code : Instruction → InstructionCode
  | .bin op dst a b => (op.code, 0, dst.code, a.code, b.code)
  | .const dst c => (9, c, dst.code, default)
  | .read dst a => (10, 0, dst.code, a.code, default)
  | .length dst => (11, 0, dst.code, default)
  | .jumpIfZero a target => (12, target, default, a.code, default)
  | .halt answer => (13, answer.toNat, default)

/-! ## One step on a list of registers -/

def fetch (code : List InstructionCode) (pc : ℕ) : InstructionCode := code.getD pc (13, default)

def address (l : Memory) (a : OperandCode) : ℕ := cond a.1 (l.load a.2) a.2

/-- What an instruction stores, given its operands `u` and `v` and the input bit at `u`. A left shift
goes at most `w` places, since a longer one would give 0 or exceed the space. -/
def result (w n kind c u v : ℕ) (bit : Bool) : ℕ :=
  [u + v, u - v, u * v, u / v, u <<< min v w, u >>> v, u &&& v, u ||| v, u ^^^ v,
    c, if u < n then bit.toNat else 2, n].getD kind 0

def next (w n : ℕ) (i : InstructionCode) (C : ℕ × Memory) (bit : Bool) : ℕ × Memory :=
  let u := C.2.load (address C.2 i.2.2.2.1)
  let v := C.2.load (address C.2 i.2.2.2.2)
  if i.1 = 12 then (if u = 0 then i.2.1 else C.1 + 1, C.2)
  else (C.1 + 1, C.2.store (address C.2 i.2.2.1) (result w n i.1 i.2.1 u v bit))

/-- The parameter is the program, the space, the length of the input and the argument. The output is
the answer and the content of register 0. -/
def simulator : Process (List InstructionCode × Unary × ℕ × ℕ) ℕ Bool (Bool × ℕ) (ℕ × Memory) where
  start p := (0, Memory.store [] 0 p.2.2.2)
  halted p C := (fetch p.1 C.1).1 = 13
  ask p C := C.2.load (address C.2 (fetch p.1 C.1).2.2.2.1)
  step p C bit := next p.2.1.val p.2.2.1 (fetch p.1 C.1) C bit
  out p C := ((fetch p.1 C.1).2.1 = 1, C.2.load 0)

@[pt] theorem fetch_pt {α : Type} [Enc α] {code : α → List InstructionCode} {pc : α → ℕ}
    (hcode : PolyTime code) (hpc : PolyTime pc) : PolyTime fun x => fetch (code x) (pc x) := by
  unfold fetch; pt

@[pt] theorem address_pt {α : Type} [Enc α] {l : α → Memory} {a : α → OperandCode} (hl : PolyTime l)
    (ha : PolyTime a) : PolyTime fun x => address (l x) (a x) := by
  unfold address; pt

theorem simulator_efficient : simulator.Efficient := by
  constructor <;> dsimp only [simulator, next, result] <;> pt

/-! ## It follows the RAM -/

variable {P : List Instruction} {x : List Bool} {C : Config} {l : Memory} {a w : ℕ}

theorem fetch_eq (P : List Instruction) (pc : ℕ) :
    fetch (P.map Instruction.code) pc = (P[pc]?.getD (.halt false)).code := by
  rw [fetch, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases P[pc]? <;> rfl

theorem address_eq (h : l.Lists C.reg) (a : Operand) : address l a.code = C.addr a := by
  cases a
  · rfl
  · exact h.load _

theorem shiftLeft_min {u v : ℕ} (h : u <<< v < 2 ^ w) : u <<< min v w = u <<< v := by
  rcases Nat.eq_zero_or_pos u with rfl | positive
  · simp
  · rw [Nat.shiftLeft_eq] at h
    have : v < w :=
      (Nat.pow_lt_pow_iff_right (by decide)).1 ((Nat.le_mul_of_pos_left _ positive).trans_lt h)
    rw [min_eq_left this.le]

theorem next_correct (h : l.Lists C.reg) (i : Instruction) (running : i.code.1 ≠ 13)
    (fits : ∀ r, (i.exec x C).reg r < 2 ^ w) :
    let C' := next w x.length i.code (C.pc, l) (bitAt x (l.load (address l i.code.2.2.2.1)))
    C'.1 = (i.exec x C).pc ∧ C'.2.Lists (i.exec x C).reg := by
  have get : ∀ a : Operand, l.load (address l a.code) = C.get a := fun a => by
    rw [address_eq h, h.load]; rfl
  have put : ∀ (dst : Operand) {v v'}, v' = v →
      (l.store (address l dst.code) v').Lists (C.put dst v).reg := by
    rintro dst v _ rfl
    exact h.store fun _ => by rw [address_eq h]; exact Function.update_apply ..
  cases i with
  | const dst c => exact ⟨rfl, put dst rfl⟩
  | length dst => exact ⟨rfl, put dst rfl⟩
  | halt answer => exact absurd rfl running
  | jumpIfZero a target => exact ⟨by simp [next, Instruction.code, Instruction.exec, get], h⟩
  | read dst a =>
    simp only [next, Instruction.code, get]
    refine ⟨rfl, put dst ?_⟩
    by_cases inside : C.get a < x.length <;> simp [result, bitAt, inside]
  | bin op dst a b =>
    simp only [next, Instruction.code, get]
    cases op
    case shl =>
      exact ⟨rfl, put dst (shiftLeft_min (by
        simpa [Instruction.exec, Config.put, Operation.eval] using fits (C.addr dst)))⟩
    all_goals exact ⟨rfl, put dst rfl⟩

/-- Once the simulator has halted, the RAM stays as it is. -/
theorem run_halted {t T : ℕ} (halted : (P[(run P x a t).pc]?.getD (.halt false)).code.1 = 13)
    (later : t ≤ T) : run P x a T = run P x a t := by
  induction T, later using Nat.le_induction with
  | base => rfl
  | succ T _ ih =>
    rw [run, ih]
    rcases found : P[(run P x a t).pc]? with _ | _ | ⟨op, _, _, _⟩ | _ | _ | _ | _ <;>
      (try cases op) <;> simp_all [Instruction.code, Operation.code, Instruction.exec]

/-- An address is a number in the program or the content of a register, so it is short. -/
theorem addresses_short (long : sz (P.map Instruction.code) ≤ w) (T : ℕ)
    (fits : ∀ t ≤ T, ∀ r, (run P x a t).reg r < 2 ^ w) :
    (run P x a T).pc < 2 ^ w ∧ ∀ r, (run P x a T).reg r ≠ 0 → r < 2 ^ w := by
  induction T with
  | zero => simp +contextual [run, Config.initial, Pi.single_apply]
  | succ T ih =>
    obtain ⟨pc, old⟩ := ih fun t ht => fits t (by omega)
    have contents := fits T (by omega)
    rw [run]
    generalize run P x a T = C at *
    cases found : P[C.pc]? with
    | none => exact ⟨pc, old⟩
    | some i =>
      have size := sz_mem (List.mem_map_of_mem (f := Instruction.code) (List.mem_of_getElem? found))
      change sz i.code.1 + (sz i.code.2.1 + (sz i.code.2.2.1.1 + sz i.code.2.2.1.2 + 1 + _ + 1) + 1)
        + 1 ≤ _ at size
      have constant : i.code.2.1 < 2 ^ w := lt_two_pow_of_sz_le (by omega)
      have named : i.code.2.2.1.2 < 2 ^ w := lt_two_pow_of_sz_le (by omega)
      have following : C.pc + 1 < 2 ^ w := by
        have := (List.getElem?_eq_some_iff.1 found).1
        have := List.length_map Instruction.code ▸ length_le_sz (P.map Instruction.code)
        have := w.lt_two_pow_self
        omega
      have put : ∀ (dst : Operand) v, dst.code.2 < 2 ^ w → ∀ r, (C.put dst v).reg r ≠ 0 → r < 2 ^ w := by
        rintro (dst | dst) <;> simp only [Config.put, Config.addr, Operand.code] <;> grind
      cases i
      case halt => exact ⟨pc, old⟩
      case jumpIfZero => exact ⟨by dsimp only [Instruction.exec]; split <;> assumption, old⟩
      all_goals exact ⟨following, put _ _ named⟩

/-- One process finds the answer and the final content of register 0, for every program. -/
theorem universal :
    SmallSpace fun (p : List InstructionCode × Unary × ℕ × ℕ) X (y : Bool × ℕ) T =>
      ∃ (P : List Instruction) (x : List Bool) (a s S : ℕ), s ≤ S ∧
        p = (P.map Instruction.code, ⟨S⟩, x.length, a) ∧ X = bitAt x ∧
        P[(run P x a T).pc]? = some (.halt y.1) ∧ (run P x a T).reg 0 = y.2 ∧
        ∀ t ≤ T, (run P x a t).InSpace s := by
  refine ⟨_, _, inferInstance, simulator, fun p => (p.2.1.val + 1) * (4 * (sz p.1 + p.2.1.val) + 2),
    simulator_efficient, Small.poly (by pt), ?_⟩
  rintro _ _ ⟨b, _⟩ T ⟨P, x, a, s, S, room, rfl, rfl, halts, rfl : _ = _, space⟩
  have fits : ∀ w, s ≤ w → ∀ t ≤ T, ∀ r, (run P x a t).reg r < 2 ^ w := fun w hw t ht r =>
    ((space t ht).2 r).trans_le (Nat.pow_le_pow_right (by decide) hw)
  refine .mono (t := T) ?_ le_rfl ((Nat.le_succ T).trans (Nat.le_mul_of_pos_right _ (by positivity)))
  refine .of_invariant (fun t C => C.1 = (run P x a t).pc ∧ Memory.Lists C.2 (run P x a t).reg)
    ⟨rfl, (Memory.Lists.nil (f := fun _ => 0) fun _ => rfl).store (Pi.single_apply 0 a)⟩
    ?short ?follows ?answers ?stops
  case short =>
    rintro t ht ⟨_, l⟩ ⟨rfl, lists⟩
    obtain ⟨pc, addresses⟩ := addresses_short (x := x) (a := a) (Nat.le_add_right _ S) t
      fun u hu => fits (sz (P.map Instruction.code) + S) (by omega) u (by omega)
    obtain ⟨finite, few⟩ := Set.encard_le_coe_iff_finite_ncard_le.1 (space t ht).1
    rw [Set.ncard_eq_toFinset_card _ finite] at few
    have := lists.size_le _ (few.trans room) fun r h =>
      ⟨finite.mem_toFinset.2 h, addresses r h, fits _ (by omega) t ht r⟩
    have := sz_nat_le pc
    rw [sz_pair]
    dsimp only at *
    nlinarith
  case follows =>
    rintro t ht ⟨_, l⟩ ⟨rfl, lists⟩ running
    have after := fits S room (t + 1) ht
    simp only [simulator, fetch_eq, run, decide_eq_false_iff_not] at running after ⊢
    cases found : P[(run P x a t).pc]? <;> rw [found] at running after
    · exact absurd rfl running
    · exact next_correct lists _ running after
  case answers =>
    rintro t ht ⟨_, l⟩ ⟨rfl, lists⟩ halted
    simp only [simulator, fetch_eq, decide_eq_true_eq] at halted ⊢
    rw [lists.load, ← run_halted halted ht, halts]
    cases b <;> rfl
  case stops =>
    rintro ⟨_, l⟩ ⟨rfl, -⟩
    simp only [simulator, fetch_eq, halts]
    rfl

theorem simulable : RAM.Simulable := by
  refine ⟨_, _, inferInstance, List.map Instruction.code,
    universal.reduce (fun p => (p.1, p.2.1, p.2.2, 0)) (fun _ y => y.1) (fun _ => 0)
      (by pt) (by pt) (by pt) ?_⟩
  rintro _ _ b T ⟨P, x, s, S, room, rfl, rfl, halts, space⟩
  exact ⟨(b, _), T, ⟨P, x, 0, s, S, room, rfl, rfl, halts, rfl, space⟩, rfl, le_rfl⟩

end SatTimeSpace.RAM
