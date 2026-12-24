import Toolkit.Background.Programs.Tactics
import Toolkit.Statements.ModelTests
/-! A program evaluates a circuit gate by gate. It keeps the value of each gate, and looks the next one up in a table. -/
namespace Toolkit.Circuits
open Complexity
variable {B : Operations} {X : Type} [Layout X] {c : ℕ}

/-- A wire is represented by the test whether it carries zero. -/
abbrev isZero (wire : X → F2) (x : X) : Bool := decide (wire x = 0)

/-- After `n` gates, every wire can be read from the program's state at the cost `c` of reading an input. -/
theorem evaluate {inputs wires : Set (X → F2)} {n : ℕ} (circuit : AddGates inputs n wires)
    (reads : ∀ wire ∈ inputs, Computes B (isZero wire) c) :
    ∃ (State : Type) (_ : Layout State) (state : X → State), Computes B state (n * (2 * c + 10)) ∧
      ∀ wire ∈ wires, ∃ read : State → Bool, Computes B read c ∧ ∀ x, read (state x) = isZero wire x := by
  induction circuit with
  | start => exact ⟨X, ‹_›, fun x => x, Computes.id.le (by omega), fun wire h => ⟨_, reads wire h, fun _ => rfl⟩⟩
  | @gate n _ a b op _ ha hb ih =>
    obtain ⟨State, _, state, computes, stored⟩ := ih
    obtain ⟨readA, computesA, valueA⟩ := stored a ha
    obtain ⟨readB, computesB, valueB⟩ := stored b hb
    let table (u v : Bool) : Bool := decide (op (if u then 0 else 1) (if v then 0 else 1) = 0)
    have gate : Computes B (fun s => table (readA s) (readB s)) _ :=
      ((Computes.const (y := table)).lookup computesA).lookup computesB
    refine ⟨State × Bool, inferInstance, fun x => (state x, table (readA (state x)) (readB (state x))),
      (Program.call (Computes.id.pair gate) computes).le (by cost), ?_⟩
    rintro wire (rfl | old)
    · have decode : ∀ z : F2, (if decide (z = 0) then 0 else 1) = z := by decide
      exact ⟨Prod.snd, Computes.id.snd.le (Nat.zero_le _), fun x => by simp only [table, valueA, valueB, decode, isZero]⟩
    · obtain ⟨read, computesRead, value⟩ := stored wire old
      exact ⟨(read ·.1), (Program.call computesRead Computes.id.fst).le (by omega), value⟩

/-- A program reads a binary digit of a stored residue. -/
theorem read_digit {q : ℕ} [NeZero q] [Arith B (ZMod q)] (digits : ExtractsDigits B q 2 c) {entry : X → ZMod q}
    (stored : Computes B entry 0) (i : ℕ) : Computes B (isZero fun x => (((entry x).val / 2 ^ i : ℕ) : F2)) (c + 2) := by
  refine Computes.congr ((Computes.eq (Program.call (digits i) stored) (Computes.const (y := 0))).le (by cost)) fun x => ?_
  have below : (entry x).val / 2 ^ i % 2 < q := ((Nat.mod_le _ _).trans (Nat.div_le_self _ _)).trans_lt (ZMod.val_lt _)
  refine decide_eq_decide.2 ?_
  rw [ZMod.natCast_eq_zero_iff, ZMod.natCast_eq_zero_iff, Nat.dvd_iff_mod_eq_zero, Nat.dvd_iff_mod_eq_zero,
    Nat.mod_eq_of_lt below]

/-- A program reads every input wire of a circuit. -/
theorem read_input {q : ℕ} [NeZero q] [Arith B (ZMod q)] (digits : ExtractsDigits B q 2 c) [Bits X] (binary : InBinary q X) :
    ∀ wire ∈ inputs X, Computes B (isZero wire) (c + 4) := by
  have bits : ∀ i : Idx X, Computes B (isZero (bit i)) (c + 4) := by
    induction binary with
    | residue => exact fun i => (read_digit digits Computes.id i.val).le (by omega)
    | bit => exact fun _ => (Computes.tableCell fun x : ZMod 2 => decide (x = 0)).le (by simp)
    | pair _ _ left right =>
      rintro (i | i)
      exacts [(Program.call (left i) Computes.id.fst).le (by omega), (Program.call (right i) Computes.id.snd).le (by omega)]
    | array ι _ entry => exact fun i => (Program.call (entry i.2) (Computes.id.get (i := i.1))).le (by omega)
  rintro _ (⟨i, rfl⟩ | ⟨value, rfl⟩)
  · exact bits i
  · exact (Computes.const (y := decide (value = 0))).le (by cost)

/-- A residue is the sum of the powers of two at which its binary digits are not zero. -/
theorem sum_bits {q : ℕ} [NeZero q] (x : ZMod q) :
    ∑ i : Fin (Nat.clog 2 q), (if ((x.val / 2 ^ i.val : ℕ) : F2) = 0 then 0 else (2 : ZMod q) ^ i.val) = x := by
  have inNat : ∑ i : Fin (Nat.clog 2 q), x.val / 2 ^ i.val % 2 * 2 ^ i.val = x.val := congrArg Fin.val
    (finFunctionFinEquiv.apply_symm_apply ⟨x.val, x.val_lt.trans_le (Nat.le_pow_clog one_lt_two q)⟩)
  refine Eq.trans ?_ ((congrArg Nat.cast inNat).trans (ZMod.natCast_zmod_val x))
  rw [Nat.cast_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [ZMod.natCast_eq_zero_iff, Nat.dvd_iff_mod_eq_zero]
  rcases Nat.mod_two_eq_zero_or_one (x.val / 2 ^ i.val) with h | h <;> simp [h]

end Toolkit.Circuits
