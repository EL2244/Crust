import Shared.Complexity.Machines.StackMachine
import Shared.Complexity.Definitions.Encoding

/-! Machines with stacks that read one bit of the input in every step, and so take linear time. One of them takes the square
root of a number in unary. -/

namespace Complexity

/-- From its state, the next bit of the input and the tops of its stacks, the machine obtains a new state, an operation on each
stack and perhaps a bit to print. -/
abbrev OnePass (Q K : Type) : Type := Q → Bool → (K → Option Bool) → Q × (K → StackOp) × Option Bool

namespace OnePass

variable {Q K : Type}

/-- What the machine prints, from the state `q` and the stacks `s`. -/
def output (T : OnePass Q K) (q : Q) (s : K → List Bool) : List Bool → List Bool
  | [] => []
  | b :: x =>
    let a := T q b fun k => (s k).head?
    a.2.2.toList ++ output T a.1 (fun k => (a.2.1 k).apply (s k)) x

/-- A Turing machine prints `first` and then the output of one pass, in linear time. -/
theorem exists_machine [Finite Q] [Finite K] (T : OnePass Q K) (start : Q) (first : Option Bool) :
    ∃ M : TuringMachine, ∀ x, M.Outputs x (first.toList ++ T.output start (fun _ => []) x) (2 * (x.length + 2)) := by
  let S : StackMachine (Option Q) K := ⟨none, fun q cell top => match q, cell with
    | none, _ => { next := some (some start), print := first }
    | some _, none => { next := none }
    | some q, some b => ⟨some (some (T q b top).1), .right, (T q b top).2.1, (T q b top).2.2⟩⟩
  have pass (x rest : List Bool) : ∀ i q s o, x.drop i = rest → ∃ i' s',
      (S.step x)^[rest.length + 1] ⟨some (some q), i + 1, s, o⟩ = ⟨none, i', s', o ++ T.output q s rest⟩ := by
    induction rest with
    | nil =>
      intro i q s o drop
      have blank : x[i]? = none := by rw [← List.head?_drop, drop]; rfl
      simp [StackMachine.step, TuringMachine.inputCell, blank, S, output]
    | cons b rest ih =>
      intro i q s o drop
      have cell : x[i]? = some b := by rw [← List.head?_drop, drop]; rfl
      have inside := (List.getElem?_eq_some_iff.1 cell).1
      have head : min (((i + 1 : ℕ) : ℤ) + 1).toNat (x.length + 1) = i + 1 + 1 := by omega
      rw [List.length_cons, Function.iterate_succ_apply, StackMachine.step]
      simp only [TuringMachine.inputCell, cell, output, ← List.append_assoc]
      have := ih (i + 1) (T q b fun k => (s k).head?).1 (fun k => ((T q b fun k => (s k).head?).2.1 k).apply (s k))
        (o ++ (T q b fun k => (s k).head?).2.2.toList) (by rw [← List.tail_drop, drop]; rfl)
      rwa [← head] at this
  have := Fintype.ofFinite Q
  obtain ⟨M, outputs, -⟩ := S.exists_machine
  refine ⟨M, fun x => (outputs ..).2 ?_⟩
  obtain ⟨i, s, eq⟩ := pass x x 0 start (fun _ => []) first.toList rfl
  have begin : S.step x ⟨some S.start, 1, fun _ => [], []⟩ = ⟨some (some start), 0 + 1, fun _ => [], first.toList⟩ := by
    simp [StackMachine.step, S, Move.offset, StackOp.apply]
  rw [StackMachine.run, Function.iterate_succ_apply, begin, eq]
  exact ⟨rfl, rfl⟩

/-- A state in which the machine prints what it reads. -/
theorem output_of_copies {T : OnePass Q K} {q : Q} (h : ∀ b top, T q b top = (q, fun _ => .keep, some b))
    (s : K → List Bool) (x : List Bool) : T.output q s x = x := by
  induction x generalizing s <;> simp [output, *]

/-! ## Square roots

A number is coded as one pair `true, false` for each unit, and then `false`. After printing `k` units the machine has `2k`
tokens, and it moves one from the stack `d` to the other for each unit that it reads. The unit after that completes the next
square: the machine prints a unit, adds two tokens and turns round. -/

/-- The state is `none` once the number has ended. Otherwise it is the stack `d` and, in the middle of a unit, whether that
unit completes a square. -/
def sqrt : OnePass (Option (Bool × Option Bool)) Bool
  | none, b, _ => (none, fun _ => .keep, some b)
  | some (_, none), false, _ => (none, fun _ => .keep, some false)
  | some (d, none), true, top =>
    (some (d, some (top d).isNone), fun k => if k = d then .pop else .push true, if (top d).isNone then some true else none)
  | some (d, some false), _, _ => (some (d, none), fun _ => .keep, none)
  | some (d, some true), _, _ => (some (!d, none), fun k => if k = d then .keep else .push true, some false)

theorem output_sqrt_from (rest : List Bool) (m k : ℕ) (d : Bool) (s : Bool → List Bool)
    (tokens : (s d).length + (s !d).length = 2 * k) :
    sqrt.output (some (d, none)) s (encode m ++ rest) = encode (Nat.sqrt (k * k + (s !d).length + m) - k) ++ rest := by
  have succ (m : ℕ) : encode (m + 1) = true :: false :: encode m := rfl
  induction m generalizing k d s with
  | zero =>
    rw [Nat.sub_eq_zero_of_le (Nat.le_of_lt_succ (Nat.sqrt_lt.2 (by rw [Nat.succ_mul_succ]; omega)))]
    exact congrArg (false :: ·) (output_of_copies (T := sqrt) (q := none) (fun _ _ => rfl) _ rest)
  | succ m ih =>
    cases source : s d with
    | nil =>
      rw [source, List.length_nil] at tokens
      have square : k * k + (s !d).length + (m + 1) = (k + 1) * (k + 1) + m := by rw [Nat.succ_mul_succ]; omega
      have reached : k + 1 ≤ Nat.sqrt ((k + 1) * (k + 1) + m) := Nat.le_sqrt.2 (Nat.le_add_right ..)
      rw [square, show Nat.sqrt ((k + 1) * (k + 1) + m) - k = Nat.sqrt ((k + 1) * (k + 1) + m) - (k + 1) + 1 by omega]
      simp only [succ, List.cons_append, output, sqrt, source, List.head?_nil, Option.isNone_none]
      rw [ih (k + 1)] <;> simp [StackOp.apply, source]
      omega
    | cons b l =>
      rw [source, List.length_cons] at tokens
      rw [succ]
      simp only [List.cons_append, output, sqrt, source, List.head?_cons, Option.isNone_some]
      rw [ih k] <;> simp [StackOp.apply, source, Nat.add_assoc, Nat.add_comm 1 m]
      omega

theorem output_sqrt (n : ℕ) (rest : List Bool) :
    sqrt.output (some (true, none)) (fun _ => []) (encode n ++ rest) = encode (Nat.sqrt n) ++ rest := by
  simpa using output_sqrt_from rest n 0 true (fun _ => []) rfl

end OnePass

end Complexity
