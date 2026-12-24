import LargeCoefficients.Formula.Size
/-!
# Each half of the formula can be filled in

Running the circuit on two inputs, and writing every number in binary, satisfies all clauses except possibly those that
compare the two inputs bit by bit.
-/
namespace LargeCoefficients
open ProofSystems Complexity

section
variable {V : Type} {K : ℕ} {x : V → Bool}

@[simp] theorem holds_conj {α : Type} [Fintype α] [Coded α] {Φ : α → CNF V} : (conj Φ).Holds x ↔ ∀ a, (Φ a).Holds x := by
  simp only [CNF.Holds, mem_conj]; grind

@[simp] theorem holds_append {Φ Ψ : CNF V} : (Φ ++ Ψ).Holds x ↔ Φ.Holds x ∧ Ψ.Holds x := List.forall_mem_append

/-- The carry into position `i` when `a` and `b` are added as words of `K` bits. -/
def carry (K a b i : ℕ) : Bool := BitVec.carry i (.ofNat K a) (.ofNat K b) false

/-- The word `A` has the bits of `a`. -/
def Spells (x : V → Bool) (A : Word V K) (a : ℕ) : Prop := ∀ i, x (A i) = a.testBit i

theorem holds_adder {A B S : Word V K} {d : Word V (K + 1)} (a b s : ℕ) (sum : a + b = s) (fits : s < 2 ^ K)
    (h : Spells x A a ∧ Spells x B b ∧ Spells x S s ∧ ∀ i, x (d i) = carry K a b i) : (adder A B S d).Holds x := by
  obtain ⟨hA, hB, hS, hd⟩ := h
  subst sum
  have first : carry K a b 0 = false := BitVec.carry_zero
  have no_overflow : carry K a b K = false := by
    rw [carry, BitVec.carry_width]
    simpa [Nat.mod_eq_of_lt (by omega : a < 2 ^ K), Nat.mod_eq_of_lt (by omega : b < 2 ^ K)]
  have digit (n : ℕ) (i : Fin K) : n.testBit i = (BitVec.ofNat K n).getLsbD i := by simp only [BitVec.getLsbD_ofNat]; simp
  simp only [adder, fullAdder, holds_append, holds_conj]
  refine ⟨by simp [CNF.Holds, Clause.Holds, hd, no_overflow, first], fun i t => ?_⟩
  simp only [CNF.Holds, Clause.Holds, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
    exists_eq_or_imp, exists_eq_left, hA i, hB i, hS i, hd, Fin.val_succ, Fin.val_castSucc, digit, carry,
    BitVec.ofNat_add, BitVec.getLsbD_add i.isLt, BitVec.carry_succ]
  generalize (BitVec.ofNat K a).getLsbD i = p, (BitVec.ofNat K b).getLsbD i = q, BitVec.carry i _ _ false = r
  revert p q r t
  decide

theorem holds_constant {A : Word V K} {n : ℕ} (h : Spells x A n) : (constant A n).Holds x :=
  holds_conj.2 fun i => by simp [CNF.Holds, Clause.Holds, h i]

end

namespace NumberCircuit
variable {ι Γ : Type} (C : NumberCircuit ι Γ) {K b T : ℕ}

/-- The two numbers that are added at a gate, or in the comparison of the output with `U`. -/
def addends (c : ι → ℕ) (U : ℕ) (side : Bool) : Option (ι ⊕ Γ) → ℕ × ℕ
  | none => (min U (C.value c C.out), max U (C.value c C.out) - min U (C.value c C.out))
  | some (.inl _) => (0, 0)
  | some (.inr g) =>
    let a side := C.value c (C.arg g side)
    let s := C.value c (.inr g)
    match C.op g with
    | .add => (a false, a true)
    | .max => (a side, s - a side)
    | .min => (s, a side - s)

/-- The assignment that runs each half of the formula on its input `c half`. -/
def run (K T : ℕ) (c : Bool → ι → ℕ) : Var ι Γ K → Bool := fun (half, g, register, i) =>
  let U := if half then T - 1 else T
  match register, g with
  | .value, _ => (g.elim U (C.value (c half))).testBit i
  | .difference side, _ => (C.addends (c half) U side g).2.testBit i
  | .carry side, _ => carry K (C.addends (c half) U side g).1 (C.addends (c half) U side g).2 i
  | .selector, some (.inr g) => C.value (c half) (C.arg g true) = C.value (c half) (.inr g)
  | .selector, _ => false

variable {C} {c : Bool → ι → ℕ}

theorem holds_gateClauses (fits : ∀ half g, C.value (c half) g < 2 ^ K) (half g) :
    (C.gateClauses K half g).Holds (C.run K T c) := by
  have value := C.value_gate (c half) g
  cases op : C.op g <;> simp only [gateClauses, op, Op.apply, holds_conj, holds_append, zeroIf] at value ⊢
  case add => exact holds_adder _ _ _ value.symm (fits ..) (by simp [Spells, run, Var.value, Var.carry, addends, op])
  case max =>
    refine fun side => ⟨holds_adder (C.value (c half) (C.arg g side)) _ _ (Nat.add_sub_cancel' (by cases side <;> omega))
      (fits half (.inr g)) (by simp [Spells, run, Var.value, Var.difference, Var.carry, addends, op]), fun i => ?_⟩
    simp only [CNF.Holds, Clause.Holds, List.mem_cons, List.not_mem_nil, or_false, forall_eq, exists_eq_or_imp,
      exists_eq_left, run, Var.selector, Var.difference, addends, op]
    exact or_iff_not_imp_left.2 fun h => by rw [Nat.sub_eq_zero_of_le (by cases side <;> grind), Nat.zero_testBit]
  case min =>
    refine fun side => ⟨holds_adder (C.value (c half) (.inr g)) _ _ (Nat.add_sub_cancel' (by cases side <;> omega))
      (fits half (C.arg g side)) (by simp [Spells, run, Var.value, Var.difference, Var.carry, addends, op]), fun i => ?_⟩
    simp only [CNF.Holds, Clause.Holds, List.mem_cons, List.not_mem_nil, or_false, forall_eq, exists_eq_or_imp,
      exists_eq_left, run, Var.selector, Var.difference, addends, op]
    exact or_iff_not_imp_left.2 fun h => by rw [Nat.sub_eq_zero_of_le (by cases side <;> grind), Nat.zero_testBit]

theorem holds_outputClauses (above : T ≤ C.value (c false) C.out) (below : C.value (c true) C.out ≤ T - 1)
    (fits : C.value (c false) C.out < 2 ^ K) : (C.outputClauses K T).Holds (C.run K T c) := by
  simp only [outputClauses, holds_append]
  refine ⟨⟨⟨holds_constant ?_, holds_adder _ _ _ (Nat.add_sub_cancel' above) fits ?_⟩, holds_constant ?_⟩,
    holds_adder _ _ _ (Nat.add_sub_cancel' below) (by omega) ?_⟩ <;>
  simp [Spells, run, Var.value, Var.difference, Var.carry, addends, above, below]

/-- If the circuit accepts the first input and rejects the second, a clause can fail only because of one particular input
bit, which is then 1 in the first and 0 in the second. -/
theorem exists_bit_of_clause [Fintype ι] [Coded ι] [Fintype Γ] [Coded Γ] [Nonempty (ι × Fin b)] {D}
    (mem : D ∈ C.formula K b T) : ∃ bit : ι × Fin b, ∀ c : Bool → ι → ℕ, (∀ half i, c half i < 2 ^ b) →
      (∀ half g, C.value (c half) g < 2 ^ K) → T ≤ C.value (c false) C.out → C.value (c true) C.out < T →
      ¬D.Holds (C.run K T c) → (c false bit.1).testBit bit.2 = true ∧ (c true bit.1).testBit bit.2 = false := by
  obtain ⟨any⟩ := ‹Nonempty (ι × Fin b)›
  simp only [formula, List.mem_append, mem_conj] at mem
  obtain ⟨e | g, mem⟩ | mem := mem
  · obtain ⟨i, mem⟩ := mem_conj.1 mem
    split_ifs at mem with low
    · obtain rfl := List.mem_singleton.1 mem
      exact ⟨(e, ⟨i, low⟩), fun c _ _ _ _ => by simp [Clause.Holds, run, Var.value]⟩
    · refine ⟨any, fun c short _ _ _ fails => (fails ?_).elim⟩
      have zero (half) : (c half e).testBit i = false :=
        Nat.testBit_lt_two_pow ((short half e).trans_le (Nat.pow_le_pow_right two_pos (not_lt.1 low)))
      obtain rfl | rfl := List.mem_pair.1 mem <;> simp [Clause.Holds, run, Var.value, zero]
  · obtain ⟨half, mem⟩ := mem_conj.1 mem
    exact ⟨any, fun c _ fits _ _ fails => (fails (holds_gateClauses fits half g D mem)).elim⟩
  · exact ⟨any, fun c _ fits above below fails => (fails (holds_outputClauses above (by omega) (fits ..) D mem)).elim⟩

end NumberCircuit
end LargeCoefficients
