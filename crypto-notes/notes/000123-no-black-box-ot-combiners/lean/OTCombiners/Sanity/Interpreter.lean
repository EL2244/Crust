import OTCombiners.Background.PolyTime
import Shared.Complexity.Definitions.Circuit
import Shared.Complexity.PolyTime.Calculus.Matrix
/-!
# Reductions include the paper's circuits

Definition 4.1 gives a reduction as a family of polynomial-size circuits with oracle gates. Each such family is a
`Reduction`: its advice describes the circuit, and its algorithm evaluates the gates one by one.
-/
noncomputable section
namespace OTCombiners
open Complexity Shared

variable {Q : Type} [Coded Q]

/-- An oracle gate reads the code of a question and of a position, followed by any padding, and gives the bit at that
position in the code of the answer. -/
def asGate (O : Q → Bitstring) (s : Bitstring) : Bool :=
  (ofPrefix (Q × ℕ) s).elim false fun q => (encode (O q.1)).getD q.2 false

namespace Interpreter

/-- A constant, an input or a gate. -/
abbrev Wire := Bool ⊕ ℕ ⊕ ℕ

/-- The gates, each with its arguments and, unless it is an oracle gate, its truth table; and the output. -/
abbrev Program := List (List Wire × Option (Bool → Bool → Bool)) × Wire

def wire (x values : Bitstring) : Wire → Bool :=
  Sum.elim id (Sum.elim (x.getD · false) (values.getD · false))

def arguments (G : Program) (x values : Bitstring) (j : ℕ) : Bitstring := (G.1.getD j ([], none)).1.map (wire x values)

variable (Q) in
def gateValue (G : Program) (x answer : Bitstring) (j : ℕ) (values : Bitstring) : Bool :=
  (G.1.getD j ([], none)).2.elim (asGate (fun _ : Q => answer) (arguments G x values j)) fun table =>
    table ((arguments G x values j).getD 0 false) ((arguments G x values j).getD 1 false)

variable (Q) in
/-- The values of the first gates, given one answer for each. -/
def values (G : Program) (x : Bitstring) (answers : List Bitstring) : ℕ → Bitstring
  | 0 => []
  | j + 1 => values G x answers j ++ [gateValue Q G x (answers.getD j []) j (values G x answers j)]

def program (advice : Bitstring) : Program := (ofPrefix Program advice).getD ([], .inl false)

def question (q₀ : Q) (s : Bitstring) : Q := (ofPrefix (Q × ℕ) s).elim q₀ Prod.fst

def algorithm (q₀ : Q) : OracleAlgorithm (Bitstring × View) Q Bitstring Bool where
  rounds a := (program a.1).1.length
  query a l := question q₀ <|
    (arguments (program a.1) (encode a.2) (values Q (program a.1) (encode a.2) l l.length) l.length).take a.1.length
  output a l := wire (encode a.2) (values Q (program a.1) (encode a.2) l l.length) (program a.1).2

theorem length_values (G x l j) : (values Q G x l j).length = j := by induction j <;> simp [values, *]

theorem values_append (G x l r) {j : ℕ} (h : j ≤ l.length) : values Q G x (l ++ r) j = values Q G x l j := by
  induction j with
  | zero => rfl
  | succ j ih => simp [values, ih (by omega), List.getElem?_append_left h]

theorem isPolyTime (decodable : PolyTime (ofPrefix (Q × ℕ))) (q₀ : Q) : (algorithm q₀).IsPolyTime := by
  have hq : PolyTime (question q₀) := by polytime
  have hp : PolyTime program := by polytime
  have hg : PolyTime fun a : Program × Bitstring × Bitstring × ℕ × Bitstring =>
      gateValue Q a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2 := by polytime
  have hv : PolyTime fun a : Program × Bitstring × List Bitstring => values Q a.1 a.2.1 a.2.2 a.2.2.length :=
    PTime.polyTime <| PTime.recursion (σ := fun a : Program × Bitstring × List Bitstring => values Q a.1 a.2.1 a.2.2)
      (fun a j l => l ++ [gateValue Q a.1 a.2.1 (a.2.2.getD j []) j l]) (fun _ _ => rfl)
      (.length_le (n := fun a => a.2.2.length) (by polytime) (by polytime))
      (fun _ _ h => (length_values ..).trans_le h) (by polytime) (.const []) (by polytime)
  refine ⟨by dsimp only [algorithm]; polytime, by dsimp only [algorithm]; polytime,
    by dsimp only [algorithm]; polytime, ?_⟩
  obtain ⟨M, c, computes⟩ := hq
  refine ⟨3 * c, fun a l _ => (computes _).length_le.trans ?_⟩
  rw [pow_mul]
  refine Nat.pow_le_pow_left ((Nat.succ_le_succ (codeLength_bitstring_le (List.length_take_le _ _))).trans ?_) c
  have advice := length_lt_codeLength a.1
  have pair : codeLength a = _ := codeLength_pair a.1 a.2
  calc _ ≤ 2 ^ 2 * (codeLength a + 1) := by omega
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) 2)

/-! ## The description of a circuit -/

variable {n : ℕ} (C : Circuit (Fin n) Unit) {O : Q → Bitstring}

def describeWire {s : ℕ} : Source (Fin n) s → Wire
  | .const b => .inl b
  | .input i => .inr (.inl i)
  | .gate j => .inr (.inr j)

def describe : Program :=
  (List.ofFn fun j => (List.ofFn fun a => describeWire (C.arg j a),
    if (C.gate j).arity ≤ 2 then some fun a b => (C.gate j).fn (fit [a, b]) else none), describeWire (C.out ()))

/-- The description, padded so that it is longer than every question. -/
def advice : Bitstring := encode (describe C) ++ List.replicate (n + 2) false

variable {C}

theorem arity_le (allowed : C.Over (.oracle (asGate O) n)) (j) : (C.gate j).arity ≤ n + 2 :=
  (allowed j).elim (le_add_left ·) (le_add_right ·.1)

theorem run_algorithm (allowed : C.Over (.oracle (asGate O) n)) (q₀ : Q) (v : View) :
    (algorithm q₀).run O (advice C, v) = C.eval (fit (encode v)) () := by
  have described : program (advice C) = describe C := by simp [program, advice]
  have right (j : ℕ) (hj : j ≤ C.size) : ∀ i : Fin C.size, i < j →
      (values Q (describe C) (encode v) ((algorithm q₀).answers O (advice C, v) j) j).getD i false =
        C.value (fit (encode v)) i := by
    induction j with
    | zero => simp
    | succ j ih =>
      specialize ih (by omega)
      have length := (algorithm q₀).length_answers O (advice C, v) j
      rw [values, OracleAlgorithm.answers, values_append _ _ _ _ length.ge]
      generalize (algorithm q₀).answers O (advice C, v) j = l at *
      intro i hi
      obtain earlier | rfl := Nat.lt_succ_iff_lt_or_eq.1 hi
      · simpa [List.getElem?_append_left, length_values, earlier] using ih i earlier
      obtain ⟨y, value, args⟩ : ∃ y, C.value (fit (encode v)) i = (C.gate i).fn y ∧
          arguments (describe C) (encode v) (values Q (describe C) (encode v) l i) i = List.ofFn y := by
        rw [Circuit.value]
        refine ⟨_, rfl, ?_⟩
        generalize values Q (describe C) (encode v) l i = known at ih
        simp only [arguments, describe, List.getD_eq_getElem?_getD, List.getElem?_ofFn, i.2, dite_true,
          Option.getD_some, List.map_ofFn]
        refine congrArg List.ofFn (funext fun a => ?_)
        split <;> rename_i source <;> simp only [Function.comp, source]
        exacts [rfl, rfl, ih _ (C.acyclic _ _ _ source)]
      have short : (List.ofFn y).length ≤ (advice C).length := by simpa [advice] using le_add_left (arity_le allowed i)
      have asked : (algorithm q₀).query (advice C, v) l = question q₀ (List.ofFn y) := by
        simp only [algorithm, described, length, args, List.take_of_length_le short]
      suffices gateValue Q (describe C) (encode v) (O (question q₀ (List.ofFn y))) i
          (values Q (describe C) (encode v) l i) = (C.gate i).fn y by
        simpa [length_values, length, asked, value] using this
      rw [gateValue, args]
      by_cases binary : (C.gate i).arity ≤ 2
      · have : fit [(List.ofFn y).getD 0 false, (List.ofFn y).getD 1 false] = y := by
          funext ⟨a, ha⟩
          obtain rfl | rfl : a = 0 ∨ a = 1 := by omega
          all_goals simp [fit, ha]
        simpa [describe, binary] using congrArg (C.gate i).fn this
      · rw [((allowed i).resolve_left binary).2]
        cases h : ofPrefix (Q × ℕ) (List.ofFn y) <;> simp [describe, binary, asGate, question, h]
  have rounds : (algorithm q₀).rounds (advice C, v) = C.size := by simp [algorithm, described, describe]
  have length := (algorithm q₀).length_answers O (advice C, v) C.size
  specialize right _ le_rfl
  rw [OracleAlgorithm.run, rounds]
  generalize (algorithm q₀).answers O (advice C, v) C.size = l at *
  simp only [algorithm, described, length, Circuit.eval, show (describe C).2 = describeWire (C.out ()) from rfl]
  cases C.out ()
  exacts [rfl, rfl, right _ (Fin.is_lt _)]

theorem exists_length_advice_le : ∃ L, PolyBounded L ∧ ∀ (n : ℕ) (C : Circuit (Fin n) Unit),
    C.Over (.oracle (asGate O) n) → C.size ≤ n → (advice C).length ≤ L n := by
  obtain ⟨k, table⟩ := (Set.finite_range (codeLength : Option (Bool → Bool → Bool) → ℕ)).bddAbove
  refine ⟨fun n => n * ((n + 2) * (2 * n + 9 + 1) + 1 + k + 1 + 1) + 1 + (2 * n + 9) + 1 + (n + 2), by fun_prop,
    fun n C allowed size => ?_⟩
  have wire (w : Source (Fin n) C.size) : codeLength (describeWire w) ≤ 2 * n + 9 := by
    obtain i | b | j := w
    · have := size_enc_nat i
      rw [codeLength_eq]
      show 3 + (1 + (enc i.1).size + 1) + 1 ≤ _
      omega
    · exact le_add_left (show codeLength (.inl b : Wire) ≤ 9 by cases b <;> decide)
    · have := size_enc_nat j
      rw [codeLength_eq]
      show 3 + (3 + (enc j.1).size + 1) + 1 ≤ _
      omega
  rw [advice, List.length_append, List.length_replicate, ← codeLength, describe, codeLength_pair]
  refine Nat.add_le_add_right (Nat.succ_le_succ (Nat.add_le_add (codeLength_list_le (by simpa) ?_) (wire _))) _
  refine List.forall_mem_ofFn_iff.2 fun j => (codeLength_pair _ _).trans_le ?_
  exact Nat.succ_le_succ (Nat.add_le_add
    (codeLength_list_le (by simpa using arity_le allowed j) (List.forall_mem_ofFn_iff.2 fun _ => wire _))
    (table ⟨_, rfl⟩))

end Interpreter

/-- **Every family of polynomial-size oracle circuits is a reduction.** The circuit for `κ` reads the code of the view,
cut or padded with zeros to `size κ` bits. -/
theorem exists_reduction_of_circuits {m : ℕ} (O : Call m ⊕ View → Bitstring) {size : ℕ → ℕ} (small : PolyBounded size)
    {D : ∀ κ, Tape (size κ) → Bool} (circuits : ∀ κ, InSize (.oracle (asGate O) (size κ)) (D κ) (size κ)) :
    ∃ R : Reduction (Call m ⊕ View), ∀ v, R.run O v = D v.κ (fit (encode v)) := by
  choose C allowed gates eval using circuits
  obtain ⟨L, hL, short⟩ := Interpreter.exists_length_advice_le (O := O)
  have decodable : PolyTime (ofPrefix ((Call m ⊕ View) × ℕ)) := by polytime
  exact ⟨⟨_, fun κ => Interpreter.advice (C κ), Interpreter.isPolyTime decodable (.inr default),
    (hL.comp small).mono fun κ => short _ _ (allowed κ) (gates κ)⟩,
    fun v => (Interpreter.run_algorithm (allowed v.κ) _ v).trans (congrFun₂ (eval v.κ) _ _)⟩

end OTCombiners
