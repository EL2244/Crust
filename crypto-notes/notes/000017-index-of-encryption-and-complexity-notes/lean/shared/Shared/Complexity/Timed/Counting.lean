import Shared.Complexity.Timed.Linear

/-!
# Between binary and unary in linear time

Counting the cells of a stack, finding the cell with a given number, and laying out a given number of cells. Each takes
one pass for each binary digit, and the passes halve or double in length, so that together they take linear time.
-/

noncomputable section

namespace Complexity.Timed

open Function

/-- The number with the given binary digits, lowest first. -/
def ofDigits : List Bool → ℕ
  | [] => 0
  | b :: l => 2 * ofDigits l + b.toNat

theorem ofDigits_eq (l : List Bool) : ofDigits l = Nat.ofDigits 2 (l.map Bool.toNat) := by
  induction l <;> simp [ofDigits, Nat.ofDigits_cons, Nat.add_comm, *]

/-- Every other member of a list, beginning with the first (`true`) or the second. -/
def everyOther : Bool → List Bool → List Bool
  | _, [] => []
  | true, b :: l => b :: everyOther false l
  | false, _ :: l => everyOther true l

@[simp] theorem length_everyOther (first : Bool) (l : List Bool) :
    (everyOther first l).length = (l.length + first.toNat) / 2 := by
  induction l generalizing first <;> cases first <;> simp [everyOther, *]
  omega

theorem getElem?_everyOther (b : Bool) (l : List Bool) (j : ℕ) : (everyOther (!b) l)[j]? = l[2 * j + b.toNat]? := by
  induction l generalizing b j with
  | nil => simp [everyOther]
  | cons x l ih =>
    cases b
    · cases j
      · rfl
      · exact ih true _
    · exact ih false j

/-- One pass keeps every other bit, in reverse order, and puts the parity of the length on top. -/
theorem inTime_halve (first : Bool) : InTime (fun x => x)
    (fun x => (first ^^ decide (x.length % 2 = 1)) :: (everyOther first x).reverse) List.length := by
  let f (y : List Bool) (b : Bool) := if y.head? = some true then false :: b :: y.tail else true :: y.tail
  have result (x : List Bool) (first y) :
      x.foldl f (first :: y) = (first ^^ decide (x.length % 2 = 1)) :: ((everyOther first x).reverse ++ y) := by
    induction x generalizing first y with
    | nil => simp [everyOther]
    | cons b x ih => cases first <;> refine (ih _ _).trans ?_ <;> simp [everyOther] <;> grind
  refine ((InTime.foldl f [first] (fun b => .peek .output fun top =>
    .pop .output ;; if top = some true then .push .output b ;; .push .output false else .push .output true) 4
    fun b s t => .peek (.seq (.pop ?_))).congr (by simp [result])).mono ⟨2, fun x => ?_⟩
  · simp only [f]
    split
    · exact .seq (.push (.push (by simp; omega)))
    · exact .push (by simp; omega)
  · have := first.toNat_le
    simp [result]
    omega

/-- The digits of the length, highest first, are found by halving the input again and again. -/
theorem exists_inTime_digits : ∃ digits : List Bool → List Bool,
    (∀ x, ofDigits (digits x) = x.length ∧ 2 ^ (digits x).length ≤ 2 * x.length + 1) ∧
    InTime (fun x => x) (fun x => (digits x).reverse) List.length := by
  let p : Prog Slot := .loop .input (.assign (inTime_halve false) .input .input ;;
    .peek .input fun digit => .pop .input ;; .push .output (digit.getD false))
  have count (n : ℕ) : ∃ l, ofDigits l = n ∧ 2 ^ l.length ≤ max 1 (2 * n) ∧ ∀ s t, (s .input).length = n →
      Ends p s t fun s' t' => s' .output = l.reverse ++ s .output ∧ t' ≤ t + 20 * n + 1 := by
    induction n using Nat.strong_induction_on with | _ n ih
    rcases n.eq_zero_or_pos with rfl | pos
    · exact ⟨[], rfl, le_rfl, fun s t hs => .exit (by simpa using hs) ⟨rfl, le_rfl⟩⟩
    obtain ⟨l, value, short, rest⟩ := ih (n / 2) (by omega)
    refine ⟨decide (n % 2 = 1) :: l, ?_, by rw [List.length_cons, Nat.pow_succ]; omega, fun s t hs => ?_⟩
    · by_cases odd : n % 2 = 1 <;> simp [ofDigits, odd] <;> omega
    refine .again (List.ne_nil_of_length_pos (hs ▸ pos)) <| .seq <| .assign _ rfl <| .peek <| .seq <| .pop <| .push <|
      (rest _ _ (by simp [hs])).mono fun s' t' ⟨result, time⟩ => ⟨by simpa [hs] using result, by omega⟩
  choose digits value short run using count
  exact ⟨fun x => digits x.length, fun x => ⟨value _, (short _).trans (by omega)⟩, .of_prog p 20 fun x =>
    (run x.length _ 0 rfl).mono fun s t ⟨result, time⟩ => ⟨by simpa [initial] using result, by omega⟩⟩

/-- A number is laid out in unary by Horner's rule, from its digits with the highest first. -/
theorem inTime_unary : InTime List.reverse (fun l => List.replicate (ofDigits l) true) fun l => l.length + ofDigits l := by
  let f (y : List Bool) (b : Bool) := (cond b (StackOp.push true) .keep).apply (y ++ y)
  have result (l : List Bool) : l.reverse.foldl f [] = List.replicate (ofDigits l) true := by
    induction l with
    | nil => rfl
    | cons b l ih =>
      rw [List.reverse_cons, List.foldl_append, ih]
      cases b <;> simp [f, ofDigits, StackOp.apply, Nat.two_mul, List.replicate_succ]
  refine (((InTime.foldl f [] (fun b => .prepend (InTime.self (i := fun x => x)) .output .output ;;
    .op .output (cond b (.push true) .keep)) 2 fun b s t => .seq (.prepend _ rfl (.op ?_))).pull List.reverse).congr
      fun l => (result l).symm).mono (.of_le fun l => by rw [result]; simp)
  cases b <;> simp [f, StackOp.apply] <;> omega

variable {K : Type} [DecidableEq K] {index k : K}

/-- Bring the bit whose number is on the stack `index` to the top of the stack `k`. Each digit selects half of the bits. -/
def Prog.seek (index k : K) : Prog K :=
  .forEach index fun b => .assign (inTime_halve (!b)) k k ;; .pop k ;; .assign (InTime.reverse (i := fun x => x)) k k

theorem ends_seek (ne : index ≠ k) (s : Store K) (t : ℕ) : Ends (.seek index k) s t fun s' t' =>
    (s' k).head? = (s k)[ofDigits (s index)]? ∧ t' ≤ t + 6 * (s k).length + 10 * (s index).length + 1 := by
  induction h : s index generalizing s t with
  | nil => exact .exit h ⟨List.head?_eq_getElem?, by omega⟩
  | cons b l ih =>
    refine .forEach_cons h <| .seq <| .assign _ rfl <| .seq <| .pop <| .assign _ rfl <|
      (ih _ _ (by simp [ne])).mono fun s' t' ⟨result, time⟩ => ⟨?_, ?_⟩
    · simpa [ne.symm, getElem?_everyOther, ofDigits] using result
    · have := (!b).toNat_le
      simp [ne.symm] at time ⊢
      omega

end Complexity.Timed
