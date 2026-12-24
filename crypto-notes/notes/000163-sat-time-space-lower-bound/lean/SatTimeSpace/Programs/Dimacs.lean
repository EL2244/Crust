import SatTimeSpace.Definitions.Formulas
/-!
# Evaluating a formula in one pass over its DIMACS text

The scanner reads one character at a time. It remembers the literal that it is reading, whether the
present clause is true so far, and whether all earlier clauses were. It counts the header as a true
clause, and ignores everything from a second header on. A variable whose number exceeds `cap` is
treated as the variable `cap`, which keeps the numbers short on every input.
-/
namespace SatTimeSpace.Programs
open ProofSystems (CNF)

structure Scanner where
  (started finished negated : Bool)
  index : ℕ
  (clause formula : Bool)

def Scanner.initial : Scanner := ⟨false, false, false, 0, false, true⟩

/-- The characters are, in the order of their codes: the end of a line, the space, the minus sign, the
digits and the letters of `cnf`, and `p`. -/
def Scanner.step (v : ℕ → Bool) (cap : ℕ) (s : Scanner) (ch : ℕ) : Scanner :=
  if ch ≤ 10 then { s with formula := s.formula && (s.clause || s.finished), clause := false, index := 0 }
  else if ch ≤ 32 then
    { s with
      clause := s.clause || (s.index != 0 && (v s.index ^^ s.negated)), negated := false, index := 0 }
  else if ch ≤ 45 then { s with negated := true }
  else if ch ≤ 111 then { s with index := min (s.index * 10 + (ch - 48)) cap }
  else { s with finished := s.started, started := true, clause := true }

/-- The number `n` with more binary digits appended. -/
def appendBits (n : ℕ) (l : List Bool) : ℕ := l.foldl (fun n b => n + n + b.toNat) n

def Scanner.scan (v : ℕ → Bool) (cap : ℕ) (s : Scanner) (x : List Bool) : Scanner :=
  if _ : 8 ≤ x.length then (s.step v cap (appendBits 0 (x.take 8))).scan v cap (x.drop 8) else s
termination_by x.length
decreasing_by rw [List.length_drop]; omega

/-- The scanner's verdict on the text `x`, when the variable written `j` has the value `v j`. -/
def verdict (v : ℕ → Bool) (cap : ℕ) (x : List Bool) : Bool := (Scanner.initial.scan v cap x).formula

/-! ## The text, piece by piece -/

theorem dimacs_write (φ : CNF ℕ) : dimacs.write φ =
    [112, 32, 99, 110, 102, 32].flatMap (binary 8) ++ dimacs.numeral (numVariables φ) ++ binary 8 32 ++
      dimacs.numeral φ.length ++ binary 8 10 ++ φ.flatMap dimacs.clause := by
  have header : dimacs.header =
    some ([112, 32, 99, 110, 102, 32].flatMap (binary 8), binary 8 32, binary 8 10) := by decide +kernel
  have plain : ∀ l : List (List Bool), dimacs.and.intercalate l = l.flatten := fun l => by
    induction l with
    | nil => rfl
    | cons a l ih => cases l with
      | nil => rfl
      | cons b l => rw [List.intercalate_cons_cons, ih, List.append_assoc]; rfl
  rw [Format.write, header, plain]
  exact List.append_nil _

namespace Scanner
variable {v : ℕ → Bool} {cap : ℕ} {s : Scanner} {rest : List Bool}

theorem scan_short (short : rest.length < 8) : s.scan v cap rest = s := by rw [scan, dite_eq_right (by omega)]

theorem scan_char {ch : ℕ} (h : ch < 128) :
    s.scan v cap (binary 8 ch ++ rest) = (s.step v cap ch).scan v cap rest := by
  have value : ∀ ch < 128, appendBits 0 (binary 8 ch) = ch := by decide +kernel
  have length : (binary 8 ch).length = 8 := rfl
  rw [scan, dite_eq_left (by simp [length]), List.take_left' length, List.drop_left' length, value ch h]

theorem scan_numeral (n : ℕ) {a b negated clause formula : Bool} :
    scan v cap ⟨a, b, negated, 0, clause, formula⟩ (dimacs.numeral n ++ rest) =
      scan v cap ⟨a, b, negated, min n cap, clause, formula⟩ rest := by
  have digits (L : List ℕ) (small : ∀ d ∈ L, d < 10) (rest : List Bool) :
      scan v cap ⟨a, b, negated, 0, clause, formula⟩ (L.reverse.flatMap dimacs.digit ++ rest) =
      scan v cap ⟨a, b, negated, min (Nat.ofDigits 10 L) cap, clause, formula⟩ rest := by
    induction L generalizing rest with
    | nil => simp
    | cons d L ih =>
      obtain ⟨lowest, higher⟩ := List.forall_mem_cons.1 small
      rw [List.reverse_cons, List.flatMap_append, List.append_assoc, ih higher, List.flatMap_singleton,
        show dimacs.digit d = binary 8 (48 + d) from rfl, scan_char (by omega), step, ite_eq_right (by omega),
        ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega), Nat.ofDigits_cons]
      congr 2
      dsimp only
      omega
  rw [Format.numeral]
  split_ifs with zero
  · simpa [zero] using digits [0] (by simp) rest
  · rw [digits (Nat.digits dimacs.base n) fun _ => Nat.digits_lt_base (by decide),
      show dimacs.base = 10 from rfl, Nat.ofDigits_digits]

theorem scan_literal (positive : cap ≠ 0) (l : ℕ × Bool) (clause formula : Bool) :
    scan v cap ⟨true, false, false, 0, clause, formula⟩
        (dimacs.sign l.2 ++ (dimacs.numeral (l.1 + 1) ++ (binary 8 32 ++ rest))) =
      scan v cap ⟨true, false, false, 0, clause || v (min (l.1 + 1) cap) == l.2, formula⟩ rest := by
  have signs : dimacs.sign true = [] ∧ dimacs.sign false = binary 8 45 := by decide +kernel
  have named : (min (l.1 + 1) cap != 0) = true := bne_iff_ne.2 (by omega)
  cases l.2 <;> simp [signs, scan_char, scan_numeral, step, named]

theorem scan_clause (positive : cap ≠ 0) (C : ProofSystems.Clause ℕ) (clause formula : Bool) :
    scan v cap ⟨true, false, false, 0, clause, formula⟩ (dimacs.clause C ++ rest) =
      scan v cap ⟨true, false, false, 0, false,
        formula && (clause || C.any fun l => v (min (l.1 + 1) cap) == l.2)⟩ rest := by
  have words : dimacs.openClause = [] ∧ dimacs.or = binary 8 32 ∧
    dimacs.closeClause = binary 8 32 ++ binary 8 48 ++ binary 8 10 := by decide +kernel
  simp only [Format.clause, words, List.nil_append, List.append_assoc]
  induction C generalizing clause with
  | nil => simp [scan_char, step]
  | cons l C ih =>
    cases C with
    | nil =>
      rw [List.map_singleton, List.intercalate_singleton, List.append_assoc, scan_literal positive]
      simp [scan_char, step]
    | cons l' C =>
      simp only [List.map_cons, List.intercalate_cons_cons, List.append_assoc] at ih ⊢
      rw [scan_literal positive, ih, List.any_cons (a := l), Bool.or_assoc]

theorem scan_write (positive : cap ≠ 0) (φ : CNF ℕ) :
    initial.scan v cap (dimacs.write φ ++ rest) = scan v cap ⟨true, false, false, 0, false,
      φ.all fun C => C.any fun l => v (min (l.1 + 1) cap) == l.2⟩ rest := by
  have clauses : ∀ formula,
      scan v cap ⟨true, false, false, 0, false, formula⟩ (φ.flatMap dimacs.clause ++ rest) =
      scan v cap ⟨true, false, false, 0, false,
        formula && φ.all fun C => C.any fun l => v (min (l.1 + 1) cap) == l.2⟩ rest := by
    induction φ with
    | nil => simp
    | cons C φ ih => simp only [List.flatMap_cons, List.append_assoc, scan_clause positive, ih,
        Bool.false_or, Bool.and_assoc, List.all_cons, implies_true]
  simp [dimacs_write, initial, scan_char, scan_numeral, step, clauses]

/-- After a second header the verdict stands. -/
theorem scan_finished (started : s.started) (finished : s.finished) :
    (s.scan v cap rest).formula = s.formula := by
  fun_induction scan v cap s rest with
  | case1 s x _ ih => rw [ih] <;> unfold step <;> split_ifs <;> simp [started, finished]
  | case2 => rfl

end Scanner

/-! ## The verdict -/

/-- The text consists of φ and perhaps a second formula. -/
def BeginsWith (x : List Bool) (φ : CNF ℕ) : Prop :=
  x = dimacs.write φ ∨ ∃ ψ, x = dimacs.write φ ++ dimacs.write ψ

variable {x : List Bool} {φ : CNF ℕ} {cap : ℕ}

open Scanner in
/-- **The scanner evaluates the formula**, if none of its variables exceeds `cap`. -/
theorem BeginsWith.verdict_iff (h : BeginsWith x φ) (positive : cap ≠ 0)
    (below : ∀ C ∈ φ, ∀ l ∈ C, l.1 < cap) (v : ℕ → Bool) :
    verdict v cap x ↔ φ.Holds fun i => v (i + 1) := by
  have value : verdict v cap x = φ.all fun C => C.any fun l => v (min (l.1 + 1) cap) == l.2 := by
    obtain rfl | ⟨ψ, rfl⟩ := h
    · rw [verdict, ← List.append_nil (dimacs.write φ), scan_write positive, scan_short (by decide)]
    · rw [verdict, scan_write positive, dimacs_write, List.flatMap_cons]
      simp only [List.append_assoc]
      rw [scan_char (by decide), scan_finished rfl rfl]
      rfl
  simp only [value, List.all_eq_true, List.any_eq_true, beq_iff_eq]
  refine forall₂_congr fun C hC => exists_congr fun l => and_congr_right fun hl => ?_
  rw [Nat.min_eq_left (below C hC l hl)]

/-! ## The variables are bounded by the length of the text -/

theorem length_lt_length_write (φ : CNF ℕ) : φ.length < (dimacs.write φ).length := by
  have close : dimacs.closeClause.length = 24 := by decide +kernel
  have : φ.length ≤ (φ.flatMap dimacs.clause).length := by
    induction φ with
    | nil => rfl
    | cons C φ ih =>
      rw [List.flatMap_cons, List.length_append, List.length_cons, Format.clause, List.length_append]
      omega
  have : (binary 8 10).length = 8 := rfl
  rw [dimacs_write, List.length_append, List.length_append]
  omega

theorem lt_numVariables {C : ProofSystems.Clause ℕ} {l : ℕ × Bool} (hC : C ∈ φ) (hl : l ∈ C) :
    l.1 < numVariables φ :=
  Finset.le_sup (f := fun l => l.1 + 1) (List.mem_toFinset.2 (List.mem_flatten_of_mem hC hl))

theorem lt_two_pow_length_write {C : ProofSystems.Clause ℕ} {l : ℕ × Bool} (hC : C ∈ φ) (hl : l ∈ C) :
    l.1 < 2 ^ (dimacs.write φ).length := by
  have numeral : (dimacs.numeral (l.1 + 1)).length = 8 * (Nat.digits 10 (l.1 + 1)).length := by
    rw [Format.numeral, ite_eq_right l.1.succ_ne_zero]
    generalize l.1 + 1 = n
    simp [dimacs, binary, mul_comm]
  have part : ∀ (sep a : List Bool) (parts : List (List Bool)), a ∈ parts →
      a.length ≤ (sep.intercalate parts).length := fun sep a parts mem => by
    induction mem with
    | head rest => cases rest <;> simp
    | @tail _ rest mem ih => cases rest with
      | nil => cases mem
      | cons => simp only [List.intercalate_cons_cons, List.length_append]; omega
  have inClause := part dimacs.or _ _
    (List.mem_map_of_mem (f := fun l : ProofSystems.Literal ℕ =>
      dimacs.sign l.2 ++ dimacs.numeral (l.1 + 1)) hl)
  have inText : (dimacs.clause C).length ≤ (dimacs.write φ).length := by
    rw [dimacs_write]
    exact ((List.sublist_flatten_of_mem (List.mem_map_of_mem hC)).trans
      (List.sublist_append_right _ _)).length_le
  simp only [Format.clause, List.length_append] at inClause inText
  calc l.1 < 10 ^ (Nat.digits 10 (l.1 + 1)).length :=
        l.1.lt_succ_self.trans (Nat.lt_base_pow_length_digits (by decide))
    _ ≤ (2 ^ 8) ^ (Nat.digits 10 (l.1 + 1)).length := Nat.pow_le_pow_left (by decide) _
    _ ≤ _ := by rw [← pow_mul]; exact Nat.pow_le_pow_right (by decide) (by omega)

end SatTimeSpace.Programs
