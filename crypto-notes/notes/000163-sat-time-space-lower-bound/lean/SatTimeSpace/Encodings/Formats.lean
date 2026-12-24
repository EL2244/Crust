import SatTimeSpace.Definitions.Formulas
import SatTimeSpace.Background.PolynomialTime.Decoding
/-!
# Formats: the length of a text, and a format as data
-/
namespace SatTimeSpace
open ProofSystems (CNF)
open scoped BinaryTree

/-- Put the separator before every item, and drop the first. -/
theorem intercalate_eq_drop (sep : List Bool) (l : List (List Bool)) :
    sep.intercalate l = (l.flatMap fun w => sep ++ w).drop sep.length := by
  cases l with
  | nil => simp
  | cons w l =>
    rw [List.flatMap_cons, List.append_assoc, List.drop_left]
    induction l generalizing w with
    | nil => simp
    | cons w' l ih => simp [ih]

theorem length_le_intercalate (sep : List Bool) {l : List (List Bool)} (h : ∀ w ∈ l, 0 < w.length) :
    l.length ≤ (sep.intercalate l).length := by
  rw [intercalate_eq_drop, List.length_drop]
  induction l with
  | nil => exact Nat.zero_le _
  | cons w l ih =>
    rw [List.forall_mem_cons] at h
    have := ih h.2
    simp only [List.flatMap_cons, List.length_append, List.length_cons]
    omega

namespace Format

/-! ## The parts of a text, and their lengths -/

section
variable (F : Format)

/-- The header, for `V` variables and `m` clauses. -/
def heading (V m : ℕ) : List Bool :=
  F.header.elim [] fun words => words.1 ++ F.numeral V ++ words.2.1 ++ F.numeral m ++ words.2.2

/-- The clauses, each preceded by the word for "and". -/
def body (φ : CNF ℕ) : List Bool := φ.flatMap fun C => F.and ++ F.clause C

theorem write_eq (φ : CNF ℕ) : F.write φ =
    F.heading (numVariables φ) φ.length ++ (F.body φ).drop F.and.length ++ F.endFormula := by
  rw [write, heading, body, intercalate_eq_drop, List.flatMap_map]
  cases F.header <;> rfl

/-- A numeral, digit by digit. -/
theorem numeral_eq (n : ℕ) : F.numeral n =
    (List.range (Nat.log F.base n + 1)).reverse.flatMap fun i => F.digit (n / F.base ^ i % F.base) := by
  rcases eq_or_ne n 0 with rfl | positive
  · simp [numeral]
  have digits : F.base.digits n = (List.range (Nat.log F.base n + 1)).map (n / F.base ^ · % F.base) :=
    List.ext_getElem (by simp [Nat.length_digits _ _ F.two_le_base positive]) fun i inside _ => by
      simpa [inside] using Nat.getD_digits n i F.two_le_base
  rw [numeral, ite_eq_right positive, digits, ← List.map_reverse, List.flatMap_map]

theorem length_numeral : ∃ k > 0, ∀ n, (F.numeral n).length = (Nat.log F.base n + 1) * k := by
  obtain ⟨k, positive, length⟩ := F.digit_length
  have length := fun n => length _ (Nat.mod_lt n (Nat.zero_lt_two.trans_le F.two_le_base))
  exact ⟨k, positive, fun n => by simp [numeral_eq, length, List.map_const']⟩

theorem length_le_write {φ : CNF ℕ} (h : ∀ C ∈ φ, 0 < C.length) : φ.length ≤ (F.write φ).length := by
  obtain ⟨k, positive, length⟩ := F.length_numeral
  have := length_le_intercalate F.and (l := φ.map F.clause) <| List.forall_mem_map.2 fun C hC => by
    have := length_le_intercalate F.or (l := C.map fun l => F.sign l.2 ++ F.numeral (l.1 + 1)) <|
      List.forall_mem_map.2 fun l _ => by rw [List.length_append, length]; positivity
    have := h C hC
    simp only [clause, List.length_append, List.length_map] at *
    omega
  simp only [write, List.length_append, List.length_map] at *
  omega

/-- If all variables have as many digits as `N`, then the length depends only on the signs. -/
theorem length_body {φ : CNF ℕ} {N : ℕ}
    (h : ∀ C ∈ φ, ∀ l ∈ C, Nat.log F.base (l.1 + 1) = Nat.log F.base (N + 1)) :
    (F.body φ).length =
      (F.body ((φ.map (List.map Prod.snd)).map (List.map fun sign => (N, sign)))).length := by
  obtain ⟨k, -, length⟩ := F.length_numeral
  simp only [body, List.flatMap_map, List.length_flatMap, clause, intercalate_eq_drop,
    List.length_append, List.length_drop, length]
  refine congrArg List.sum (List.map_congr_left fun C hC => ?_)
  rw [List.map_congr_left fun l hl => by rw [h C hC l hl]]

end

/-! ## A format as data -/

/-- Word number `i` in the code of a list of words. -/
noncomputable def word (t : Tree) (i : ℕ) : List Bool := (Data.dec t : List (List Bool)).getD i []

/-- Every tree is read as a format. Its right half lists the words for the digits. Its left half
gives the base, the length of a digit and whether there is a header, and lists the other words. -/
noncomputable def ofTree (t : Tree) : Format where
  base := (word t.left 0).length + 2
  digit d := (List.range ((word t.left 1).length + 1)).map fun i => (word t.right d).getD i false
  header := if word t.left 2 = [] then none else some (word t.left 3, word t.left 4, word t.left 5)
  sign positive := word t.left (6 + positive.toNat)
  or := word t.left 8
  and := word t.left 9
  openClause := word t.left 10
  closeClause := word t.left 11
  endFormula := word t.left 12
  betweenFormulas := word t.left 13
  two_le_base := Nat.le_add_left _ _
  digit_length := ⟨(word t.left 1).length + 1, Nat.succ_pos _, fun _ _ => by simp⟩

attribute [-simp] BinaryTree.left BinaryTree.right in
theorem exists_tree (F : Format) :
    ∃ t, (ofTree t).write = F.write ∧ (ofTree t).betweenFormulas = F.betweenFormulas := by
  obtain ⟨k, positive, length⟩ := F.digit_length
  have two := F.two_le_base
  let header := F.header.getD default
  let words := [List.replicate (F.base - 2) false, List.replicate (k - 1) false,
    F.header.elim [] fun _ => [true], header.1, header.2.1, header.2.2, F.sign false, F.sign true,
    F.or, F.and, F.openClause, F.closeClause, F.endFormula, F.betweenFormulas]
  obtain ⟨t, left, right⟩ : ∃ t : Tree, (∀ i, word t.left i = words.getD i []) ∧
      ∀ d, word t.right d = ((List.range F.base).map F.digit).getD d [] :=
    ⟨enc words △ enc ((List.range F.base).map F.digit),
      fun _ => by rw [BinaryTree.left, word, Data.dec_enc],
      fun _ => by rw [BinaryTree.right, word, Data.dec_enc]⟩
  have base : (ofTree t).base = F.base := by simp [ofTree, left, words]; omega
  have digit : ∀ d < F.base, (ofTree t).digit d = F.digit d := fun d hd =>
    List.ext_getElem (by simp [ofTree, left, words, length d hd]; omega) fun i _ hi => by
      simp [ofTree, right, hd, hi]
  have numeral : (ofTree t).numeral = F.numeral := funext fun n => by
    simp only [numeral_eq, base, fun n => digit _ (Nat.mod_lt n (by omega))]
  have sign : (ofTree t).sign = F.sign := funext fun positive => by cases positive <;> exact left _
  have clause : (ofTree t).clause = F.clause := funext fun C => by
    rw [Format.clause, numeral, sign]
    simp only [ofTree, left]
    rfl
  have header : (ofTree t).header = F.header := by
    cases h : F.header <;> simp [ofTree, left, words, header, h]
  refine ⟨t, funext fun φ => ?_, left 13⟩
  rw [write, numeral, clause, header]
  simp only [ofTree, left]
  rfl

/-! ## A short text is computed in polynomial time -/

variable {α : Type} [Enc α] {t : α → Tree} {m n : α → ℕ}

@[pt] theorem word_pt (ht : PolyTime t) (hn : PolyTime n) : PolyTime fun x => word (t x) (n x) := by
  unfold word; pt

@[pt] theorem base_small (ht : PolyTime t) : Small fun x => (ofTree (t x)).base := by
  dsimp only [ofTree]; pt

/-- The logarithm counts the powers of the base that are at most `n`. -/
theorem log_eq_length {b : ℕ} (hb : 2 ≤ b) (n : ℕ) :
    Nat.log b n = ((List.range (sz n)).filter fun i => b ^ min (i + 1) (sz n) ≤ n).length := by
  rcases Nat.eq_zero_or_pos n with rfl | positive
  · simp [show sz (0 : ℕ) = 0 from Nat.le_zero.1 (sz_nat_le_self 0)]
  have short : Nat.log b n < sz n :=
    Nat.log_lt_of_lt_pow positive.ne' ((lt_two_pow_sz n).trans_le (Nat.pow_le_pow_left hb _))
  have count (L N : ℕ) : ((List.range N).filter fun i => i < L).length = min N L := by
    have := congrArg Finset.card (Finset.Iio_filter_lt N L)
    rwa [Nat.card_Iio, Nat.Iio_eq_range] at this
  rw [List.filter_congr (q := fun i => i < Nat.log b n), count, min_eq_right short.le]
  intro i hi
  rw [min_eq_left (show i + 1 ≤ sz n from List.mem_range.1 hi), decide_eq_decide]
  exact ⟨Nat.le_log_of_pow_le hb, Nat.pow_le_of_le_log positive.ne'⟩

@[pt] theorem log_small (ht : PolyTime t) (hn : PolyTime n) :
    Small fun x => Nat.log (ofTree (t x)).base (n x) := by
  simp only [log_eq_length (two_le_base _)]; pt

@[pt] theorem numeral_pt (ht : PolyTime t) (hn : PolyTime n) :
    PolyTime fun x => (ofTree (t x)).numeral (n x) := by
  have digit : PolyTime2 fun (t : Tree) d => (ofTree t).digit d := by dsimp only [ofTree]; pt
  have digits : PolyTime fun x => (List.range (Nat.log (ofTree (t x)).base (n x) + 1)).reverse.flatMap
      fun i => (ofTree (t x)).digit
        (n x / (ofTree (t x)).base ^ min i (Nat.log (ofTree (t x)).base (n x)) % (ofTree (t x)).base) :=
    PolyTime.flatMap (PolyTime.comp2 (f := fun t d => (ofTree t).digit d) digit (by pt) (by pt))
      (by pt)
  refine digits.congr fun x => (numeral_eq ..).trans (List.flatMap_congr fun i hi => ?_)
  rw [min_eq_left (Nat.le_of_lt_succ (List.mem_range.1 (List.mem_reverse.1 hi)))]

@[pt] theorem heading_pt (ht : PolyTime t) (hn : PolyTime n) (hm : PolyTime m) :
    PolyTime fun x => (ofTree (t x)).heading (n x) (m x) := by
  have unfolded : ∀ t V m, (ofTree t).heading V m = if word t.left 2 = [] then [] else
      word t.left 3 ++ (ofTree t).numeral V ++ word t.left 4 ++ (ofTree t).numeral m ++
        word t.left 5 :=
    fun t V m => apply_ite (Option.elim · _ _) ..
  simp only [unfolded]; pt

@[pt] theorem body_pt {φ : α → CNF ℕ} (ht : PolyTime t) (hφ : PolyTime φ) :
    PolyTime fun x => (ofTree (t x)).body (φ x) := by
  have unfolded : ∀ t φ, (ofTree t).body φ = φ.flatMap fun C => word t.left 9 ++ (word t.left 10 ++
      (word t.left 8).intercalate (C.map fun l =>
        word t.left (6 + l.2.toNat) ++ (ofTree t).numeral (l.1 + 1)) ++ word t.left 11) :=
    fun _ _ => rfl
  simp only [unfolded, intercalate_eq_drop]; pt

end Format
end SatTimeSpace
