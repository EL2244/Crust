import SatTimeSpace.Background.Bounds
/-!
# Short data as the rows of an array

A datum of size S is written with 2 S + 1 bits. So there are few such data, and a list of them, such
as the checkpoints of a run, is an array that is hardly longer than the list.
-/
namespace SatTimeSpace

variable {α σ : Type} [Enc α] [Enc σ] [Data σ]

/-! ## Data as bit strings -/

theorem length_serialize (t : Tree) : (serialize t).length = 2 * t.numNodes + 1 := by
  induction t with
  | nil => rfl
  | node _ a b left right => simp [serialize, left, right]; omega

theorem parse_serialize (t : Tree) (rest : List Bool) : parse (serialize t ++ rest) = t := by
  have pushes (stack) : (serialize t).foldr parseStep stack = t :: stack := by
    induction t generalizing stack with
    | nil => rfl
    | node _ a b left right => rw [serialize, List.foldr_cons, List.foldr_append, right, left]; rfl
  rw [parse, List.foldr_append, pushes]; rfl

theorem exists_bits {c : σ} {S : ℕ} (short : sz c ≤ S) :
    ∃ l : List Bool, l.length = 2 * S + 1 ∧ Data.dec (parse l) = c :=
  ⟨serialize (enc c) ++ List.replicate (2 * S - 2 * sz c) false,
    by rw [List.length_append, List.length_replicate, length_serialize, ← Data.sz_eq]; omega,
    by rw [parse_serialize, Data.dec_enc]⟩

/-- There are few data of small size. -/
theorem exists_all_data (S : ℕ) :
    ∃ l : List σ, l.length ≤ 2 ^ (2 * S + 1) ∧ ∀ c : σ, sz c ≤ S → c ∈ l := by
  let all : Finset (List.Vector Bool (2 * S + 1)) := .univ
  refine ⟨all.toList.map fun l => Data.dec (parse l.1), by simp [all], fun c short => ?_⟩
  obtain ⟨l, length, decodes⟩ := exists_bits short
  exact List.mem_map.2 ⟨⟨l, length⟩, Finset.mem_toList.2 (Finset.mem_univ _), decodes⟩

/-! ## Arrays -/

theorem BitArray.ext {A B : BitArray} (length : A.logLength = B.logLength)
    (agree : ∀ i < 2 ^ A.logLength, A.bit i = B.bit i) : A = B := by
  obtain ⟨d, f, beyond⟩ := A
  obtain ⟨d', f', beyond'⟩ := B
  obtain rfl : d = d' := length
  obtain rfl : f = f' := funext fun i => (Nat.lt_or_ge i (2 ^ d)).elim (agree i) fun large =>
    (beyond i large).trans (beyond' i large).symm
  rfl

theorem le_rowDepth (j S : ℕ) : j ≤ rowDepth j S := by unfold rowDepth; omega

/-- The width of the rows is a factor q^O(1). -/
protected theorem LogLe.rowDepth {j S : α → ℕ} (hS : Poly S) :
    (fun x => (rowDepth (j x) (S x) : ℚ)) ≼ fun x => (j x : ℚ) := by
  obtain ⟨K, width⟩ := LogLe.log2 (((Poly.const (c := 2)).mul hS).add (Poly.const (c := 1)))
  refine of_rat K 2 fun x => ?_
  push_cast [rowDepth]
  linarith [width x]

/-- Any list of short data fits in an array. -/
theorem BitArray.exists_rows (f : ℕ → σ) (j S J : ℕ) (few : J ≤ 2 ^ (j + 1))
    (short : ∀ i < J, sz (f i) ≤ S) :
    ∃ A : BitArray, A.logLength = rowDepth j S ∧ ∀ i < J, A.row S i = f i := by
  obtain ⟨text, written⟩ : ∃ text : ℕ → List Bool,
      ∀ i < J, (text i).length = 2 * S + 1 ∧ Data.dec (parse (text i)) = f i :=
    ⟨fun i => if hi : i < J then (exists_bits (short i hi)).choose else [], fun i hi => by
      simpa only [dite_eq_left hi] using (exists_bits (short i hi)).choose_spec⟩
  let bit (p : ℕ) := (text (p / (2 * S + 1))).getD (p % (2 * S + 1)) false
  refine ⟨⟨rowDepth j S, fun p => if p < 2 ^ rowDepth j S then bit p else false,
    fun p beyond => ite_eq_right (Nat.not_lt.2 beyond)⟩, rfl, fun i hi => ?_⟩
  obtain ⟨length, decodes⟩ := written i hi
  have room : (i + 1) * (2 * S + 1) ≤ 2 ^ rowDepth j S := by
    rw [show rowDepth j S = j + 1 + ((2 * S + 1).log2 + 1) by unfold rowDepth; omega, Nat.pow_add]
    exact Nat.mul_le_mul (by omega) Nat.lt_log2_self.le
  rw [Nat.succ_mul] at room
  rw [← decodes, row]
  congr 2
  refine List.ext_getElem (by simp [length]) fun k _ inside => ?_
  have column : k < 2 * S + 1 := length ▸ inside
  have line : (i * (2 * S + 1) + k) / (2 * S + 1) = i := by
    rw [Nat.mul_comm i, Nat.mul_add_div (by omega), Nat.div_eq_of_lt column, Nat.add_zero]
  simp only [List.getElem_map, List.getElem_range, bit]
  rw [ite_eq_left (by omega), line, Nat.mul_add_mod_of_lt column]
  simp [inside]

/-- A run in small space is described by the array of its configurations. -/
theorem iterate_iff_rows (F : σ → σ) (s y : σ) (j S : ℕ)
    (space : ∀ i ≤ 2 ^ j, sz (F^[i] s) ≤ S) :
    F^[2 ^ j] s = y ↔ ∃ A : BitArray, A.logLength = rowDepth j S ∧
      (A.row S 0 = s ∧ A.row S (2 ^ j) = y) ∧ ∀ i < 2 ^ j, F (A.row S i) = A.row S (i + 1) := by
  constructor
  · intro leads
    have := Nat.two_pow_pos j
    obtain ⟨A, length, rows⟩ := BitArray.exists_rows (fun i => F^[i] s) j S (2 ^ j + 1) (by omega)
      fun i hi => space i (by omega)
    refine ⟨A, length, ⟨rows 0 (by omega), (rows _ (by omega)).trans leads⟩, fun i hi => ?_⟩
    rw [rows i (by omega), rows (i + 1) (by omega), Function.iterate_succ_apply']
  · intro ⟨A, _, ⟨first, last⟩, steps⟩
    rw [← first, ← last]
    exact iterate_of_chain (r := fun i => A.row S i) steps _ le_rfl

end SatTimeSpace
