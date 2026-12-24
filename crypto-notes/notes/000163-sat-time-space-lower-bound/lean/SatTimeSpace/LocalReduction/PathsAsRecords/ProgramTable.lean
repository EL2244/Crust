import SatTimeSpace.Background.Programs
/-!
# A program as a table

Each part of a program has a kind and two parts of its own. A loop is a case distinction that refers
to itself, and a guess is either `nil` or a pair of guesses.
-/
namespace SatTimeSpace.Records
open scoped BinaryTree

def kind : Code → ℕ
  | .nil => 0 | .id => 1 | .hd => 2 | .tl => 3 | .any => 4
  | .cons _ _ => 5 | .comp _ _ => 6 | .case _ _ => 7 | .loop _ => 7

def left : Code → Code
  | .cons f _ | .comp f _ | .case f _ => f
  | .any => .any
  | .loop _ => .id
  | _ => .nil

def right : Code → Code
  | .cons _ g | .comp _ g | .case _ g => g
  | .any => .any
  | .loop f => .comp (.loop f) f
  | _ => .nil

/-! ## What a part does, in terms of its kind and its two parts -/

/-- Some path leads from the input `X` to the output `Y`. -/
def Yields (c : Code) (X Y : Tree) : Prop := ∃ t, Eval c X Y t

section
variable {c : Code} {X Y Z : Tree}

theorem Yields.nil (h : kind c = 0 ∨ kind c = 4) : Yields c X .nil := by
  cases c <;> first | exact ⟨_, .nil _⟩ | exact ⟨_, .any _ _⟩ | simp [kind] at h

theorem Yields.id (h : kind c = 1) : Yields c X X := by
  cases c <;> first | exact ⟨_, .id _⟩ | simp [kind] at h

theorem Yields.hd (h : kind c = 2) : Yields c X X.left := by
  cases c <;> first | exact ⟨_, .hd _⟩ | simp [kind] at h

theorem Yields.tl (h : kind c = 3) : Yields c X X.right := by
  cases c <;> first | exact ⟨_, .tl _⟩ | simp [kind] at h

theorem Yields.cons (h : kind c = 5 ∨ kind c = 4) (h1 : Yields (left c) X Y)
    (h2 : Yields (right c) X Z) : Yields c X (Y △ Z) := by
  obtain ⟨s, h1⟩ := h1
  obtain ⟨t, h2⟩ := h2
  cases c <;> first | exact ⟨_, .cons h1 h2⟩ | exact ⟨_, .any _ _⟩ | simp [kind] at h

theorem Yields.comp (h : kind c = 6) (h1 : Yields (right c) X Y) (h2 : Yields (left c) Y Z) :
    Yields c X Z := by
  obtain ⟨s, h1⟩ := h1
  obtain ⟨t, h2⟩ := h2
  cases c <;> first | exact ⟨_, .comp h1 h2⟩ | simp [kind] at h

theorem Yields.caseNil (h : kind c = 7) (h0 : X.left = .nil) (h1 : Yields (left c) X Y) :
    Yields c X Y := by
  obtain ⟨s, h1⟩ := h1
  cases c with
  | case f g => exact ⟨_, .case0 h0 h1⟩
  | loop f => cases h1; exact ⟨_, .loop0 h0⟩
  | _ => simp [kind] at h

theorem Yields.casePair (h : kind c = 7) (h0 : X.left ≠ .nil) (h1 : Yields (right c) X Y) :
    Yields c X Y := by
  obtain ⟨s, h1⟩ := h1
  cases c with
  | case f g => exact ⟨_, .case1 h0 h1⟩
  | loop f => cases h1 with | comp round rest => exact ⟨_, .loop1 h0 round rest⟩
  | _ => simp [kind] at h

end

/-! ## The table -/

def parts : Code → List Code
  | .cons f g => .cons f g :: (parts f ++ parts g)
  | .comp f g => .comp f g :: (parts f ++ parts g)
  | .case f g => .case f g :: (parts f ++ parts g)
  | .loop f => .loop f :: .nil :: .id :: .comp (.loop f) f :: parts f
  | c => [c, .nil]

theorem mem_parts (c : Code) : c ∈ parts c := by cases c <;> simp [parts]

theorem parts_closed (e : Code) : ∀ c ∈ parts e, left c ∈ parts e ∧ right c ∈ parts e := by
  induction e <;> simp only [parts, List.forall_mem_cons, List.forall_mem_append] <;>
    refine ⟨by simp [left, right, mem_parts], ?_⟩
  case cons | comp | case => simp_all
  case loop ih =>
    refine ⟨?_, ?_, ?_, fun c hc => by simp [ih c hc]⟩ <;> simp [left, right, mem_parts]
  all_goals simp [left, right]

theorem kind_lt (c : Code) : kind c < 8 := by cases c <;> simp [kind]

/-- The kind of a part and the numbers of its two parts. -/
abbrev Row := ℕ × ℕ × ℕ

/-- The rows describe the parts of the program `e`, which has the number 0. All their entries are
below `M`. -/
structure ProgramTable (M : ℕ) (e : Code) (row : ℕ → Row) where
  IsPart : Code → Prop
  index : Code → ℕ
  whole : IsPart e ∧ index e = 0
  nil : IsPart .nil
  part : ∀ c, IsPart c → index c < M ∧ row (index c) = (kind c, index (left c), index (right c)) ∧
    IsPart (left c) ∧ IsPart (right c)
  row_lt : ∀ i, (row i).1 < M ∧ (row i).2.1 < M ∧ (row i).2.2 < M

theorem exists_table (e : Code) : ∃ rows : List Row, ∀ M, rows.length + 8 ≤ M →
    Nonempty (ProgramTable M e fun i => rows.getD i (0, 0, 0)) := by
  classical
  obtain ⟨l, whole, nil, closed⟩ : ∃ l : List Code, (e ∈ l ∧ l.idxOf e = 0) ∧ .nil ∈ l ∧
      ∀ c ∈ l, left c ∈ l ∧ right c ∈ l := by
    refine ⟨e :: .nil :: parts e, by simp, by simp, fun c hc => ?_⟩
    simp only [List.mem_cons] at hc ⊢
    rcases hc with rfl | rfl | hc
    · simp [parts_closed _ _ (mem_parts c)]
    · simp [left, right]
    · simp [parts_closed _ _ hc]
  refine ⟨l.map fun c => (kind c, l.idxOf (left c), l.idxOf (right c)), fun M large => ?_⟩
  rw [List.length_map] at large
  have small : ∀ c, l.idxOf c < M := fun c => by have := l.idxOf_le_length (a := c); omega
  refine ⟨⟨(· ∈ l), l.idxOf, whole, nil, fun c hc => ⟨small c, ?_, closed c hc⟩, fun i => ?_⟩⟩
  · simp [List.idxOf_lt_length_of_mem hc]
  · rw [List.getD_eq_getElem?_getD, List.getElem?_map]
    cases l[i]? with
    | none => show 0 < M ∧ 0 < M ∧ 0 < M; omega
    | some c => exact ⟨(kind_lt c).trans_le (by omega), small _, small _⟩

end SatTimeSpace.Records
