/-!
# Loops that the kernel runs quickly

The kernel evaluates lazily and remembers every value. A bare recursor is several times faster for it than a definition by
pattern matching, so the loops are written with recursors. The two `csimp` lemmas let Lean's interpreter run them too.
-/

namespace ConcreteGap.Certificate

universe u v

/-- `Nat.rec`, for the interpreter. -/
def natRec {motive : Nat → Sort u} (zero : motive 0) (succ : ∀ n, motive n → motive (n + 1)) : ∀ n, motive n
  | 0 => zero
  | n + 1 => succ n (natRec zero succ n)

@[csimp] theorem natRec_eq : @Nat.rec.{u} = @natRec.{u} := by
  funext motive zero succ n
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (succ n) ih

/-- `List.rec`, for the interpreter. -/
def listRec {α : Type v} {motive : List α → Sort u} (nil : motive []) (cons : ∀ a l, motive l → motive (a :: l)) :
    ∀ l, motive l
  | [] => nil
  | a :: l => cons a l (listRec nil cons l)

@[csimp] theorem listRec_eq : @List.rec.{u, v} = @listRec.{u, v} := by
  funext α motive nil cons l
  induction l with
  | nil => rfl
  | cons a l ih => exact congrArg (cons a l) ih

variable {α β : Type}

/-- This is `f n`. The kernel finds the numeral for `n` first, and so recognizes the values of `f` that it has seen before. -/
def withNumeral (n : Nat) (f : Nat → α) : α := Nat.rec (f 0) (fun k _ => f (Nat.succ k)) n

/-- The list without its first `n` entries. Since the kernel remembers the answer for `n - 1`, this takes one step. -/
def drop (l : List α) (n : Nat) : List α := Nat.rec l (fun _ rest => List.casesOn rest [] fun _ tail => tail) n

/-- The entry `n` of a list, or `default` beyond its end. -/
def nth (default : α) (l : List α) (n : Nat) : α := List.casesOn (drop l n) default fun a _ => a

def length (l : List α) : Nat := List.rec 0 (fun _ _ rest => Nat.add rest 1) l

def map (f : α → β) (l : List α) : List β := List.rec [] (fun a _ rest => f a :: rest) l

/-- The list `f 0, …, f (n - 1)`. -/
def tabulate (n : Nat) (f : Nat → α) : List α := Nat.rec [] (fun k rest => f (Nat.sub n (Nat.succ k)) :: rest) n

def total (l : List Nat) : Nat := List.rec 0 (fun a _ rest => Nat.add a rest) l

/-- The entry `i` is the sum of the entries of `l` from `i` on. -/
def tailSums (l : List Nat) : List Nat := List.rec [] (fun a _ rest => Nat.add a (nth 0 rest 0) :: rest) l

/-- The inner product of two lists. -/
def dot (l : List Nat) : List Nat → Nat :=
  List.rec (fun _ => 0) (fun a _ rest m => List.casesOn m 0 fun x xs => Nat.add (Nat.mul a x) (rest xs)) l

/-- The sum of the entries, each shifted by `n` bits more than the one before. -/
def horner (n : Nat) (l : List Nat) : Nat := List.rec 0 (fun a _ rest => Nat.add a (Nat.shiftLeft rest n)) l

/-- The numbers `f start, …, f (count - 1)`, but at most `2 ^ depth` of them, side by side in fields of `n` bits. -/
def joinFrom (n count : Nat) (f : Nat → Nat) (depth : Nat) : Nat → Nat :=
  Nat.rec f (fun k half start =>
    let middle := Nat.add start (Nat.pow 2 k)
    bif Nat.ble count middle then half start
    else Nat.add (half start) (Nat.shiftLeft (half middle) (Nat.mul n (Nat.pow 2 k)))) depth

/-- The numbers `f 0, …, f (count - 1)` side by side in fields of `n` bits, for `0 < count ≤ 2¹⁶`. -/
def join (n count : Nat) (f : Nat → Nat) : Nat := joinFrom n count f 16 0

/-- Puts the `2 ^ depth` fields of `n` bits of a number in front of a list. -/
def splitOnto (n depth : Nat) : Nat → List Nat → List Nat :=
  Nat.rec List.cons (fun k half x rest =>
    let bits := Nat.mul n (Nat.pow 2 k)
    let high := Nat.shiftRight x bits
    half (bif Nat.beq high 0 then x else Nat.land x (Nat.sub (Nat.shiftLeft 1 bits) 1)) (half high rest)) depth

/-- The fields of `n` bits of `x`, if there are at most 512. -/
def split (n x : Nat) : List Nat := bif Nat.beq (x >>> (n * 2 ^ 9)) 0 then splitOnto n 9 x [] else []

/-- Tests the nonzero fields of `n` bits of a number. The test is also told the number of the field, counted from
`start`. -/
def allFields (n : Nat) (test : Nat → Nat → Bool) (depth : Nat) : (start x : Nat) → Bool :=
  Nat.rec (fun start x => Nat.beq x 0 || Nat.beq (Nat.shiftRight x n) 0 && test start x) (fun k half start x =>
    let bits := Nat.mul n (Nat.pow 2 k)
    Nat.beq x 0 || half start (Nat.land x (Nat.sub (Nat.shiftLeft 1 bits) 1)) &&
      half (Nat.add start (Nat.pow 2 k)) (Nat.shiftRight x bits)) depth

/-! ## Stored tables

The kernel keeps all its intermediate values until a declaration is finished. So a long computation has to be cut into many
declarations, with tables of numerals between them. -/

abbrev Table : Type := List (List Nat)

/-- Each row of the table is the value of `f`, or is missing. -/
def Tabulates (table : Table) (f : Nat → List Nat) : Prop := ∀ i, nth [] table i = f i ∨ nth [] table i = []

def sameList (l : List Nat) : List Nat → Bool :=
  List.rec List.isEmpty (fun a _ rest m => List.casesOn m false fun x xs => Nat.beq a x && rest xs) l

/-- The `count` rows from `start` on are right. -/
def checkRows (table : Table) (f : Nat → List Nat) (start count : Nat) : Bool :=
  Nat.rec true (fun k earlier => earlier && sameList (nth [] table (Nat.add start k)) (f (Nat.add start k))) count

/-- The first `n` rows are right. -/
def RowsChecked (table : Table) (f : Nat → List Nat) (n : Nat) : Prop := ∀ i < n, nth [] table i = f i

theorem drop_eq (l : List α) (n : Nat) : drop l n = l.drop n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [← List.tail_drop, ← ih]
    show (List.casesOn (drop l n) [] fun _ tail => tail : List α) = _
    cases drop l n <;> rfl

theorem nth_eq (default : α) (l : List α) (n : Nat) : nth default l n = l[n]?.getD default := by
  rw [nth, drop_eq, ← List.head?_drop]
  cases l.drop n <;> rfl

theorem eq_of_sameList {l m : List Nat} (same : sameList l m = true) : l = m := by
  induction l generalizing m with
  | nil => exact (List.isEmpty_iff.1 same).symm
  | cons a l ih =>
    cases m with
    | nil => cases same
    | cons x xs =>
      have both : Nat.beq a x = true ∧ sameList l xs = true := Bool.and_eq_true_iff.1 same
      rw [Nat.eq_of_beq_eq_true both.1, ih both.2]

theorem RowsChecked.zero (table : Table) (f : Nat → List Nat) : RowsChecked table f 0 := nofun

theorem RowsChecked.more (table : Table) (f : Nat → List Nat) (start count : Nat) (old : RowsChecked table f start)
    (new : checkRows table f start count = true) : RowsChecked table f (Nat.add start count) := by
  induction count with
  | zero => exact old
  | succ k ih =>
    have both := Bool.and_eq_true_iff.1 new
    intro i small
    rcases Nat.lt_succ_iff_lt_or_eq.1 small with less | rfl
    · exact ih both.1 i less
    · exact eq_of_sameList both.2

theorem RowsChecked.tabulates (table : Table) (f : Nat → List Nat) (n : Nat) (checked : RowsChecked table f n)
    (all : Nat.ble table.length n = true) : Tabulates table f := fun i =>
  (Nat.lt_or_ge i n).imp (checked i) fun large => by
    rw [nth_eq, List.getElem?_eq_none (Nat.le_trans (Nat.le_of_ble_eq_true all) large)]
    rfl

end ConcreteGap.Certificate
