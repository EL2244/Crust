import RamLinearTime.Background.Digits
import RamLinearTime.Programming.ConstTime

/-! # Putting tables into a string of words

Two ways of storing data so that it can be read in constant time: several lists as one, and a table with three indices. -/

namespace RamLinearTime.Replay

theorem getD_lt {l : List ℕ} {V : ℕ} (pos : 0 < V) (h : ∀ a ∈ l, a < V) (i : ℕ) : l.getD i 0 < V := by
  by_cases lt : i < l.length <;> simp [lt, h, pos]

theorem exists_bits {n : ℕ} (pos : 0 < n) : ∃ b, n ≤ 2 ^ b ∧ 2 ^ b ≤ 2 * n :=
  ⟨n.log2 + 1, Nat.lt_log2_self.le, Nat.pow_succ'.trans_le (Nat.mul_le_mul_left 2 (Nat.log2_self_le pos.ne'))⟩

/-! ## Several lists as one -/

/-- The lists `parts`, each after its length, and then `rest`. -/
def bundle (parts : List (List ℕ)) (rest : List ℕ) : List ℕ := parts.foldr join rest

def dropPart (y : List ℕ) : List ℕ := y.drop (y.getD 0 0 + 1)

def part : ℕ → List ℕ → List ℕ
  | 0, y => (y.drop 1).take (y.getD 0 0)
  | k + 1, y => part k (dropPart y)

@[simp] theorem dropPart_join (x y : List ℕ) : dropPart (join x y) = y := by simp [dropPart, join]
@[simp] theorem part_zero_join (x y : List ℕ) : part 0 (join x y) = x := by simp [part, join]
@[simp] theorem part_succ_join (k : ℕ) (x y : List ℕ) : part (k + 1) (join x y) = part k y := by rw [part, dropPart_join]

theorem length_bundle (parts : List (List ℕ)) (rest : List ℕ) :
    (bundle parts rest).length = (parts.map (·.length + 1)).sum + rest.length := by
  induction parts <;> grind [bundle, join]

theorem lt_of_mem_bundle {parts : List (List ℕ)} {rest : List ℕ} {V : ℕ} (length : (bundle parts rest).length ≤ V)
    (entries : ∀ l ∈ rest :: parts, ∀ a ∈ l, a < V) : ∀ a ∈ bundle parts rest, a < V := by
  induction parts with
  | nil => exact entries rest (by simp)
  | cons l parts ih =>
    rw [show bundle (l :: parts) rest = l.length :: (l ++ bundle parts rest) from rfl] at length ⊢
    simp only [List.forall_mem_cons, List.forall_mem_append, List.length_cons, List.length_append] at *
    exact ⟨by omega, entries.2.1, ih (by omega) ⟨entries.1, entries.2.2⟩⟩

theorem part_atHand {α : Type} {C : ConstTime α} {y : α → List ℕ} (k : ℕ) (h : C.List y) : C.List fun a => part k (y a) := by
  induction k generalizing y with
  | zero => unfold part; const_time
  | succ k ih => exact ih (h.drop ((h.getD (C.const 0)).add (C.const 1)))

/-! ## Tables -/

def table (n : ℕ) (F : ℕ → ℕ) : List ℕ := (List.range n).map F

@[simp] theorem length_table (n : ℕ) (F : ℕ → ℕ) : (table n F).length = n := by simp [table]

theorem getD_table {n i : ℕ} {F : ℕ → ℕ} (lt : i < n) : (table n F).getD i 0 = F i := by simp [table, lt]

theorem lt_of_mem_table {n V : ℕ} {F : ℕ → ℕ} (h : ∀ i < n, F i < V) : ∀ a ∈ table n F, a < V := by simpa [table] using h

/-- A table with three indices less than `H`. -/
def cube (H : ℕ) (F : ℕ → ℕ → ℕ → ℕ) : List ℕ := table (H ^ 3) fun j => F (j % H) (j / H % H) (j / H / H)

def lookup (H : ℕ) (l : List ℕ) (a b c : ℕ) : ℕ := l.getD (a + H * (b + H * c)) 0

theorem lookup_cube {H a b c : ℕ} {F : ℕ → ℕ → ℕ → ℕ} (ha : a < H) (hb : b < H) (hc : c < H) : lookup H (cube H F) a b c = F a b c := by
  rw [lookup, cube, getD_table ((Nat.add_mul_lt_mul_of_lt_of_lt ha (Nat.add_mul_lt_mul_of_lt_of_lt hb hc)).trans_eq (by ring)),
    two_digits_mod ha, two_digits_div ha, two_digits_mod hb, two_digits_div hb]

end RamLinearTime.Replay
