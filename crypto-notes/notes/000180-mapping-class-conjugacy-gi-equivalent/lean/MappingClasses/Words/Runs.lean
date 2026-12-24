import Shared.Complexity.PolyTime

/-!
# The runs of a word

Once the letters have been put in some order, a word falls into *runs*, which are its maximal non-decreasing factors.
However long a run is, it is known by how often each letter occurs in it. Two facts make runs suitable for compression.
For one of two opposite orders, there are at most about half as many runs as letters (`length_runs_add_le`). And when
two words are multiplied, no run is disturbed except the two that meet (`outer_join_and_inner_join`). We call the first
and the last run of a word its *outer* runs, and the others its *inner* runs.
-/

noncomputable section

namespace MappingClasses

open Complexity

namespace StraightLine

/-- The first letter of a run, its last letter, and the number of occurrences of each letter. -/
abbrev Run : Type := ℕ × ℕ × List (Binary ℕ)

/-- The description of a run in the letters `0, …, N - 1`. -/
def describe (N : ℕ) (l : List ℕ) : Run := (l.headD 0, l.getLastD 0, (List.range N).map fun i => ⟨l.count i⟩)

/-- Two runs as one. -/
def merge (r s : Run) : Run := (r.1, s.2.1, List.zipWith (fun m n => ⟨m.val + n.val⟩) r.2.2 s.2.2)

/-- Putting a run in front of a list of runs. It merges with the first of them if the letters do not decrease there. -/
def push (r : Run) : List Run → List Run
  | [] => [r]
  | s :: l => if r.2.1 ≤ s.1 then merge r s :: l else r :: s :: l

/-- Putting a list of runs in front of another. -/
def join (a b : List Run) : List Run := a.getLast?.elim b fun r => a.dropLast ++ push r b

variable {β γ : Type} [DecidableEq β]

/-- The runs of `u`, when the letters are numbered as in the list `t`. -/
def runs (t u : List β) : List Run := u.foldr (fun x => push (describe t.length [t.idxOf x])) []

@[simp] theorem runs_nil (t : List β) : runs t [] = [] := rfl

theorem runs_cons (t u : List β) (x : β) : runs t (x :: u) = push (describe t.length [t.idxOf x]) (runs t u) := rfl

/-- The runs describe non-decreasing factors that make up the word. -/
theorem exists_runs_eq (t u : List β) : ∃ L : List (List ℕ), runs t u = L.map (describe t.length) ∧
    L.flatten = u.map t.idxOf ∧ ∀ l ∈ L, l ≠ [] ∧ l.Pairwise (· ≤ ·) := by
  induction u with
  | nil => exact ⟨[], by simp⟩
  | cons x u ih =>
    obtain ⟨L, eq, flatten, sorted⟩ := ih
    rw [runs_cons, eq, List.map_cons, ← flatten]
    generalize t.idxOf x = i
    obtain _ | ⟨_ | ⟨j, l⟩, L⟩ := L
    · exact ⟨[[i]], by simp [push]⟩
    · simp at sorted
    by_cases le : i ≤ j
    · refine ⟨(i :: j :: l) :: L, by simp [push, describe, merge, le, List.count_cons, Nat.add_comm], by simp, ?_⟩
      simp only [List.forall_mem_cons, List.pairwise_cons] at sorted ⊢
      exact ⟨⟨by simp, ⟨le, fun k hk => le.trans (sorted.1.2.1 k hk)⟩, sorted.1.2⟩, sorted.2⟩
    · exact ⟨[i] :: (j :: l) :: L, by simp [push, describe, le], by simp, by grind⟩

/-- Bounds on the description of a run: `N` for the letters and their number, and `n` for how often each occurs. -/
def Run.Within (N n : ℕ) (r : Run) : Prop := r.1 ≤ N ∧ r.2.1 ≤ N ∧ r.2.2.length ≤ N ∧ ∀ c ∈ r.2.2, c.val ≤ n

theorem within_of_mem_runs {t u : List β} {r : Run} {n : ℕ} (h : r ∈ runs t u) (short : u.length ≤ n) :
    r.Within t.length n := by
  obtain ⟨L, eq, flatten, sorted⟩ := exists_runs_eq t u
  obtain ⟨l, mem, rfl⟩ := List.mem_map.1 (eq ▸ h)
  have sub := flatten ▸ List.sublist_flatten_of_mem mem
  have le (i) (h : i ∈ 0 :: l) : i ≤ t.length := by
    obtain rfl | h := List.mem_cons.1 h
    · omega
    · obtain ⟨x, -, rfl⟩ := List.mem_map.1 (sub.subset h)
      exact List.idxOf_le_length
  refine ⟨le _ (by cases l <;> simp [describe]), le _ List.getLastD_mem_cons, by simp [describe], fun c hc => ?_⟩
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 hc
  exact List.count_le_length.trans (sub.length_le.trans (by simpa using short))

/-- Between two adjacent letters, a run ends for at most one of two opposite orders. -/
theorem length_runs_add_le {t t' u : List β}
    (opposite : ∀ x ∈ u, ∀ y ∈ u, t.idxOf x ≤ t.idxOf y ∨ t'.idxOf x ≤ t'.idxOf y) :
    (runs t u).length + (runs t' u).length ≤ u.length + 1 := by
  have step (t : List β) (x y u) : (runs t (x :: y :: u)).length =
      (runs t (y :: u)).length + if t.idxOf x ≤ t.idxOf y then 0 else 1 := by
    obtain ⟨r, l, eq, first⟩ : ∃ r l, runs t (y :: u) = r :: l ∧ r.1 = t.idxOf y := by
      rw [runs_cons]
      cases runs t u with
      | nil => exact ⟨_, _, rfl, rfl⟩
      | cons s l => rw [push]; split_ifs <;> exact ⟨_, _, rfl, rfl⟩
    rw [runs_cons, eq, push, first, show (describe t.length [t.idxOf x]).2.1 = t.idxOf x from rfl]
    split_ifs <;> rfl
  induction u with
  | nil => simp
  | cons x u ih =>
    obtain _ | ⟨y, u⟩ := u
    · exact le_rfl
    have := ih fun a ha b hb => opposite a (.tail _ ha) b (.tail _ hb)
    have := opposite x (by simp) y (by simp)
    rw [step, step, List.length_cons]
    split_ifs <;> omega

/-! ## The runs of a product -/

theorem runs_append (t u v : List β) : runs t (u ++ v) = join (runs t u) (runs t v) := by
  have assoc (r s q) : merge r (merge s q) = merge (merge r s) q :=
    Prod.ext rfl <| Prod.ext rfl <| List.ext_getElem (by simp [merge, Nat.min_assoc]) (by simp [merge, Nat.add_assoc])
  have ends (r s) : (merge r s).1 = r.1 ∧ (merge r s).2.1 = s.2.1 := ⟨rfl, rfl⟩
  have push_join (r a b) : push r (join a b) = join (push r a) b := by
    obtain _ | ⟨s, a⟩ := a
    · rfl
    obtain _ | ⟨s', a⟩ := a
    · obtain _ | ⟨q, b⟩ := b
      · by_cases h : r.2.1 ≤ s.1 <;> simp [join, push, h]
      · by_cases h : r.2.1 ≤ s.1 <;> by_cases h' : s.2.1 ≤ q.1 <;> simp [join, push, h, h', ends, assoc]
    · by_cases h : r.2.1 ≤ s.1 <;> simp [join, push.eq_2, h, List.getLast?_cons]
  induction u with
  | nil => rfl
  | cons x u ih => rw [List.cons_append, runs_cons, ih, push_join, runs_cons]

/-- The first and the last member of a list. -/
def outer (l : List γ) : List γ := l.take 1 ++ l.tail.getLast?.toList

/-- The other members. -/
def inner (l : List γ) : List γ := l.tail.dropLast

theorem outer_inner (l : List γ) : (outer l).take 1 ++ inner l ++ (outer l).tail = l := by
  cases l using List.bidirectionalRec <;> simp [outer, inner]

theorem length_outer (l : List γ) : (outer l).length = min l.length 2 := by
  cases l using List.bidirectionalRec <;> simp [outer]

theorem outer_subset (l : List γ) : outer l ⊆ l := by
  cases l using List.bidirectionalRec <;> simp [outer]

theorem inner_subset (l : List γ) : inner l ⊆ l := fun _ h => List.mem_of_mem_tail (List.dropLast_subset _ h)

theorem length_join_le (a b : List Run) : (join a b).length ≤ a.length + b.length := by
  obtain rfl | ⟨a, r, rfl⟩ := a.eq_nil_or_concat
  · simp [join]
  · cases b <;> simp [join, push]; split_ifs <;> simp; omega

/-- The inner runs of two words survive in their product. All else is decided by the outer runs. -/
theorem outer_join_and_inner_join (a b : List Run) : outer (join a b) = outer (join (outer a) (outer b)) ∧
    inner (join a b) = inner a ++ inner (join (outer a) (outer b)) ++ inner b := by
  have long (x m y b) : join (x :: (m ++ [y])) b = x :: (m ++ push y b) := by
    simp [join, List.getLast?_cons, List.dropLast_cons_of_ne_nil]
  have two (x y b) : join [x, y] b = x :: push y b := rfl
  have one (y b) : join [y] b = push y b := rfl
  have none (b) : join [] b = b := rfl
  have short (x : Run) : outer [x] = [x] := rfl
  have ends (x y : Run) (m) : outer (x :: (m ++ [y])) = [x, y] := by simp [outer]
  cases a using List.bidirectionalRec <;> cases b using List.bidirectionalRec <;>
    simp only [long, two, one, none, short, ends, push] <;> (try split_ifs) <;>
    simp [outer, inner, List.getLast?_cons, List.dropLast_cons_of_ne_nil, none]

end StraightLine

end MappingClasses
