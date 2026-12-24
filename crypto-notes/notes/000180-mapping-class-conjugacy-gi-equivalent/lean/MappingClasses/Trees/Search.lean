import Shared.Complexity.PolyTime
import Shared.Complexity.Timed.Rules

/-!
# Trying all arrangements of a list

The arrangements of `k` items are numbered from `0` to `k! - 1`, in the factorial number system. A machine that counts
in binary can test them all, in `k!` times the time for one test.
-/

noncomputable section

namespace MappingClasses

open Complexity

variable {α : Type}

/-- A search through `N` candidates, each tested in polynomial time, takes `N` times a polynomial. -/
theorem exists_timesPoly_search [Coded α] {N : α → ℕ} {p : α → ℕ → Prop} (hN : BTime enc N)
    (hp : PDec (ext enc fun _ : α => Binary ℕ) fun q => p q.1 q.2.val) :
    ∃ test : α → Bool, TimesPoly N test ∧ ∀ a, test a ↔ ∃ j < N a, p a j := by
  classical
  -- One machine prints a bit for each success, and another looks whether anything was printed.
  let successes (a : α) := (List.range (N a)).flatMap fun j => if p a j then [true] else []
  obtain ⟨k, print⟩ := InTime.stream (e := enc) (piece := fun a j _ => if p a j then [true] else []) .self hN
    (PTime.ite hp.weaken (.const _) (.const _))
  have look : InTime successes (fun a => encode (successes a).head?.isSome) fun _ => 0 :=
    .of_prog (.peek .input fun bit => .assign (InTime.const (i := successes) (T := fun _ => 0) (encode bit.isSome))
      .input .output) 2 fun a => .peek <| .assign a rfl ⟨rfl, by simp [Timed.initial]⟩
  obtain ⟨M, c, outputs⟩ := print.comp look
  obtain ⟨d, le⟩ : PBound (enc : α → Tree) fun a => c * ((enc a).size + (enc a).size + 1) + c * (enc a).size ^ k :=
    ((PBound.const c).mul ((PBound.size.add .size).add (.const 1))).add ((PBound.const c).mul (PBound.size.pow k))
  refine ⟨fun a => (successes a).head?.isSome, ⟨M, d, fun a => (outputs a).mono ?_⟩, fun a => ?_⟩
  · dsimp only
    rw [Tree.length_word, codeLength_eq]
    refine le_trans ?_ (Nat.mul_le_mul_left _ (le a))
    exact Nat.le.intro (k := N a * (c * ((enc a).size + (enc a).size + 1))) (by ring)
  · rw [List.isSome_head?]
    simp [successes]

/-- The arrangement number `j` of a list. Each item is inserted among the later ones at the place that a digit of `j`
names. -/
def arrangement (j : ℕ) : List α → List α
  | [] => []
  | x :: l =>
    (arrangement j l).take (j / l.length.factorial % (l.length + 1)) ++
      x :: (arrangement j l).drop (j / l.length.factorial % (l.length + 1))

theorem arrangement_perm (j : ℕ) : ∀ l : List α, (arrangement j l).Perm l
  | [] => .nil
  | x :: l => List.perm_middle.trans (.cons x (by simpa using arrangement_perm j l))

/-- Every arrangement of `k` items has a number below `k!`. -/
theorem exists_arrangement {l l' : List α} (h : l'.Perm l) : ∃ j < l.length.factorial, arrangement j l = l' := by
  suffices ∃ j < l.length.factorial, ∀ c, arrangement (j + l.length.factorial * c) l = l' from
    this.imp fun _ h => ⟨h.1, h.2 0⟩
  induction l generalizing l' with
  | nil => exact ⟨0, Nat.one_pos, fun _ => h.eq_nil.symm⟩
  | cons x l ih =>
    obtain ⟨s, t, rfl⟩ := List.append_of_mem (h.mem_iff.2 List.mem_cons_self)
    have rest := (List.perm_middle.symm.trans h).cons_inv
    have short : s.length ≤ l.length := by simp [← rest.length_eq]
    obtain ⟨j, lt, eq⟩ := ih rest
    rw [List.length_cons, Nat.factorial_succ]
    refine ⟨j + l.length.factorial * s.length, by linarith [Nat.mul_le_mul_left l.length.factorial short], fun c => ?_⟩
    rw [show j + l.length.factorial * s.length + (l.length + 1) * l.length.factorial * c =
      j + l.length.factorial * (s.length + (l.length + 1) * c) by ring, arrangement, eq,
      Nat.add_mul_div_left _ _ (Nat.factorial_pos _), Nat.div_eq_of_lt lt, Nat.zero_add, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt (Nat.lt_succ_of_le short)]
    simp

/-- An arrangement can be computed in polynomial time from its number, written in binary. -/
@[ptime] theorem ptime_arrangement {e : α → Tree} {j n : α → ℕ} {l : ∀ a, List (Fin (n a))} (hn : PTime e n)
    (hj : BTime e j) (hl : PTime e l) : PTime e fun a => arrangement (j a) (l a) := by
  let digit (a : α) (k : ℕ) := (List.range k).countP fun i => i < j a / k.factorial % (k + 1)
  have count (k d : ℕ) : (List.range k).countP (fun i => i < d) = min k d := by
    induction k with
    | zero => simp
    | succ k ih => grind [List.range_succ]
  refine .listRecursion (σ := fun a => arrangement (j a))
    (fun a x s r => r.take (digit a s.length) ++ x :: r.drop (digit a s.length)) (fun a x s => ?_)
    (SmallIf.length_le (n := fun a => (l a).length) (by polytime) (by polytime))
    (fun a s hs => (arrangement_perm _ s).length_eq.trans_le hs.length_le) hl .nil (by dsimp only [digit]; polytime)
  simp only [digit, count, min_eq_right (Nat.le_of_lt_succ (Nat.mod_lt _ s.length.succ_pos)), arrangement]

end MappingClasses
