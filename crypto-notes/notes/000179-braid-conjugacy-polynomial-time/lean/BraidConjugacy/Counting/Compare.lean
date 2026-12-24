import BraidConjugacy.Counting.Factors
import BraidConjugacy.Loops.Boundary

/-!
# Comparing loops and braids

The first letters of a simple loop are among its subwords, so they can be read in polynomial time. This is enough to
compare the loop with one that is written out, and to solve the word problem of the braid group.
-/

noncomputable section

namespace BraidConjugacy

open FreeGroup Complexity

variable {c : LoopCode} {m : ℕ} {u v : Word}

/-- Two words are compared at the first place where they differ. -/
theorem wordBefore_iff_exists (p : ℕ) (u v : Word) : WordBefore p u v ↔ ∃ k < u.length + 1, u.take k = v.take k ∧
    SideBefore ((p :: u.map fun l => side (opposite l)).getD k 0) (headSide (u.drop k)) (headSide (v.drop k)) := by
  induction u generalizing p v with
  | nil => simp [WordBefore]
  | cons l u ih =>
    rw [WordBefore, Nat.exists_lt_succ_left, ih]
    cases v <;> simp <;> grind

/-- The order of loops that are written out. -/
def wordLT (u v : Word) : Bool := decide ((mk u : F) < mk v)

@[polytime] theorem polyTime_wordLT : PolyTime fun p : Word × Word => wordLT p.1 p.2 := by
  simp only [wordLT, lt_iff_wordBefore, toWord_mk, wordBefore_iff_exists]
  polytime

/-- The first `m` letters of the loop and of its inverse. -/
def beginnings (c : LoopCode) (m : ℕ) : List Word :=
  (List.range (m + 1)).flatMap fun k =>
    ((factors c k).filter fun e => e.1 = none ∧ (k = m ∨ e.2.2 = none)).map (·.2.1)

theorem mem_beginnings (h : Simple (loop c)) (ne : loop c ≠ 1) :
    v ∈ beginnings c m ↔ v = (loop c).toWord.take m ∨ v = (loop c)⁻¹.toWord.take m := by
  simp only [beginnings, List.mem_flatMap, List.mem_range, List.mem_map, List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro ⟨k, hk, ⟨_, v, b⟩, ⟨mem, rfl, ends⟩, rfl⟩
    obtain ⟨rfl, p, q, word, hp, rfl⟩ := (mem_factors h ne).1 mem
    obtain rfl := List.getLast?_eq_none_iff.1 hp
    have cut : v = ([] ++ v ++ q).take m := by
      rcases ends with rfl | e
      · simp
      · rw [List.head?_eq_none_iff.1 e, List.nil_append, List.append_nil, List.take_of_length_le (by omega)]
    exact word.imp (fun e => by rwa [e]) fun e => by rwa [e]
  · intro word
    obtain ⟨w, hw, rfl⟩ : ∃ w, ((loop c).toWord = w ∨ (loop c)⁻¹.toWord = w) ∧ v = w.take m :=
      word.elim (fun e => ⟨_, .inl rfl, e⟩) fun e => ⟨_, .inr rfl, e⟩
    refine ⟨(w.take m).length, Nat.lt_succ_of_le (List.length_take_le ..), (none, w.take m, (w.drop m).head?),
      ⟨(mem_factors h ne).2 ⟨rfl, [], w.drop m, by simpa using hw, rfl, rfl⟩, rfl, ?_⟩, rfl⟩
    simp only [List.length_take, List.head?_eq_none_iff, List.drop_eq_nil_iff]
    omega

/-- The first `m` letters of a simple loop. We tell the loop from its inverse by their order, which the braid
preserves. -/
def initial (c : LoopCode) (m : ℕ) : Word :=
  if reduce c.2 = [] then []
  else ((beginnings c m).find? fun u => ∀ v ∈ beginnings c m, u = v ∨ wordLT u v = wordLT c.2 (invRev c.2)).getD []

@[polytime] theorem polyTime_beginnings : PolyTime fun p : LoopCode × ℕ => beginnings p.1 p.2 := by polytime

@[polytime] theorem polyTime_initial : PolyTime fun p : LoopCode × ℕ => initial p.1 p.2 := by polytime [invRev]

theorem initial_eq (h : Simple (loop c)) : initial c m = (loop c).toWord.take m := by
  have trivial : reduce c.2 = [] ↔ loop c = 1 := by
    rw [← toWord_mk, toWord_eq_nil_iff, loop, smul_eq_iff_eq_inv_smul, smul_one]
  by_cases ne : loop c = 1
  · simp [initial, trivial.2 ne, ne]
  have sign : wordLT c.2 (invRev c.2) = decide (loop c < (loop c)⁻¹) := by
    rw [wordLT, decide_eq_decide, loop, ← smul_inv', Braid.smul_lt_smul, inv_mk]
  have test (u : Word) (hu : u ∈ beginnings c m) :
      (∀ v ∈ beginnings c m, u = v ∨ wordLT u v = wordLT c.2 (invRev c.2)) ↔ u = (loop c).toWord.take m := by
    rw [sign]
    simp only [mem_beginnings h ne, forall_eq_or_imp, forall_eq, wordLT, decide_eq_decide] at hu ⊢
    by_cases same : (loop c).toWord.take m = (loop c)⁻¹.toWord.take m
    · rw [← same, or_self] at hu
      simp [-toWord_inv, ← same, hu]
    rcases hu with rfl | rfl
    · simp [-toWord_inv, take_lt_take_iff same]
    · have differ : loop c ≠ (loop c)⁻¹ := fun e => same (by rw [← e])
      rcases lt_or_gt_of_ne differ with lt | lt <;>
        simp [-toWord_inv, take_lt_take_iff (Ne.symm same), Ne.symm same, lt, lt.not_gt]
  rw [initial, ite_eq_right (trivial.not.2 ne)]
  cases found : (beginnings c m).find? _ with
  | none =>
    have mem := (mem_beginnings (m := m) h ne).2 (.inl rfl)
    exact (List.find?_eq_none.1 found _ mem (decide_eq_true ((test _ mem).2 rfl))).elim
  | some u => exact (test u (List.mem_of_find?_eq_some found)).1 (by simpa using List.find?_some found)

theorem take_reduce (v : Word) : (mk v : F).toWord.take (v.length + 1) = (mk v : F).toWord :=
  List.take_of_length_le (Nat.le_succ_of_le norm_mk_le)

theorem take_eq_reduce_iff {x : F} : x.toWord.take (v.length + 1) = (mk v : F).toWord ↔ x = mk v := by
  refine ⟨fun e => toWord_injective ?_, fun e => e ▸ take_reduce v⟩
  have length := (congrArg List.length e).trans_le norm_mk_le
  rw [List.length_take] at length
  rwa [List.take_of_length_le (by omega)] at e

/-- Whether a simple loop comes before a loop that is written out. -/
def loopBefore (c : LoopCode) (v : Word) : Bool := wordLT (initial c (v.length + 1)) v

theorem loopBefore_iff (h : Simple (loop c)) : loopBefore c v ↔ loop c < mk v := by
  rw [loopBefore, wordLT, decide_eq_true_eq, initial_eq h]
  by_cases same : loop c = mk v
  · rw [same, take_reduce, mk_toWord]
  · rw [← take_lt_take_iff (m := v.length + 1) (x := loop c) (by rwa [take_reduce, Ne, take_eq_reduce_iff]),
      take_reduce, mk_toWord]

/-- Whether a simple loop equals a loop that is written out. -/
def loopIs (c : LoopCode) (v : Word) : Bool := initial c (v.length + 1) = reduce v

theorem loopIs_iff (h : Simple (loop c)) : loopIs c v ↔ loop c = mk v := by
  rw [loopIs, decide_eq_true_eq, initial_eq h]
  exact take_eq_reduce_iff

/-- **The word problem**: whether two words stand for the same braid. -/
def sameBraid (u v : Word) : Bool :=
  (List.range (pegsOf (u, v))).all fun i => loopIs (invRev v ++ u, [(i, true)]) [(i, true)]

@[polytime] theorem polyTime_sameBraid : PolyTime fun p : Word × Word => sameBraid p.1 p.2 := by polytime [invRev]

@[simp] theorem sameBraid_iff : sameBraid u v ↔ braid u = braid v := by
  have test (i : ℕ) : loopIs (invRev v ++ u, [(i, true)]) [(i, true)] ↔ braid u • (of i : F) = braid v • of i := by
    have simple : Simple (loop (invRev v ++ u, [(i, true)])) := (Braid.simple_smul _).2 (simple_of i)
    rw [loopIs_iff simple, loop, braid_append, braid_invRev, mul_smul, inv_smul_eq_iff]
    rfl
  simp only [sameBraid, List.all_eq_true, List.mem_range, test]
  exact ⟨fun h => Br.ext (lo := 0) (hi := pegsOf (u, v))
    (OnStrands.mem fun _ hl => ⟨Nat.zero_le _, lt_pegsOf (.inl hl)⟩)
    (OnStrands.mem fun _ hl => ⟨Nat.zero_le _, lt_pegsOf (.inr hl)⟩) fun i _ => h i, fun h i _ => by rw [h]⟩

end BraidConjugacy
