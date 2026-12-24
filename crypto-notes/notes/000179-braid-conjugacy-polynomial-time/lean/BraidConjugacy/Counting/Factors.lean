import BraidConjugacy.Counting.Tables
import BraidConjugacy.Loops.Size
import BraidConjugacy.Algorithms.Clock

/-!
# The short subwords of a long loop

A code can stand for a loop of exponential length. If the loop is simple, we can still list its short subwords in
polynomial time, because its tables of frequencies stay small. This is the only access that the algorithms have to long
loops, and it stands in for the operations on normal coordinates in Section 9 of the paper.
-/

noncomputable section

namespace BraidConjugacy

open FreeGroup Finset Complexity

@[polytime] theorem polyTime_reduce : PolyTime fun w : Word => reduce w :=
  PTime.polyTime <| .listRec (σ := fun _ => reduce) (l := fun w => w)
    (f := fun _ l w => if w.head? = some (opposite l) then w.tail else l :: w)
    (fun _ ⟨i, s⟩ w => by
      rw [reduce_cons]
      rcases reduce w with _ | ⟨⟨j, t⟩, v⟩
      · rfl
      · cases s <;> cases t <;> simp [consReduce, eq_comm])
    (by polytime) (.const []) (by polytime) .size
    fun _ s h => size_enc_le_of_sublist ((reduce_sublist s).trans h.sublist)

@[polytime] theorem polyTime_ofWord : PolyTime fun p : ℕ × Word => Table.ofWord p.1 p.2 := by
  polytime [invRev]

@[polytime] theorem polyTime_extend : PolyTime fun p : ℕ × Table => p.2.extend p.1 := by polytime

@[polytime] theorem polyTime_stir : PolyTime fun p : ℕ × Letter × Table => p.2.2.stir p.1 p.2.1 := by polytime

/-- A number of pegs that includes all those mentioned in the code. -/
def pegsOf (c : LoopCode) : ℕ := ((c.1 ++ c.2).map (·.1)).sum + 2

variable {c : LoopCode}

theorem lt_pegsOf {l : Letter} (h : l ∈ c.1 ∨ l ∈ c.2) : l.1 + 1 < pegsOf c := by
  have := List.single_le_sum (l := (c.1 ++ c.2).map (·.1)) (fun _ _ => Nat.zero_le _) l.1
    (List.mem_map_of_mem (List.mem_append.2 h))
  unfold pegsOf
  omega

/-- The loop after the last `i` letters of the braid word have acted. -/
def partlyStirred (c : LoopCode) (i : ℕ) : F := loop (c.1.drop (c.1.length - i), c.2)

theorem isLoop_partlyStirred (h : Simple (loop c) ∧ loop c ≠ 1) (i : ℕ) : IsLoop (pegsOf c) (partlyStirred c i) :=
  IsLoop.smul ⟨mk_mem_Fr fun _ hl => ⟨Nat.zero_le _, Nat.lt_of_succ_lt (lt_pegsOf (c := c) (.inr hl))⟩,
    fun e => h.2 (by rw [loop, e, smul_one]), (braid c.1).simple_smul.1 h.1⟩
    (OnStrands.mem fun _ hl => ⟨Nat.zero_le _, lt_pegsOf (.inl (List.mem_of_mem_drop hl))⟩)

/-- Tables have polynomially many entries, and their frequencies have polynomially many digits. -/
theorem exists_table_bound : ∃ bound : LoopCode × ℕ → ℕ, PolyTime bound ∧
    ∀ c m, Simple (loop c) ∧ loop c ≠ 1 → ∀ i, ∀ k ≤ m, codeLength (table (partlyStirred c i) k) ≤ bound (c, m) := by
  have side := SmallIf.le (e := enc) (n := fun p : LoopCode × ℕ => 2 * pegsOf p.1 + 1) (PTime.pbound (by polytime))
  have word := SmallIf.list (n := fun p : LoopCode × ℕ => p.2) (PTime.pbound (by polytime))
    (side.prod (.of_bounded (P := fun _ _ => True) (Bounded.const Bool)))
  have number := SmallIf.le_binary (e := enc)
    (n := fun p : LoopCode × ℕ => (2 ^ (p.1.2.length + 3 * p.1.1.length) + 1) * 2) (by polytime)
  obtain ⟨_, poly, le⟩ := SmallIf.list
    (n := fun p : LoopCode × ℕ => (2 * pegsOf p.1 + 1) ^ 2 + p.2 * (2 * pegsOf p.1 + 1) ^ 4)
    (PTime.pbound (by polytime)) ((side.prod (word.prod side)).prod number)
  obtain ⟨bound, time, le'⟩ := poly.exists_ptime
  refine ⟨bound, time.polyTime, fun c m h i k hk => ?_⟩
  have hx := isLoop_partlyStirred h i
  refine (codeLength_eq _).trans_le ((le (c, m) (sorted (table _ k)) ⟨?_, fun _ mem => ?_⟩).trans (le' _))
  · rw [length_sorted]
    exact card_image_le.trans ((card_itineraries_le hx k).trans (by gcongr))
  · obtain ⟨⟨a, v, b⟩, taken, rfl⟩ := mem_image.1 (mem_sorted.1 mem)
    obtain ⟨rfl, ne⟩ := mem_itineraries.1 taken
    obtain ⟨ha, hb, hv⟩ := sides_of_frequency hx.mem ne
    have small : Small (c.2.length + 3 * c.1.length) (partlyStirred c i) := (small_loop _).mono (by simp)
    exact ⟨⟨(mem_range.1 ha).le, ⟨hk, fun l hl => ⟨by have := hv l hl; dsimp only; omega, trivial⟩⟩,
      (mem_range.1 hb).le⟩, frequency_le.trans (Nat.mul_le_mul_right 2 (Nat.succ_le_succ small.1))⟩

/-- A sequence can be followed in polynomial time on the inputs for which its members stay short. -/
theorem polyTimeOn_sequence {α β : Type} [Coded α] [Coded β] {P : α → Prop} {count bound : α → ℕ} (state : α → ℕ → β)
    (step : α → ℕ → β → β) (start : PolyTimeOn P (state · 0))
    (hstep : PolyTime fun p : α × ℕ × β => step p.1 p.2.1 p.2.2)
    (hcount : PolyTime count) (hbound : PolyTime bound)
    (next : ∀ a, P a → ∀ i < count a, step a i (state a i) = state a (i + 1))
    (short : ∀ a, P a → ∀ i ≤ count a, codeLength (state a i) ≤ bound a) : PolyTimeOn P fun a => state a (count a) := by
  obtain ⟨first, hfirst, eq⟩ := start
  have run (a : α) (ha : P a) (i : ℕ) (hi : i ≤ count a) :
      (fun s : ℕ × β => (s.1 + 1, step a s.1 s.2))^[i] (0, first a) = (i, state a i) := by
    induction i with
    | zero => exact congrArg (Prod.mk 0) (eq a ha)
    | succ i ih => rw [Function.iterate_succ_apply', ih (by omega), next a ha i hi]
  obtain ⟨g, hg, eq'⟩ := (polyTimeOn_iterate (P := P) (step := fun a (s : ℕ × β) => (s.1 + 1, step a s.1 s.2))
    (start := fun a => (0, first a)) (bound := fun a => 2 * count a + 2 + bound a) (by polytime) hcount (by polytime)
    (by polytime) fun a ha i hi => by
      have := short a ha i hi
      rw [run a ha i hi]
      rw [codeLength_eq] at this ⊢
      show (enc i).size + (enc (state a i)).size + 1 ≤ _
      rw [size_enc_nat]
      omega).comp (g := Prod.snd) (by polytime)
  exact ⟨g, hg, fun a ha => (eq' a ha).trans (congrArg Prod.snd (run a ha _ le_rfl))⟩

/-- **The tables of a simple loop take polynomial time**: stir the table of turns letter by letter, then extend it. -/
theorem polyTimeOn_table :
    PolyTimeOn (fun p : LoopCode × ℕ => Simple (loop p.1) ∧ loop p.1 ≠ 1) fun p => table (loop p.1) p.2 := by
  obtain ⟨bound, hbound, short⟩ := exists_table_bound
  have stirred := polyTimeOn_sequence (P := fun p : LoopCode × ℕ => Simple (loop p.1) ∧ loop p.1 ≠ 1)
    (count := fun p => p.1.1.length) (fun p i => table (partlyStirred p.1 i) 0)
    (fun p i T => T.stir (pegsOf p.1) (p.1.1.getD (p.1.1.length - (i + 1)) (0, true)))
    ⟨fun p => Table.ofWord (pegsOf p.1) (reduce p.1.2), by polytime, fun p h => by
      refine Eq.trans ?_ (ofWord_eq_table (isLoop_partlyStirred h 0).mem)
      simp [partlyStirred, loop]⟩
    (by polytime) (by polytime) hbound (fun p h i hi => by
      have lt : p.1.1.length - (i + 1) < p.1.1.length := by omega
      simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem lt, Option.getD_some]
      rw [stir_table (isLoop_partlyStirred h i) (lt_pegsOf (.inl (List.getElem_mem lt)))]
      simp only [partlyStirred, loop]
      rw [List.drop_eq_getElem_cons lt, ← mul_smul, ← braid_append,
        show p.1.1.length - (i + 1) + 1 = p.1.1.length - i by omega, List.singleton_append])
    fun p h i _ => short p.1 p.2 h i 0 (Nat.zero_le _)
  have extended := polyTimeOn_sequence (β := Table) (count := fun p : LoopCode × ℕ => p.2)
    (fun p k => table (partlyStirred p.1 p.1.1.length) k) (fun p _ T => T.extend (pegsOf p.1)) stirred (by polytime)
    (by polytime) hbound (fun _ h _ _ => extend_table (isLoop_partlyStirred h _)) fun p h => short p.1 p.2 h _
  simpa only [partlyStirred, Nat.sub_self, List.drop_zero] using extended

/-- The letter that leaves by the side `s`. -/
def letterAt (s : ℕ) : Option Letter := if s = 0 then none else some ((s - 1) / 2, decide (s % 2 = 1))

theorem letterAt_headSide (w : Word) : letterAt (headSide w) = w.head? := by
  rcases w with _ | ⟨⟨i, _ | _⟩, w⟩ <;> simp [letterAt] <;> omega

/-- The subwords of length `m` of a simple loop and of its inverse, each with the letters before and after it. -/
def factors (c : LoopCode) (m : ℕ) : List (Option Letter × Word × Option Letter) :=
  (sorted (clocked (fun p : LoopCode × ℕ => Simple (loop p.1) ∧ loop p.1 ≠ 1)
    (fun p => table (loop p.1) p.2) (c, m))).map fun e => ((letterAt e.1.1).map opposite, e.1.2.1, letterAt e.1.2.2)

@[polytime] theorem polyTime_factors : PolyTime fun p : LoopCode × ℕ => factors p.1 p.2 := by
  have := polyTime_clocked (fun p : LoopCode × ℕ => Simple (loop p.1) ∧ loop p.1 ≠ 1) fun p => table (loop p.1) p.2
  unfold factors
  generalize clocked (α := LoopCode × ℕ) (β := Table) _ _ = tables at this
  polytime

/-- **The list of subwords is correct.** -/
theorem mem_factors (h : Simple (loop c)) (ne : loop c ≠ 1) {m : ℕ} {a b : Option Letter} {v : Word} :
    (a, v, b) ∈ factors c m ↔ v.length = m ∧ ∃ p q, ((loop c).toWord = p ++ v ++ q ∨ (loop c)⁻¹.toWord = p ++ v ++ q) ∧
      p.getLast? = a ∧ q.head? = b := by
  have last (p : Word) : (invRev p).head?.map opposite = p.getLast? := by
    induction p using List.reverseRecOn with
    | nil => rfl
    | append_singleton p l _ =>
      simp only [invRev_concat, List.head?_cons, Option.map_some, opposite_opposite, List.getLast?_concat]
  rw [factors, polyTimeOn_table.clocked_eq (a := (c, m)) ⟨h, ne⟩, List.mem_map]
  constructor
  · rintro ⟨_, mem, same⟩
    obtain ⟨⟨a, v, b⟩, taken, rfl⟩ := mem_image.1 (mem_sorted.1 mem)
    rw [mem_itineraries, frequency_ne_zero_iff_subword ne] at taken
    obtain ⟨length, p, q, word, rfl, rfl⟩ := taken
    simp only [letterAt_headSide, last] at same
    cases same
    exact ⟨length, p, q, word, rfl, rfl⟩
  · rintro ⟨length, p, q, word, rfl, rfl⟩
    exact ⟨_, mem_sorted.2 (mem_image_of_mem _ (mem_itineraries.2
      ⟨length, (frequency_ne_zero_iff_subword ne).2 ⟨p, q, word, rfl, rfl⟩⟩)), by simp only [letterAt_headSide, last]⟩

end BraidConjugacy
