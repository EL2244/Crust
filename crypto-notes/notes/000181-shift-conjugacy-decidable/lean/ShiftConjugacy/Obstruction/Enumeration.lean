import ShiftConjugacy.Obstruction.Regrouping
/-!
# The sign-gyration number as a calculation with lists

`graphClass` is a sum over sets of infinite sequences. `listClass` is a program that does the same sum, with a periodic
path represented by the word of one period. The two are equal (`graphClass_toFinset`).
-/
namespace ShiftConjugacy.SignGyration
open SymbolicDynamics.FullShift
variable {α E F : Type} [Inhabited α] [Edges E] [Edges F] [Inhabited E] [Inhabited F] [DecidableEq E] [DecidableEq F]
  {j : ℕ}

/-! ## The program -/

/-- Letter `s` of the word `w` of length `j`, repeated for ever. -/
def letter (j : ℕ) (w : List α) (s : ℕ) : α := w.getD (s % j) default

/-- The paths with `j` edges. -/
def walks (G : List E) (j : ℕ) : List (List E) :=
  (List.flatMap fun w => (G.filter fun e => (w.take 1).all fun f => Nat.beq (tgt e) (src f)).map (· :: w))^[j] [[]]

/-- Those that close up and have no shorter period. -/
def cycleWords (G : List E) (j : ℕ) : List (List E) :=
  (walks G j).filter fun w => (List.range j).all (fun s => Nat.beq (tgt (letter j w s)) (src (letter j w (s + 1)))) &&
    0 < j && (List.range j).all fun p => p = 0 || (List.range j).any fun s => letter j w (s + p) ≠ letter j w s

/-- The word `w` of length `j`, read from position `i`. -/
def rotation (j : ℕ) (w : List α) (i : ℕ) : List α := (List.range j).map fun s => letter j w (s + i)

/-- The position at which the least rotation begins. -/
def wordStart (j : ℕ) (w : List (List ℕ)) : ℕ :=
  (List.range j).findIdx fun i => (List.range j).all fun i' => ¬ rotation j w i' < rotation j w i

/-- The least rotation. -/
def wordNecklace (j : ℕ) (w : List (List ℕ)) : List (List ℕ) := rotation j w (wordStart j w)

/-- The base points of length `j` in GH, each as a word in the edges of GH and as a word in those of HG. -/
def readings (G : List E) (H : List F) (j : ℕ) : List (List (List ℕ) × List (List ℕ)) :=
  ((cycleWords (G.flatMap fun e => (H.filter fun f => Nat.beq (tgt e) (src f)).map (e, ·)) j).map fun w =>
    (w.map (label name), (List.range j).map fun s => label name ((letter j w s).2, (letter j w (s + 1)).1))).filter
      fun r => wordStart j r.1 = 0

/-- The gyration of the orbits of length k, plus k/2 for each pair of orbits of length k/2, k/4, … that change
places. -/
def listClass (k : ℕ) (G : List E) (H : List F) : ℕ :=
  ((readings G H k).map fun r => wordStart k r.2).sum +
    ((List.range (k / 2 + 1)).map fun j => ((readings G H j).map fun r => ((readings G H j).map fun r' =>
      if wordNecklace j r.1 < wordNecklace j r'.1 ∧ wordNecklace j r'.2 < wordNecklace j r.2 then
        (if ∃ i ∈ List.range k, k = 2 ^ (i + 1) * j then k / 2 else 0) else 0).sum).sum).sum

/-! ## It lists the periodic paths -/

theorem letter_word {x : ℤ → α} (h : Period x j) (s : ℕ) : letter j (word j x) s = x s := by
  simp [letter, word, Nat.mod_lt s h.pos, Periods.periodic_emod (Periods.periodic_iff_shift_eq.2 h.self)]

section
omit [Inhabited E] [DecidableEq E]

theorem mem_walks_succ {G : List E} {w' : List E} :
    w' ∈ walks G (j + 1) ↔ ∃ w ∈ walks G j, ∃ e, (e ∈ G ∧ ∀ f ∈ w.take 1, tgt e = src f) ∧ e :: w = w' := by
  simp only [walks, Function.iterate_succ_apply', List.mem_flatMap, List.mem_map, List.mem_filter, List.all_eq_true,
    Nat.beq_eq]

theorem nodup_walks {G : List E} (h : G.Nodup) (j : ℕ) : (walks G j).Nodup := by
  induction j with
  | zero => simp [walks]
  | succ j ih =>
    rw [walks, Function.iterate_succ_apply']
    exact List.pairwise_flatMap.2 ⟨fun w _ => List.pairwise_map.2 ((List.Pairwise.filter _ h).imp (by simp)),
      List.Pairwise.imp (by grind) ih⟩

theorem of_mem_walks {G w : List E} (h : w ∈ walks G j) : w.length = j ∧ w ⊆ G := by
  induction j generalizing w with
  | zero => simp_all [walks]
  | succ j ih =>
    obtain ⟨w, hw, e, he, rfl⟩ := mem_walks_succ.1 h
    simp [ih hw, he.1]

end

omit [Inhabited E] in
theorem word_mem_walks {G : List E} {x : ℤ → E} (h : IsPath G.toFinset x) (j : ℕ) : word j x ∈ walks G j := by
  have succ (j) (x : ℤ → E) : word (j + 1) x = x 0 :: word j (shift 1 x) := by
    simp [word, List.range_succ_eq_map, add_comm]
  induction j generalizing x with
  | zero => simp [walks, word]
  | succ j ih =>
    refine mem_walks_succ.2 ⟨_, ih (h.shift 1), _, ⟨List.mem_toFinset.1 (h 0).1, ?_⟩, (succ j x).symm⟩
    cases j
    · simp [word]
    · simpa [succ] using (h 0).2

theorem mem_cycleWords {G w : List E} : w ∈ cycleWords G j ↔
    w ∈ walks G j ∧ ((∀ s < j, tgt (letter j w s) = src (letter j w (s + 1))) ∧ 0 < j) ∧
      ∀ p < j, p = 0 ∨ ∃ s < j, letter j w (s + p) ≠ letter j w s := by
  simp [cycleWords]

/-- One period of a periodic path is on the list. -/
theorem word_mem_cycleWords {G : List E} {x : ℤ → E} (hx : x ∈ cycles G.toFinset j) : word j x ∈ cycleWords G j := by
  obtain ⟨path, period⟩ := mem_cycles.1 hx
  simp only [mem_cycleWords, letter_word period]
  refine ⟨word_mem_walks path j, ⟨fun s _ => (path s).2, period.pos⟩, fun p lt => or_iff_not_imp_right.2 fun same => ?_⟩
  exact Nat.eq_zero_of_dvd_of_lt (period.dvd_iff.1 ((period.shift p).eq_of_forall_lt period
    fun s hs => not_not.1 fun ne => same ⟨s, hs, by rwa [add_comm]⟩)) lt

/-- A word on the list, repeated for ever, is a periodic path. -/
theorem exists_cycle_of_word {G w : List E} (hw : w ∈ cycleWords G j) : ∃ x ∈ cycles G.toFinset j, word j x = w := by
  obtain ⟨walk, ⟨closed, pos⟩, least⟩ := mem_cycleWords.1 hw
  obtain ⟨length, sub⟩ := of_mem_walks walk
  have : NeZero j := ⟨pos.ne'⟩
  let x (s : ℤ) := letter j w (s : ZMod j).val
  have value {s : ℤ} {n : ℕ} (e : (s : ZMod j) = n) : x s = letter j w n := by
    simp only [x, e, ZMod.val_natCast, letter, Nat.mod_mod]
  have get {n} (hn : n < w.length) : letter j w n = w[n] := by simp [letter, Nat.mod_eq_of_lt (length ▸ hn), hn]
  have path : IsPath G.toFinset x := fun s => by
    constructor
    · simp only [x, get ((ZMod.val_lt (s : ZMod j)).trans_eq length.symm)]
      exact List.mem_toFinset.2 (sub (List.getElem_mem _))
    · rw [value (s := s + 1) (n := (s : ZMod j).val + 1)
        (by rw [Nat.cast_succ, ZMod.natCast_zmod_val, Int.cast_add, Int.cast_one])]
      exact closed _ (ZMod.val_lt _)
  have returns : shift (j : ℤ) x = x := funext fun s => by simp [x]
  obtain ⟨p, period⟩ := exists_period pos returns
  obtain rfl : p = j := (Nat.le_of_dvd pos (period.dvd_iff.1 returns)).eq_of_not_lt fun lt => by
    obtain ⟨s, -, ne⟩ := (least p lt).resolve_left period.pos.ne'
    exact ne ((value (by simp [add_comm])).symm.trans ((congrFun period.self s).trans (value (by simp))))
  exact ⟨x, mem_cycles.2 ⟨path, period⟩,
    List.ext_getElem (by simp [word, length]) fun n _ hn => by simp [word, value (Int.cast_natCast n), get hn]⟩

theorem sum_cycles {M : Type} [AddCommGroup M] {G : List E} (h : G.Nodup) (φ : List E → M) :
    ∑ x ∈ cycles G.toFinset j, φ (word j x) = ((cycleWords G j).map φ).sum := by
  rw [← List.sum_toFinset φ (l := cycleWords G j) ((nodup_walks h j).filter _)]
  exact Finset.sum_nbij (word j) (fun x hx => List.mem_toFinset.2 (word_mem_cycleWords hx))
    (fun x hx y hy => (mem_cycles.1 hx).2.eq_of_word_eq (mem_cycles.1 hy).2)
    (fun w hw => exists_cycle_of_word (List.mem_toFinset.1 hw)) fun _ _ => rfl

/-! ## It computes the sign-gyration number -/

theorem halfTurns_eq (j k : ℕ) :
    halfTurns j k = (if ∃ i ∈ List.range k, k = 2 ^ (i + 1) * j then k / 2 else 0 : ℕ) := by
  rcases k.eq_zero_or_pos with rfl | pos
  · simp [halfTurns]
  have : (∃ i ∈ List.range k, k = 2 ^ (i + 1) * j) ↔ ∃ i, k = 2 ^ (i + 1) * j :=
    exists_congr fun i => and_iff_right_of_imp fun e =>
      List.mem_range.2 ((i.lt_succ_self.trans Nat.lt_two_pow_self).trans_le (Nat.le_of_dvd pos ⟨j, e⟩))
  by_cases h : ∃ i, k = 2 ^ (i + 1) * j
  · rw [halfTurns, ite_eq_left h, ite_eq_left (this.2 h)]
  · rw [halfTurns, ite_eq_right h, ite_eq_right (mt this.1 h), Nat.cast_zero]

/-- The base point and the necklace can be found from one period. -/
theorem Period.spelled {y : ℤ → List ℕ} (p : Period y j) :
    wordStart j (word j y) = start j y ∧ wordNecklace j (word j y) = necklace j y := by
  have (i : ℕ) : rotation j (word j y) i = word j (shift i y) := by
    simp only [rotation, letter_word p, add_comm _ i]; rfl
  have e : wordStart j (word j y) = start j y := by simp only [wordStart, start, this]; congr!
  exact ⟨e, by rw [wordNecklace, e, this, necklace]⟩

variable {G : List E} {H : List F} {k : ℕ}

/-- The list of readings has one entry for each orbit. -/
theorem sum_readings (hG : G.Nodup) (hH : H.Nodup) (j : ℕ) (φ : ℕ → List (List ℕ) → List (List ℕ) → ZMod k) :
    ∑ x ∈ bases j (cycles (concat G.toFinset H.toFinset) j) (reading name),
      φ (start j (reading name (regroup x))) (necklace j (reading name x)) (necklace j (reading name (regroup x))) =
    ((readings G H j).map fun r => φ (wordStart j r.2) (wordNecklace j r.1) (wordNecklace j r.2)).sum := by
  have filter {β} (l : List β) (p : β → Bool) (f : β → ZMod k) :
      ((l.filter p).map f).sum = (l.map fun b => if p b then f b else 0).sum := by simp [List.sum_map_ite]
  have edges : (G.flatMap fun e => (H.filter fun f => Nat.beq (tgt e) (src f)).map (e, ·)).toFinset =
      concat G.toFinset H.toFinset := by
    ext ⟨e, f⟩
    simp only [mem_concat, List.mem_toFinset, List.mem_flatMap, List.mem_map, List.mem_filter, Nat.beq_eq]; grind
  rw [readings, filter, List.map_map, ← sum_cycles, edges, bases, Finset.sum_filter]
  · refine Finset.sum_congr rfl fun x hx => ?_
    have p := (mem_cycles.1 hx).2
    have first : (word j x).map (label name) = word j (reading name x) := List.map_map
    have second : (List.range j).map (fun s : ℕ => label name ((x s).2, (x (s + 1 : ℕ)).1)) =
      word j (reading name (regroup x)) := rfl
    simp only [Function.comp, letter_word p, first, second, decide_eq_true_eq,
      ((reads_reading label_injective.injOn j).period_apply hx).spelled,
      Period.spelled (y := reading name (regroup x)) (((recodes_regroup _ _).reads j).period_apply hx)]
  · exact List.pairwise_flatMap.2 ⟨fun w _ => List.pairwise_map.2 ((List.Pairwise.filter _ hH).imp (by simp)),
      List.Pairwise.imp (by grind) hG⟩

/-- **The program is correct.** -/
theorem graphClass_toFinset (hG : G.Nodup) (hH : H.Nodup) (k : ℕ) :
    graphClass k G.toFinset H.toFinset = listClass k G H := by
  have sum := sum_readings (k := k) hG hH
  have range (n) (φ : ℕ → ZMod k) : ((List.range n).map φ).sum = ∑ j ∈ Finset.range n, φ j := rfl
  simp only [listClass, Nat.cast_add, Nat.cast_list_sum, List.map_map, Function.comp_def]
  rw [graphClass, recodingClass, signGyration, range]
  refine congrArg₂ (· + ·) ?_ (Finset.sum_congr rfl fun j _ => ?_)
  · rw [← sum k fun s _ _ => s, gyration]; rfl
  -- That was the gyration. Each sign is a double sum over the orbits.
  obtain ⟨term, eq⟩ : ∃ term : List (List ℕ) → List (List ℕ) → List (List ℕ) → List (List ℕ) → ZMod k, ∀ a b a' b',
    ((if a < a' ∧ b' < b then (if ∃ i ∈ List.range k, k = 2 ^ (i + 1) * j then k / 2 else 0) else 0 : ℕ) : ZMod k) =
      term a b a' b' := ⟨_, fun _ _ _ _ => rfl⟩
  simp only [eq]
  rw [sign_eq,
    ← sum j fun _ a b => ((readings G H j).map fun r => term a b (wordNecklace j r.1) (wordNecklace j r.2)).sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← sum j fun _ => term (necklace j (reading name x)) (necklace j (reading name (regroup x)))]
  refine Finset.sum_congr rfl fun y _ => ?_
  simp only [← eq, Function.comp, halfTurns_eq]
  split_ifs <;> simp

end ShiftConjugacy.SignGyration
