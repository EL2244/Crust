import OneWayActions.Tables.Basic

/-!
# An entry is fresh until it is read

Hence encodings are rarely guessed, which is the event (Guess) in the proof of Lemma 5.3, and the threshold of a vote is
random even though the vote was chosen adaptively, which is the event (Threshold). For both, we fix all the entries but one,
and follow the algorithm for as long as it does not hit that entry.
-/

noncomputable section
namespace OneWayActions
open Cryptography Classical

variable {I α : Type}

/-! ## Lists of lookups -/

/-- The lookups invert the string `y` before they read the entry `i`. -/
def Guesses (lookups : List (Lookup I)) (i : I) (y : List Bool) : Prop :=
  ∃ before after, lookups = before ++ .invert y :: after ∧ .read i ∉ before

theorem not_guesses_nil (i : I) (y : List Bool) : ¬Guesses [] i y := by simp [Guesses]

theorem guesses_cons {x : Lookup I} {lookups : List (Lookup I)} {i : I} {y : List Bool} :
    Guesses (x :: lookups) i y ↔ x = .invert y ∨ x ≠ .read i ∧ Guesses lookups i y := by
  constructor
  · rintro ⟨_ | ⟨first, before⟩, after, eq, unread⟩
    · exact .inl (List.cons.inj eq).1
    · obtain ⟨rfl, rest⟩ := List.cons.inj eq
      rw [List.mem_cons, not_or] at unread
      exact .inr ⟨Ne.symm unread.1, before, after, rest, unread.2⟩
  · rintro (rfl | ⟨other, before, after, rfl, unread⟩)
    · exact ⟨[], lookups, rfl, List.not_mem_nil⟩
    · exact ⟨x :: before, after, rfl, by simp [unread, other.symm]⟩

theorem guesses_of_notMem {lookups : List (Lookup I)} {i : I} {y : List Bool} (inverts : .invert y ∈ lookups)
    (unread : .read i ∉ lookups) : Guesses lookups i y := by
  obtain ⟨before, after, rfl⟩ := List.append_of_mem inverts
  exact ⟨before, after, rfl, fun mem => unread (List.mem_append_left _ mem)⟩

theorem Guesses.append {lookups : List (Lookup I)} {i : I} {y : List Bool} (h : Guesses lookups i y)
    (later : List (Lookup I)) : Guesses (lookups ++ later) i y := by
  obtain ⟨before, after, rfl, unread⟩ := h
  exact ⟨before, after ++ later, by simp, unread⟩

theorem card_read_le (U : Finset I) (lookups : List (Lookup I)) :
    (U.filter fun i => .read i ∈ lookups).card ≤ lookups.length :=
  (Finset.card_le_card_of_injOn Lookup.read (fun _ mem => List.mem_toFinset.2 (Finset.mem_filter.1 mem).2)
    fun _ _ _ _ => Lookup.read.inj).trans lookups.toFinset_card_le

variable [Entries I]

/-- If a lookup does not hit the entry `i`, then its reply does not depend on what is there. -/
theorem reply_update {F : Table I} {x : Lookup I} {i : I} {y : List Bool} (other : x ≠ .read i)
    (wrong : IsEncoding i → x ≠ .invert y) : Table.reply (Function.update F i y) x = Function.update (F.reply x) i none := by
  funext j
  by_cases same : j = i
  · subst same
    have misses : ¬x.Hits (Function.update F j y) j := by cases x <;> simp_all [Lookup.Hits, eq_comm]
    simp [Table.reply, misses]
  · have hits : x.Hits (Function.update F i y) j ↔ x.Hits F j := by cases x <;> simp [Lookup.Hits, same]
    simp [Table.reply, hits, same]

/-! ## Guessed encodings -/

/-- One of the lookups inverts an encoding in `U` that no earlier lookup has read. -/
def Lucky (U : Finset I) (F : Table I) (lookups : List (Lookup I)) : Prop :=
  ∃ i ∈ U, IsEncoding i ∧ Guesses lookups i (F i)

/-- Each lookup has one chance to guess the string in the entry `i`. -/
theorem pr_guesses_le (F : Table I) (i : I) (M : TableAlg I α) (q : ℕ) :
    ((randomString (width i)).pr fun y => (M.asked (Table.reply (Function.update F i y))).length ≤ q ∧
      Guesses (M.asked (Table.reply (Function.update F i y))) i y) ≤ q * (1 / 2 ^ width i) := by
  induction M generalizing q with
  | ret a => exact (Law.pr_eq_zero _ fun y h => not_guesses_nil i y h.2).trans_le (by positivity)
  | ask x next ih =>
    obtain _ | q := q
    · simp
    have now : ((randomString (width i)).pr fun y => x = .invert y) ≤ 1 / 2 ^ width i := by
      cases x with
      | read j => simp
      | invert y₀ =>
        refine (Law.pr_mono _ fun y eq => (Lookup.invert.inj eq).symm).trans ((mass_randomString _ y₀).trans_le ?_)
        split_ifs <;> simp
    refine (Law.pr_le_add _ fun y ⟨short, guess⟩ => ?_).trans
      ((add_le_add now (ih (Function.update (F.reply x) i none) q)).trans_eq (by push_cast; ring))
    refine or_iff_not_imp_left.2 fun wrong => ?_
    obtain ⟨other, later⟩ := (guesses_cons.1 guess).resolve_left wrong
    rw [← reply_update other fun _ => wrong]
    exact ⟨Nat.le_of_succ_le_succ short, later⟩

/-- **Encodings are rarely guessed.** -/
theorem pr_lucky_le (U : Finset I) (F₀ : Table I) (M : TableAlg I α) (q : ℕ) :
    ((redraw U F₀).pr fun F => (M.asked F.reply).length ≤ q ∧ Lucky U F (M.asked F.reply)) ≤ q * density U :=
  calc ((redraw U F₀).pr fun F => (M.asked F.reply).length ≤ q ∧ Lucky U F (M.asked F.reply))
      ≤ (redraw U F₀).pr fun F => ∃ i ∈ U.filter IsEncoding,
          (M.asked F.reply).length ≤ q ∧ Guesses (M.asked F.reply) i (F i) :=
        Law.pr_mono _ fun _ ⟨short, i, mem, encoding, guess⟩ => ⟨i, Finset.mem_filter.2 ⟨mem, encoding⟩, short, guess⟩
    _ ≤ ∑ i ∈ U.filter IsEncoding, (q * (1 / 2 ^ width i) : ℝ) :=
        (Law.pr_exists_mem_le _ _ _).trans <| Finset.sum_le_sum fun i mem => by
          rw [pr_redraw_update (Finset.mem_filter.1 mem).1]
          simpa only [Function.update_self] using Law.ex_le_const _ fun F => pr_guesses_le F i M q
    _ = q * density U := (Finset.mul_sum _ _ _).symm

/-! ## Thresholds -/

/-- Whether an algorithm reads an entry that is not an encoding does not depend on what is there. -/
theorem read_mem_asked_update {i : I} (threshold : ¬IsEncoding i) (M : TableAlg I α) (F : Table I) (y : List Bool) :
    .read i ∈ M.asked (Table.reply (Function.update F i y)) ↔ .read i ∈ M.asked F.reply := by
  have same (x : Lookup I) (other : x ≠ .read i) : Table.reply (Function.update F i y) x = F.reply x := by
    rw [reply_update other threshold.elim, ← reply_update (y := F i) other threshold.elim, Function.update_eq_self]
  simpa using M.exists_asked_congr (bad := (· = .read i)) same

/-- **Wald's inequality.** If each entry has a small mean cost, then so have the entries that an algorithm chooses to read.
Encodings must cost nothing, since an inversion can reveal them before they are read. -/
theorem ex_sum_read_le (U : Finset I) (F₀ : Table I) {M : TableAlg I α} {q : ℕ} (few : M.AtMost q)
    (cost : I → List Bool → ℝ) {ε : ℝ} (nonneg : 0 ≤ ε) (cheap : ∀ i ∈ U, (randomString (width i)).ex (cost i) ≤ ε)
    (thresholds : ∀ i y, IsEncoding i → cost i y = 0) :
    ((redraw U F₀).ex fun F => ∑ i ∈ U with .read i ∈ M.asked F.reply, cost i (F i)) ≤ q * ε := by
  have each (i : I) (mem : i ∈ U) : ((redraw U F₀).ex fun F => if .read i ∈ M.asked F.reply then cost i (F i) else 0) ≤
      (redraw U F₀).ex fun F => if .read i ∈ M.asked F.reply then ε else 0 := by
    by_cases encoding : IsEncoding i
    · exact Law.ex_mono _ fun F => by split_ifs <;> simp [thresholds i _ encoding, nonneg]
    refine (ex_redraw_update mem _).trans_le (Law.ex_mono _ fun F => ?_)
    by_cases read : .read i ∈ M.asked F.reply
    · simpa [read_mem_asked_update encoding, read] using cheap i mem
    · simp [read_mem_asked_update encoding, read]
  calc ((redraw U F₀).ex fun F => ∑ i ∈ U with .read i ∈ M.asked F.reply, cost i (F i))
      ≤ (redraw U F₀).ex fun F => ∑ i ∈ U with .read i ∈ M.asked F.reply, ε := by
        simpa only [Finset.sum_filter, Law.ex_sum] using Finset.sum_le_sum each
    _ ≤ q * ε := Law.ex_le_const _ fun F => by
        rw [Finset.sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 ((card_read_le U _).trans (few.length_le _))) nonneg

end OneWayActions
