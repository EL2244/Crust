import OTCombiners.Conversation.Regular
import OTCombiners.Conversation.Accidents
/-!
# The run is almost always successful (Lemma 6.7)

The states stay good because moves start when no item is heavy. Few items are published, because each has a fair chance
of being one of the few that the parties have touched. The paper aborts after too many publications. We instead choose a
time at which the conversation is almost always over.
-/
noncomputable section
namespace OTCombiners.Conversation
open Finset

variable {Item Val Msg Ann A B : Type} {C : Conversation Item Val Msg Ann A B} {i : ℕ} {w : Run Item Val A B}
  {Typical : (Item → Val) → Set Item → Prop}

variable (C i w) in
/-- The state at time `i` is good. -/
abbrev IsGood : Prop := Good (C.state i w).history.published (C.state i w).memory

variable (C i w) in
/-- The state at time `i` is good, and no item is heavy. -/
def Ready : Prop := C.IsGood i w ∧ ∀ x, ¬ C.Heavy (C.state i) (C.state i w).history x

variable (C i w) in
/-- In addition, all messages have been sent. -/
def Over : Prop := C.Ready i w ∧ (C.state i w).history.messages.length = C.rounds

variable (C i w) in
/-- The next move touches a private item of the other party. -/
def Collides : Prop := ¬ Good (C.state i w).history.published (C.afterMove (C.state i w) w)

theorem of_step_publish {x : Item} (h : C.step i w = .publish x) : C.Heavy (C.state i) (C.state i w).history x := by
  unfold step rule at h
  split_ifs at h with heavy
  exact Step.publish.inj h ▸ heavy.choose_spec

theorem of_step_wait (h : C.step i w = .wait) :
    (∀ x, ¬ C.Heavy (C.state i) (C.state i w).history x) ∧ (C.state i w).history.messages.length = C.rounds := by
  unfold step rule at h
  split_ifs at h with heavy early
  exact ⟨not_exists.1 heavy, (C.length_messages_le i w).antisymm (not_lt.1 early)⟩

/-! ## The states stay good -/

/-- A move from a good state with no heavy item rarely collides, given any event `D` about the history. -/
theorem Admissible.pr_collides_le (hC : C.Admissible) (large : 2 ≤ C.t) (i : ℕ) (D : History Item Val Msg Ann → Prop) :
    (C.runs.pr fun w => D (C.state i w).history ∧ C.Ready i w ∧ C.Collides i w) ≤
      4 / (C.t : ℝ) ^ 2 * C.runs.pr fun w => D (C.state i w).history := by
  have nonneg : 0 ≤ 4 / (C.t : ℝ) ^ 2 := by positivity
  refine pr_le_mul_of_fibers _ (fun w => (C.state i w).history) nonneg fun w₀ ⟨d, ⟨_, light⟩, _⟩ => ?_
  generalize (C.state i w₀).history = σ at d light ⊢
  have rare : (C.runs.pr fun w => GoodAt σ (C.state i w) ∧ ¬ Good σ.published (C.afterMove (C.state i w) w)) ≤
      4 / (C.t : ℝ) ^ 2 * C.runs.pr fun w => GoodAt σ (C.state i w) := by
    rcases (C.runs.pr_nonneg fun w => GoodAt σ (C.state i w)).eq_or_lt with zero | occurs
    · rw [← zero, mul_zero, zero]
      exact Law.pr_mono _ fun _ h => h.1
    · obtain ⟨α, β, h⟩ := hC.regular large occurs light
      have safe := h fun _ => True
      simp only [Law.pr_true, and_true] at safe
      linarith [C.runs.pr_and_add_pr_and_not (fun w => GoodAt σ (C.state i w))
        fun w => Good σ.published (C.afterMove (C.state i w) w)]
  refine (Law.pr_mono _ ?_).trans (rare.trans (mul_le_mul_of_nonneg_left (Law.pr_mono _ ?_) nonneg))
  · rintro w ⟨rfl, -, ready, collides⟩
    exact ⟨⟨rfl, ready.1⟩, collides⟩
  · rintro w ⟨rfl, -⟩
    exact ⟨rfl, d⟩

/-! ## The conversation is short -/

/-- The expected number of moves. -/
theorem Admissible.sum_pr_move_le (hC : C.Admissible) (n : ℕ) :
    ∑ i ∈ range n, C.runs.pr (C.step i · = .move) ≤ C.t := by
  refine sum_pr_le_of_counter _ (fun i w => (C.state i w).history.messages.length) (fun i w => ?_) (fun i w h => ?_)
    fun w => (C.length_messages_le n w).trans hC.rounds
  · rw [state_succ]
    cases C.step i w <;> simp [advance, History.messages]
  · simp [state_succ, h, advance, History.messages]

variable (C i w) in
/-- The step at time `i` publishes an item that some party has touched. -/
def Finds : Prop := ∃ x, C.step i w = .publish x ∧ ∃ p, x ∈ items ((C.state i w).memory p)

/-- The parties touch at most `2 t²` items, and none is published twice. -/
theorem Admissible.sum_pr_finds_le (hC : C.Admissible) (n : ℕ) :
    ∑ i ∈ range n, C.runs.pr (C.Finds i) ≤ 2 * (C.t : ℝ) ^ 2 := by
  classical
  let found (i w) : Finset Item :=
    (((C.state i w).memory .alice ++ (C.state i w).memory .bob).map (·.1)).toFinset.filter
      (· ∈ items (C.state i w).history.published)
  have mem {i w x} :
      x ∈ found i w ↔ (∃ p, x ∈ items ((C.state i w).memory p)) ∧ x ∈ items (C.state i w).history.published := by
    simp [found, Party.exists_iff, items]
  have mono (i w) : found i w ⊆ found (i + 1) w := fun x h => by
    obtain ⟨⟨p, touched⟩, common⟩ := mem.1 h
    refine mem.2 ⟨⟨p, ?_⟩, ?_⟩ <;> rw [state_succ] <;> cases C.step i w
    exacts [touched, by simp only [advance, afterMove]; split_ifs <;> simp [touched], touched,
      by simp [advance, History.published, common], common, common]
  refine (sum_pr_le_of_counter _ (fun i w => (found i w).card) (N := C.t * C.t + C.t * C.t)
    (fun i w => card_le_card (mono i w)) (fun i w finds => ?_) fun w => ?_).trans_eq (by push_cast; ring)
  · obtain ⟨x, step, touched⟩ := finds
    refine card_lt_card ((ssubset_iff_of_subset (mono i w)).2 ⟨x, ?_, fun h => (of_step_publish step).1 (mem.1 h).2⟩)
    rw [mem, state_succ, step]
    exact ⟨touched, by simp [advance, History.published]⟩
  · refine (card_filter_le _ _).trans ((List.toFinset_card_le _).trans ?_)
    rw [List.length_map, List.length_append]
    exact add_le_add (hC.length_memory_le n w _) (hC.length_memory_le n w _)

/-- A heavy item has been touched with probability more than `1 / t⁴`. -/
theorem Admissible.pr_publish_le (hC : C.Admissible) (i : ℕ) :
    (C.runs.pr fun w => C.IsGood i w ∧ ∃ x, C.step i w = .publish x) ≤ (C.t : ℝ) ^ 4 * C.runs.pr (C.Finds i) := by
  have pos : 0 < (C.t : ℝ) ^ 4 := pow_pos (Nat.cast_pos.2 hC.pos) _
  refine pr_le_mul_of_fibers _ (fun w => (C.state i w).history) pos.le fun w₀ ⟨_, x, step⟩ => ?_
  have heavy := (of_step_publish step).2.le
  rw [one_div_mul_eq_div, div_le_iff₀' pos] at heavy
  refine (Law.pr_mono _ ?_).trans (heavy.trans (mul_le_mul_of_nonneg_left (Law.pr_mono _ ?_) pos.le))
  · exact fun w ⟨same, good, _⟩ => ⟨same, same ▸ good⟩
  · exact fun w ⟨⟨same, _⟩, touched⟩ => ⟨same, x, (congrArg _ same).trans step, touched⟩

/-- The expected number of moves and publications in good states is at most `3 t⁶`, so at some time before `t⁷` neither
is likely. -/
theorem Admissible.exists_quiet_time (hC : C.Admissible) :
    ∃ T < C.t ^ 7, (C.runs.pr fun w => C.IsGood T w ∧ C.step T w ≠ .wait) ≤ 3 / C.t := by
  have one : (1 : ℝ) ≤ C.t := by exact_mod_cast hC.pos
  have busy (i : ℕ) : (C.runs.pr fun w => C.IsGood i w ∧ C.step i w ≠ .wait) ≤
      (C.t : ℝ) ^ 4 * C.runs.pr (C.Finds i) + C.runs.pr (C.step i · = .move) := by
    refine (Law.pr_le_add _ fun w => ?_).trans (add_le_add (hC.pr_publish_le i) le_rfl)
    cases C.step i w <;> simp
  simp only [← mem_range]
  refine exists_le_of_sum_le ⟨0, mem_range.2 (Nat.pow_pos hC.pos)⟩ ((sum_le_sum fun i _ => busy i).trans ?_)
  rw [sum_add_distrib, ← mul_sum, sum_const, card_range, nsmul_eq_mul, Nat.cast_pow]
  calc _ ≤ (C.t : ℝ) ^ 4 * (2 * (C.t : ℝ) ^ 2) + (C.t : ℝ) ^ 6 :=
        add_le_add (mul_le_mul_of_nonneg_left (hC.sum_pr_finds_le _) (by positivity))
          ((hC.sum_pr_move_le _).trans (le_self_pow₀ one (by omega)))
    _ = _ := by
      have : (C.t : ℝ) ≠ 0 := by linarith
      field_simp
      ring

/-! ## Putting the three bounds together -/

/-- A run that has ended is successful, unless it was spoiled or a move collided. -/
theorem successful_of_no_failure {T : ℕ} (start : Typical w.2 ∅) (unspoiled : ∀ i ≤ T, ¬ C.Spoiled Typical i w)
    (moves : ∀ i < T, C.step i w = .move → C.Ready i w → ¬ C.Collides i w) (last : C.Ready T w → ¬ C.Collides T w)
    (ended : C.IsGood T w → C.step T w = .wait) : C.Successful Typical T w ∧ C.Over T w := by
  have typical (i) (hi : i ≤ T) : Typical w.2 (C.seenAt i w) := by
    induction i with
    | zero => simpa [seenAt, seen, state, History.published] using start
    | succ i ih => exact by_contra fun h => unspoiled i (by omega) ⟨ih (by omega), fun both => h both.2⟩
  have keeps (i) (hi : i ≤ T) : Keeps (Typical w.2) w.2 (C.seenAt i w) (C.nextMove (C.state i w) w.1) :=
    by_contra fun h => unspoiled i hi ⟨typical i hi, fun both => h both.1⟩
  have safe (i) (hi : i < T) (step : C.step i w = .move) (good : C.IsGood i w) :=
    not_not.1 (moves i hi step ⟨good, (of_step_move step).1⟩)
  have good (i) (hi : i ≤ T) : C.IsGood i w := by
    induction i with
    | zero => exact fun x h => h .alice
    | succ i ih =>
      replace ih := ih (by omega)
      rw [IsGood, state_succ]
      cases step : C.step i w with
      | publish x => exact fun y h => by simp [advance, History.published, ih y h]
      | move => exact safe i hi step ih
      | wait => exact ih
  obtain ⟨light, finished⟩ := of_step_wait (ended (good T le_rfl))
  have ready : C.Ready T w := ⟨good T le_rfl, light⟩
  exact ⟨⟨good, typical, fun i hi step => ⟨safe i hi step (good i hi.le), keeps i hi.le⟩,
    ⟨not_not.1 (last ready), keeps T le_rfl⟩, finished⟩, ready, finished⟩

/-- **Lemma 6.7.** At some time `T`, except with probability `13 / t`, the run is successful and no item is heavy. -/
theorem Admissible.success (hC : C.Admissible) (large : 2 ≤ C.t)
    (stable : Stable C.values (1 / (C.t : ℝ) ^ 9) Typical) :
    ∃ T < C.t ^ 7, (C.runs.pr fun w => ¬ (C.Successful Typical T w ∧ C.Over T w)) ≤ 13 / C.t := by
  have one : (1 : ℝ) ≤ C.t := by exact_mod_cast hC.pos
  have pos : (0 : ℝ) < C.t := by linarith
  obtain ⟨T, early, unfinished⟩ := hC.exists_quiet_time
  have spoiled : (C.runs.pr fun w => ∃ i ∈ range (C.t ^ 7), C.Spoiled Typical i w) ≤ 2 / C.t := calc
    _ ≤ _ := Law.pr_exists_mem_le_card_mul _ _ fun i _ => (hC.pr_spoiled_le stable (by positivity) i).trans
      (mul_le_mul_of_nonneg_right (show (C.t : ℝ) + 1 ≤ 2 * C.t by linarith) (by positivity))
    _ = _ := by rw [card_range, Nat.cast_pow]; field_simp
  have scale {x : ℝ} (h : x ≤ C.t) : 4 / (C.t : ℝ) ^ 2 * x ≤ 4 / C.t :=
    (mul_le_mul_of_nonneg_left h (by positivity)).trans_eq (by field_simp)
  have moves : (C.runs.pr fun w => ∃ i ∈ range T, C.step i w = .move ∧ C.Ready i w ∧ C.Collides i w) ≤ 4 / C.t :=
    (Law.pr_exists_mem_le _ _ _).trans <|
      (sum_le_sum fun i _ => hC.pr_collides_le large i (C.rule (C.state i) · = .move)).trans <| by
        rw [← mul_sum]
        exact scale (hC.sum_pr_move_le T)
  have last : (C.runs.pr fun w => C.Ready T w ∧ C.Collides T w) ≤ 4 / C.t := by
    simpa only [true_and] using (hC.pr_collides_le large T fun _ => True).trans (scale ((Law.pr_le_one _ _).trans one))
  have union {E F : Run Item Val A B → Prop} {a b : ℝ} (hE : C.runs.pr E ≤ a) (hF : C.runs.pr F ≤ b) :=
    (C.runs.pr_or_le E F).trans (add_le_add hE hF)
  refine ⟨T, early, (Law.pr_mono _ fun w => ?_).trans
    ((union (union spoiled moves) (union last unfinished)).trans_eq (by ring))⟩
  refine not_imp_comm.1 fun none => ?_
  simp only [not_or, not_exists, not_and, mem_range, ne_eq, not_not] at none
  exact successful_of_no_failure (stable.empty _) (fun i hi => none.1.1 i (by omega)) none.1.2 none.2.1 none.2.2

end OTCombiners.Conversation
