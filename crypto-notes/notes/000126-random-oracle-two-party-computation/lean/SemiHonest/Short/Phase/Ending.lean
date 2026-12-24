import SemiHonest.Short.Phase.Counts

/-!
# How a phase ends

Every step uses up a free point or makes a point public. So if Eve keeps to her quota, she has stopped by the end of the phase
(Lemma 9.5(a)). Unless she gave up, that is because no point is heavy any more, and the phase has succeeded.
-/

noncomputable section
namespace SemiHonest.Short.Phase
open Classical Finset

variable {Z I S : Type} [Fintype Z] [Fintype I] [Fintype S] (ph : Phase Z I S) {τ : Notes Z} {k : ℕ} {γ : ℝ}

theorem stopped_or_busy {answer : Z → Law Bool} {n : ℕ} :
    ∀ τ ∈ (ph.after answer n).support, ph.move τ = .stop ∨ (n : ℝ) ≤ τ.spent + #τ.table.dom := by
  have grows {τ : Notes Z} {z} (c) (new : τ.table z = none) : (#(τ.record z c).table.dom : ℝ) = #τ.table.dom + 1 := by
    rw [Notes.record, Table.dom_set, card_insert_of_notMem (Table.notMem_dom.2 new), Nat.cast_succ]
  induction n with
  | zero => exact fun τ _ => .inr (by rw [Nat.cast_zero]; positivity)
  | succ n ih =>
    intro τ' h
    obtain ⟨τ, reached, step⟩ := Law.mem_support_bind.1 h
    have applies := ph.applies_move τ
    have busy := ih τ reached
    rw [Nat.cast_succ, spent_eq]
    cases e : ph.move τ <;> simp only [e, reduceCtorEq, false_or, spent_eq] at step applies busy
    · obtain rfl : τ' = τ := by simpa [perform] using step
      exact .inl e
    all_goals obtain ⟨c, -, rfl⟩ := Law.mem_support_map.1 step; right
    · rw [freeIn_release applies.2.2.1, grows (τ := τ.ban _) c applies.2.1, Notes.ban]
      linarith
    · rw [freeIn_record applies.2.1.1, ind_pos (mem_univ _), grows c applies.2.1.1.1]
      linarith
    · rw [freeIn_defer applies.2.1.1, ind_pos (mem_univ _), Notes.defer]
      linarith

theorem spent_start_le (reached : τ ∈ ph.lazily.support) : ph.start.spent ≤ τ.spent :=
  card_le_card fun z hz => mem_filter.2 ⟨mem_univ z, mt ((ph.later τ reached).free z) (mem_filter.1 hz).2⟩

/-- Eve has used up more free points than her quota allows. -/
def Overspent (τ : Notes Z) : Prop := ph.start.spent + ph.params.quota < τ.spent

namespace Ready
variable {ph} (h : ph.Ready k γ)
include h

theorem succeeds (long : 2 * (ph.start.spent + ph.params.quota) < ph.params.steps) (reached : τ ∈ ph.lazily.support)
    (steady : ¬ph.Drifted τ) (frugal : ¬ph.Overspent τ) : ph.Succeeds τ := by
  have stopped : ph.move τ = .stop := (ph.stopped_or_busy τ reached).resolve_right fun busy => by
    have : ph.params.steps ≤ τ.spent + #τ.table.dom := by exact_mod_cast busy
    have : #τ.table.dom ≤ τ.spent :=
      card_le_card fun z hz => mem_filter.2 ⟨mem_univ z, fun free => Table.mem_dom.1 hz free.1⟩
    unfold Overspent at frugal
    omega
  have idle := Or.resolve_left (stopped ▸ ph.applies_move τ : ph.Applies τ .stop) steady
  refine ⟨fun z => ?_, fun y => sub_le_iff_le_add'.1 (not_lt.1 fun lt => steady ⟨.inl y, lt⟩), not_lt.1 frugal⟩
  by_cases new : τ.table z = none
  · split_ifs with group
    · have free : τ.Free z := ⟨new, group⟩
      simp only [free.covers_iff_mem]
      exact not_lt.1 fun lt => (idle z).2 ⟨free, lt⟩
    · exact not_lt.1 fun lt => (idle z).1 ⟨new, group, lt⟩
  · refine (sum_eq_zero fun u _ => ite_eq_right fun covers => new covers.1).trans_le ?_
    rw [h.suit.r_eq]
    positivity [h.suit.q_pos]

/-- By Markov's inequality, Eve rarely exceeds her quota. -/
theorem overspent_rare :
    (ph.lazily.ex fun τ => ph.sender.total τ.table * ind (ph.Overspent τ)) ≤ γ / 100 * ph.sender.total ph.start.table := by
  have := h.suit.q_pos
  have markov : ph.params.q * ph.params.quota * (ph.lazily.ex fun τ => ph.sender.total τ.table * ind (ph.Overspent τ)) ≤
      k * ph.sender.total ph.start.table := by
    rw [← Law.ex_const_mul]
    refine (Law.ex_mono_support _ fun τ reached => ?_).trans h.ex_spent_le
    have : ph.params.quota * ind (ph.Overspent τ) + ph.start.spent ≤ τ.spent := by
      by_cases overspent : ph.Overspent τ
      · rw [ind_pos overspent, mul_one, add_comm]; exact_mod_cast le_of_lt overspent
      · rw [ind_neg overspent, mul_zero, zero_add]; exact_mod_cast ph.spent_start_le reached
    linear_combination ph.sender.total τ.table * ph.params.q * this
  have large := h.suit.quota_large
  have pos : 0 < ph.params.q * ph.params.quota := not_le.1 fun le => by
    linarith [mul_le_mul_of_nonneg_left le h.γ_pos.le, h.one_le]
  refine le_of_mul_le_mul_left ?_ pos
  linear_combination markov + ph.sender.total ph.start.table / 100 * large

end Ready
end SemiHonest.Short.Phase
