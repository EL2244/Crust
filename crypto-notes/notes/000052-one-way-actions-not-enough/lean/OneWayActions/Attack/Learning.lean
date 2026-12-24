import OneWayActions.Attack.Messages

/-!
# Eve makes the heavy queries

As long as some lookup is likely to reveal an entry that the parties read, Eve makes it. This cannot go on for long, since
the parties read few entries. Any other encoding she can find only by luck. So in the end her view is light.

The rule differs from the paper's. There, an item is heavy if the parties are likely to have used it so far, given Eve's view
and the event `Good`. Here we do not condition on `Good`, we count the lookups of the whole execution, and "likely" is meant
on average over her views. Every step then raises the expected number of the parties' entries that she knows.
-/

noncomputable section
namespace OneWayActions.Attack
open Cryptography Classical

variable {I C : Type}

/-- Eve makes one more lookup. -/
def Spy.extend (eve : Spy I) (next : View I → Lookup I) : Spy I := fun messages =>
  (eve messages).withTrace.bind fun r => .ask (next (messages, r.2)) fun _ => .ret ()

/-- Eve makes at most `K` lookups. -/
def Spy.AtMost (eve : Spy I) (K : ℕ) : Prop := ∀ messages, (eve messages).AtMost K

theorem Spy.AtMost.extend {eve : Spy I} {K : ℕ} (few : eve.AtMost K) (next : View I → Lookup I) :
    (eve.extend next).AtMost (K + 1) :=
  fun messages => (few messages).withTrace.bind fun _ => by simp

namespace Target
variable [Entries I] {T : Target I C} {t n K : ℕ} {eve : Spy I} {next : View I → Lookup I} {x : Execution I C}

theorem asked_extend : (eve.extend next (T.messages t x)).asked x.table.reply =
    (eve (T.messages t x)).asked x.table.reply ++ [next (T.view t eve x)] := by
  simp [Spy.extend, view]

/-- With the lookups of `eve'`, one sees all that one sees with those of `eve`. -/
def Improves (T : Target I C) (t : ℕ) (eve' eve : Spy I) : Prop :=
  ∀ x y, T.view t eve' y = T.view t eve' x → T.view t eve y = T.view t eve x

theorem improves_extend : T.Improves t (eve.extend next) eve := fun x y same => by
  rw [view_eq_iff] at same ⊢
  exact ⟨same.1, fun a mem => same.2 a (by simp [asked_extend, mem])⟩

variable [Finite C] [Nonempty C]

/-- Eve knows the entries that her lookups have hit. -/
theorem known_of_hits {a : Lookup I} {i : I} (mem : a ∈ (eve (T.messages t x)).asked x.table.reply)
    (hits : a.Hits x.table i) : T.Known (T.view t eve) (T.view t eve x) i :=
  ⟨x.table i, fun _ _ same => reply_eq_iff.1 ((view_eq_iff.1 same).2 a mem) i (.inr hits)⟩

/-- Eve's next lookup reveals an entry that the parties read. -/
def Learns (T : Target I C) (t : ℕ) (eve : Spy I) (next : View I → Lookup I) (x : Execution I C) : Prop :=
  ∃ i, (next (T.view t eve x)).Hits x.table i ∧ ¬T.Known (T.view t eve) (T.view t eve x) i ∧ .read i ∈ T.lookups x

/-- The entries that the parties read and Eve knows. -/
def learned (T : Target I C) (t : ℕ) (eve : Spy I) (x : Execution I C) : Finset I :=
  (T.drawn.filter fun i => .read i ∈ T.lookups x).filter (T.Known (T.view t eve) (T.view t eve x))

/-- Their expected number. -/
def progress (T : Target I C) (t : ℕ) (eve : Spy I) : ℝ := T.executions.ex fun x => (T.learned t eve x).card

theorem progress_le (few : T.AtMost n) : T.progress t eve ≤ n :=
  Law.ex_le_const _ fun x => Nat.cast_le.2 ((Finset.card_filter_le _ _).trans ((card_read_le _ _).trans (few x)))

/-- A lookup raises that number by at least the probability that it reveals such an entry. -/
theorem progress_extend : T.progress t eve + T.executions.pr (T.Learns t eve next) ≤ T.progress t (eve.extend next) := by
  rw [progress, Law.pr_eq, ← Law.ex_add]
  refine Law.ex_mono _ fun x => ?_
  have grows : T.learned t eve x ⊆ T.learned t (eve.extend next) x := fun i mem =>
    Finset.mem_filter.2 ((Finset.mem_filter.1 mem).imp_right fun known => known.mono (improves_extend x))
  split_ifs with learns
  · obtain ⟨i, hits, unknown, read⟩ := learns
    have new : i ∈ T.learned t (eve.extend next) x :=
      Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨mem_drawn_of_not_known unknown, read⟩,
        known_of_hits (by simp [asked_extend]) hits⟩
    exact_mod_cast Finset.card_lt_card ⟨grows, fun sub => unknown (Finset.mem_filter.1 (sub new)).2⟩
  · simpa using Finset.card_le_card grows

/-- After at most `n / γ` further lookups, no lookup has a chance above `γ` to reveal an entry that the parties read. -/
theorem exists_nothing_to_learn (few : T.AtMost n) {N : ℕ} {γ : ℝ} (enough : n < N * γ) (cheap : eve.AtMost K) :
    ∃ eve' : Spy I, eve'.AtMost (K + N) ∧ T.Improves t eve' eve ∧ ∀ next, T.executions.pr (T.Learns t eve' next) ≤ γ := by
  by_contra! heavy
  -- Otherwise she could go on for `N` steps, and gain `γ` in each.
  have goOn (k : ℕ) (le : k ≤ N) :
      ∃ eve' : Spy I, eve'.AtMost (K + k) ∧ T.Improves t eve' eve ∧ k * γ ≤ T.progress t eve' := by
    induction k with
    | zero => exact ⟨eve, cheap, fun _ _ => id, le_trans (by simp) (Law.ex_nonneg _ _ fun _ => Nat.cast_nonneg _)⟩
    | succ k ih =>
      obtain ⟨eve', cheap', improves, progress⟩ := ih (k.le_succ.trans le)
      obtain ⟨next, likely⟩ := heavy eve' (fun m => (cheap' m).mono (by omega)) improves
      refine ⟨eve'.extend next, cheap'.extend next, fun x y same => improves x y (improves_extend x y same), ?_⟩
      refine le_trans ?_ progress_extend
      push_cast
      linarith
  obtain ⟨eve', -, -, progress⟩ := goOn N le_rfl
  exact enough.not_ge (progress.trans (progress_le few))

/-- To find an entry that the parties do not read, either they or Eve must have guessed its encoding. -/
theorem Finds.learns_or_lucky (finds : T.Finds (T.view t eve) (next (T.view t eve x)) x) : T.Learns t eve next x ∨
    Lucky T.drawn x.table (T.lookups x ++ (eve.extend next (T.messages t x)).asked x.table.reply) := by
  obtain ⟨i, hits, unknown, touches⟩ := finds
  by_cases read : .read i ∈ T.lookups x
  · exact .inl ⟨i, hits, unknown, read⟩
  refine .inr ⟨i, mem_drawn_of_not_known unknown, ?_⟩
  by_cases reads : next (T.view t eve x) = .read i
  · exact ((touches reads).guesses read).imp_right fun guess => guess.append _
  · have unread : .read i ∉ (eve (T.messages t x)).asked x.table.reply := fun mem => unknown (known_of_hits mem rfl)
    exact Execution.Touches.guesses ⟨_, by simp [asked_extend], hits⟩ (by simp [asked_extend, read, unread, Ne.symm reads])

/-- **Eve can make her view light.** -/
theorem exists_light (le : t ≤ T.protocol.messages) (few : T.AtMost n) {N : ℕ} {γ : ℝ} (enough : n < N * γ)
    (cheap : eve.AtMost K) : ∃ eve' : Spy I, eve'.AtMost (K + N) ∧ T.Improves t eve' eve ∧
      T.IsLight (T.view t eve') (γ + (n + (K + N + 1) : ℕ) * density T.drawn) := by
  obtain ⟨eve', cheap', improves, nothing⟩ := exists_nothing_to_learn (t := t) few enough cheap
  refine ⟨eve', cheap', improves, fun next => ?_⟩
  -- The parties and Eve together are one algorithm.
  let everyone (coins : Party → C) := (T.protocol.play coins).bind fun o => eve'.extend next (o.transcript.take t)
  have asked (x : Execution I C) : (everyone x.coins).asked x.table.reply =
      T.lookups x ++ (eve'.extend next (T.messages t x)).asked x.table.reply := by
    rw [← take_messages le]
    simp [everyone, lookups, messages, QueryProtocol.play]
  have luck := T.pr_lucky_le everyone (n := n + (K + N + 1)) fun x => by
    rw [asked, List.length_append]
    exact Nat.add_le_add (few x) ((cheap'.extend next _).length_le _)
  simp only [asked] at luck
  exact (Law.pr_le_add _ fun _ finds => Finds.learns_or_lucky finds).trans (add_le_add (nothing next) luck)

end Target
end OneWayActions.Attack
