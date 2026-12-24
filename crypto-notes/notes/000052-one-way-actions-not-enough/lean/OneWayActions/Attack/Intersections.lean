import OneWayActions.Attack.Exchange

/-!
# Eve misses no intersection query, and so she finds the key

These are the steps "`Good` persists" and "Output" in the proof of Lemma 5.4. Both are applications of the exchange lemma.
-/

noncomputable section
namespace OneWayActions.Attack
open Cryptography Classical

variable {I C V α : Type}

/-- Two runs of an algorithm go together until they reach a query that is answered differently. -/
theorem exists_asked_of_agree {Q R : Type} {O O' : Q → R} {bad : Q → Prop} (A : QueryAlg Q R α)
    (agree : ∀ q ∈ A.asked O, ¬bad q → O' q = O q) (asks : ∃ q ∈ A.asked O, bad q) : ∃ q ∈ A.asked O', bad q := by
  induction A with
  | ret a => exact asks
  | ask q next ih =>
    simp only [QueryAlg.asked_ask, List.mem_cons, exists_eq_or_imp, forall_eq_or_imp] at agree asks ⊢
    refine or_iff_not_imp_left.2 fun fine => ?_
    rw [agree.1 fine]
    exact ih _ agree.2 (asks.resolve_left fine)

variable [Entries I] {T : Target I C}

/-- What the party `p` does next: it runs an algorithm that depends on its coins and on what is public. -/
structure Stage.Move (S : Stage T V) (p : Party) where
  algorithm : V → C → TableAlg I Bool
  asked_subset : ∀ x, (algorithm (S.view x) (x.coins p)).asked x.table.reply ⊆ T.lookups x

namespace Stage
variable {S : Stage T V} {p : Party} (move : S.Move p)

/-- The lookups of the move. -/
def Move.asked (x : Execution I C) : List (Lookup I) := (move.algorithm (S.view x) (x.coins p)).asked x.table.reply

/-- The stage after the move, before anything new is published. -/
def Move.after : Stage T V where
  view := S.view
  asked q x := S.asked q x ++ if q = p then move.asked x else []
  asked_subset q x := List.append_subset.2 ⟨S.asked_subset q x, by
    split_ifs
    exacts [move.asked_subset x, List.nil_subset _]⟩
  asked_eq {q x y} same replays := by
    rw [S.asked_eq same (replays.mono (List.subset_append_left _ _))]
    split_ifs with mover
    · subst mover
      rw [Move.asked, Move.asked, same, replays.coins,
        QueryAlg.asked_congr fun a mem => replays.reply a (List.mem_append_right _ (by rwa [ite_eq_left rfl]))]
    · rfl
  view_eq same mixture first second := S.view_eq same mixture (first.mono (List.subset_append_left _ _))
    (second.mono (List.subset_append_left _ _))

variable [Finite C] [Nonempty C]

/-- The move contains the first intersection query that Eve misses. -/
def Move.FirstMiss (x : Execution I C) : Prop := S.Good x ∧ ∃ a ∈ move.asked x, S.Missed p x a

/-- `Good` can fail only through a first miss, since an intersection is symmetric in the two parties. -/
theorem Move.good_after {x : Execution I C} (good : S.Good x) (noMiss : ¬move.FirstMiss x) : move.after.Good x := by
  have mover (a : Lookup I) (mem : a ∈ move.after.asked p x) : ¬S.Missed p x a := by
    rcases (by simpa [Move.after] using mem : a ∈ S.asked p x ∨ a ∈ move.asked x) with old | new
    · exact good p a old
    · exact fun missed => noMiss ⟨good, a, new, missed⟩
  have idle : move.after.asked (!p) x = S.asked (!p) x := by simp [Move.after]
  rintro q a mem ⟨i, hits, ⟨b, mem', hits'⟩, unknown⟩
  obtain rfl | rfl : q = p ∨ q = !p := by cases p <;> cases q <;> simp
  · exact mover a mem ⟨i, hits, ⟨b, idle ▸ mem', hits'⟩, unknown⟩
  · rw [Bool.not_not] at mem'
    exact mover b mem' ⟨i, hits', ⟨a, idle ▸ mem, hits⟩, unknown⟩

/-- After the exchange, the mover still makes the query that Eve missed, but the entry now belongs to the other execution. -/
theorem Move.clash_of_firstMiss {x x' : Execution I C} (apart : S.Apart x x') (miss : move.FirstMiss x)
    (good' : S.Good x') : T.Clash S.view (S.graft p x x') (S.graft p x' x) := by
  obtain ⟨a, mem, i, hits, touches, unknown⟩ : ∃ a ∈ move.asked (S.graft p x x'), S.Missed p x a := by
    rw [Move.asked, apart.view_graft miss.1, (apart.graft_replays_left miss.1).coins]
    exact exists_asked_of_agree _ (fun a mem => apart.reply_graft (move.asked_subset x mem)) miss.2
  replace mem := move.asked_subset _ mem
  refine ⟨i, by rwa [apart.symm.view_graft good', apart.view], ?_⟩
  cases a with
  | read j => exact .inl ⟨⟨_, mem, hits⟩, S.touches_lookups ((apart.symm.touches_graft good' i).2 touches)⟩
  | invert y =>
    have moved : (S.graft p x' x).table i = y := (ite_eq_left (.inr touches)).trans hits.2
    exact .inr ⟨hits.1, moved ▸ mem⟩

/-- If a first miss were likely, it would often happen to both twins, and the exchanged pair would often clash. -/
theorem Move.sq_pr_firstMiss_le : T.executions.pr move.FirstMiss ^ 2 ≤ 3 * T.clashRate S.view :=
  calc T.executions.pr move.FirstMiss ^ 2
      ≤ (twins T.executions S.view).pr fun x => move.FirstMiss x.1 ∧ move.FirstMiss x.2 := sq_pr_le_pr_twins _ _ _
    _ ≤ 2 * T.clashRate S.view + T.clashRate S.view := by
        refine le_trans (Law.pr_le_add _ ?_) (add_le_add S.pr_not_apart_le (S.pr_exchange_le p (T.Clash S.view)))
        exact fun x ⟨miss, miss'⟩ => not_or_of_imp fun apart =>
          ⟨⟨apart, miss.1, miss'.1⟩, move.clash_of_firstMiss apart miss miss'.1⟩
    _ = 3 * T.clashRate S.view := by ring

/-- **`Good` persists.** -/
theorem Move.pr_not_good_le {δ : ℝ} (nonneg : 0 ≤ δ) (rare : 3 * T.clashRate S.view ≤ δ ^ 2) :
    T.executions.pr (¬move.after.Good ·) ≤ T.executions.pr (¬S.Good ·) + δ := by
  have miss : T.executions.pr move.FirstMiss ≤ δ := le_of_sq_le_sq (move.sq_pr_firstMiss_le.trans rare) nonneg
  refine le_trans (Law.pr_le_add _ fun x bad => ?_) (add_le_add le_rfl miss)
  exact not_or_of_imp fun good => not_not.1 fun noMiss => bad (move.good_after good noMiss)

/-- The conditions of the exchange lemma usually hold. -/
theorem pr_not_exchangeable_le (S : Stage T V) :
    ((twins T.executions S.view).pr fun x => ¬(S.Apart x.1 x.2 ∧ S.Good x.1 ∧ S.Good x.2)) ≤
      2 * (T.clashRate S.view + T.executions.pr (¬S.Good ·)) := by
  simp only [not_and_or]
  refine (Law.pr_or_le _ _ _).trans ((add_le_add S.pr_not_apart_le (Law.pr_or_le _ _ _)).trans_eq ?_)
  rw [pr_twins_fst _ _ (¬S.Good ·), pr_twins_snd _ _ (¬S.Good ·)]
  ring

/-- **The output.** Eve takes Alice's key from a twin. By the exchange lemma, that agrees with the real Bob's key about as
often as the real Alice's does. -/
theorem exists_guess (S : Stage T V) (key : Party → Execution I C → Bool)
    (determined : ∀ {p x y}, S.view y = S.view x → y.Replays x p (S.asked p x) → key p y = key p x) :
    ∃ guess : V → Bool, (T.executions.pr fun x => guess (S.view x) ≠ key bob x) ≤
      (T.executions.pr fun x => key alice x ≠ key bob x) + 2 * (T.clashRate S.view + T.executions.pr (¬S.Good ·)) := by
  obtain ⟨twin, best⟩ := exists_pr_le_pr_twins T.executions S.view fun x x' => key alice x ≠ key bob x'
  refine ⟨fun v => key alice (twin v), best.trans ?_⟩
  -- After the exchange, the Alice of one twin and the Bob of the other are in one execution.
  have together {x x' : Execution I C} (apart : S.Apart x x') (good : S.Good x) (differ : key alice x ≠ key bob x') :
      key alice (S.graft alice x x') ≠ key bob (S.graft alice x x') := by
    have view := apart.view_graft (p := alice) good
    rwa [determined view (apart.graft_replays_left good),
      determined (p := bob) (view.trans apart.view.symm) (apart.graft_replays_right (p := alice))]
  rw [← pr_twins_fst T.executions S.view fun x => key alice x ≠ key bob x]
  refine le_trans (Law.pr_le_add _ fun x differ => ?_)
    (add_le_add (S.pr_exchange_le alice fun y _ => key alice y ≠ key bob y) S.pr_not_exchangeable_le)
  exact or_not_of_imp fun fine => ⟨fine, together fine.1 fine.2.1 differ⟩

end Stage
end OneWayActions.Attack
