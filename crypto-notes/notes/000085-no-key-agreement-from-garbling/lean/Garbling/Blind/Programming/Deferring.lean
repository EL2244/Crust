import Garbling.Blind.Programming.Poised
import Garbling.Blind.Programming.Reserving
import Garbling.Blind.Ties
import Garbling.Blind.Values

/-!
# Deferring the heavy queries (P1)

A decoupling step leaves some evaluations too heavy for the next one. Such a query is deferred unless the parties are
likely to make it, and each view reserves the deferred queries that it predicts. The other heavy queries are so few that
the views that hold them can be aborted.

Unlike the paper, we let a view also reserve the deferred queries that it already holds. A party then holds a
deferred query only if it has reserved it, and one quantity `Γ` accounts for those that both parties hold.
-/

noncomputable section
namespace Garbling.Blind.State
open Cryptography Classical

variable {σ : Setting} {S : State σ} {W : Finset GarbledPair} {w : View σ} {i k : ℕ} {p : Party} {q : Query}

section
variable (S)

/-- The set `V'` of heavy queries that the remaining rounds make with probability below `θ = n ^ (-212)`. -/
def unlikely : Finset Query := (S.heavy σ.ε₄).filter (S.chance · < σ.inv 212)

/-- The other heavy queries, `V \ V'`. -/
def likely : Finset Query := (S.heavy σ.ε₄).filter (¬S.chance · < σ.inv 212)

/-- The view holds or predicts the query, and so reserves it if it is deferred. -/
def Reserves (p : Party) (w : View σ) (q : Query) : Prop := S.board.Holds w q ∨ 1 / σ.d ≤ S.predicts p w q

/-- The board after (P1). -/
def deferBoard : Board σ := { S.board with deferred := S.board.deferred ∪ S.unlikely }

/-- A view after (P1). -/
def deferView (p : Party) (w : View σ) : View σ :=
  if ∃ q ∈ S.likely, S.board.Holds w q then w.abort
  else { w with reserved := w.reserved ∪ S.unlikely.filter (S.Reserves p w) }

/-- The state after (P1). -/
def defer : State σ := ⟨S.deferBoard, fun p => (S.law p).map (S.deferView p)⟩

/-- The remaining rounds will make a newly deferred query that neither party predicts. -/
def Unforeseen (v : Party → View σ) (H : Table) : Prop :=
  ∃ q ∈ S.unlikely, q ∈ S.board.future v H ∧ ∀ p, S.predicts p (v p) q < 1 / σ.d

end

/-! ## Deferring keeps track of the real execution -/

theorem Proper.tracks_defer (proper : S.Proper) {v : Party → View σ} (possible : v ∈ S.views.support) {H : Table}
    {ω : Reality σ} (h : Tracks S.board v H ω) (spared : ¬∃ p, ∃ q ∈ S.likely, S.board.Holds (v p) q)
    (foreseen : ¬S.Unforeseen v H) : Tracks S.deferBoard (fun p => S.deferView p (v p)) H ω := by
  have kept p : S.deferView p (v p) =
      { v p with reserved := (v p).reserved ∪ S.unlikely.filter (S.Reserves p (v p)) } :=
    ite_eq_right fun spoilt => spared ⟨p, spoilt⟩
  simp only [kept]
  refine ⟨h.alive, h.outcome, h.agrees, h.listed, h.fresh, h.published, fun p q deferred held => ?_,
    fun q asked deferred secret => ?_, h.harmless, h.collisionFree⟩
  · by_contra unreserved
    have old : S.board.Holds (v p) q := ⟨held.1, held.2.imp_right (Or.imp_right (absurd · unreserved))⟩
    exact unreserved (Finset.mem_union.2 ((Finset.mem_union.1 deferred).imp (h.reserves p q · old)
      fun new => Finset.mem_filter.2 ⟨new, .inl old⟩))
  · rcases Finset.mem_union.1 deferred with old | new
    · exact (h.foreseen q asked old secret).imp fun _ => Finset.mem_union_left _
    · by_contra nobody
      exact foreseen ⟨q, new, h.mem_future proper.board (proper.allows possible) asked, fun p => not_le.1 fun le =>
        nobody ⟨p, Finset.mem_union_right _ (Finset.mem_filter.2 ⟨new, .inr le⟩)⟩⟩

/-- There are at most `n / θ` likely queries, and each has weight at most `ρ`, so a view is seldom aborted. -/
theorem pr_holds_likely_le (proper : S.board.Proper) (t : σ.Tuned) (light : S.Light p σ.ρ) :
    ((S.law p).pr fun w => ∃ q ∈ S.likely, S.board.Holds w q) ≤ σ.inv 130 := by
  refine (Law.pr_exists_mem_le _ _ _).trans
    ((Finset.sum_le_sum (g := fun q => S.chance q * σ.inv 131) fun q mem => ?_).trans ?_)
  · obtain ⟨heavy, likely⟩ := Finset.mem_filter.1 mem
    calc _ ≤ σ.inv 212 * σ.inv 131 := (light q (Finset.mem_filter.1 heavy).2.1).trans (σ.inv_mul_inv 212 131 343).ge
      _ ≤ _ := mul_le_mul_of_nonneg_right (not_lt.1 likely) (t.inv_pos _).le
  · rw [← Finset.sum_mul, ← t.n_mul_inv 131 130]
    exact mul_le_mul_of_nonneg_right (S.sum_chance_le proper _) (t.inv_pos _).le

/-- **Lemma A.23,** in terms of `Ψ`. -/
theorem pr_unforeseen_le (t : σ.Tuned) :
    (S.views.ex fun v => σ.table.pr (S.Unforeseen v)) ≤ 5 / σ.d ^ 2 * S.Ψ σ.d σ.ε₄ := by
  have threshold : σ.inv 212 ≤ 1 / (σ.d : ℝ) ^ 2 :=
    (t.inv_le 212 200).trans (by rw [Setting.d, Nat.cast_pow, ← pow_mul, Setting.inv])
  refine ((S.views.prod σ.table).pr_exists_mem_le S.unlikely fun q vH =>
    q ∈ S.board.future vH.1 vH.2 ∧ ∀ p, S.predicts p (vH.1 p) q < 1 / σ.d).trans ?_
  refine (Finset.sum_le_sum fun q mem =>
    S.pr_unpredicted_le t.d_pos ((Finset.mem_filter.1 mem).2.le.trans threshold)).trans ?_
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    fun _ _ _ => Law.ex_nonneg _ _ Board.ψ_nonneg) (by positivity)

/-- Eve loses track only if a view is aborted or a deferred query goes unforeseen. -/
theorem leads_defer (proper : S.Proper) (t : σ.Tuned) (light : ∀ p, S.Light p σ.ρ) :
    Leads S (.pure S.defer) 0 (2 * σ.inv 130 + 5 / σ.d ^ 2 * S.Ψ σ.d σ.ε₄) := by
  refine leads_map (fun v H => (∃ p, ∃ q ∈ S.likely, S.board.Holds (v p) q) ∨ S.Unforeseen v H)
    (fun v possible H ω h good => proper.tracks_defer possible h (not_or.1 good).1 (not_or.1 good).2) ?_
  refine ((S.views.prod σ.table).pr_or_le (fun vH => ∃ p, ∃ q ∈ S.likely, S.board.Holds (vH.1 p) q)
    fun vH => S.Unforeseen vH.1 vH.2).trans (add_le_add ?_ (pr_unforeseen_le t))
  refine (Law.pr_exists_le _ _).trans
    (sum_both_le fun p => Eq.trans_le ?_ (pr_holds_likely_le proper.board t (light p)))
  exact (Law.ex_congr _ fun _ => Law.ex_const _ _).trans
    (Law.pr_pi_apply S.law p fun w => ∃ q ∈ S.likely, S.board.Holds w q)

/-! ## The views after deferring -/

theorem Proper.light_or_likely (h : S.Proper) (free : q ∉ S.deferBoard.deferred) :
    (∀ p, S.weight p q ≤ σ.ε₄) ∨ q ∈ S.likely := by
  obtain ⟨free, out⟩ := not_or.1 (mt Finset.mem_union.2 free)
  refine or_iff_not_imp_left.2 fun heavy => ?_
  obtain ⟨p, heavy⟩ : ∃ p, σ.ε₄ < S.weight p q := by simpa using heavy
  have nonneg : 0 ≤ σ.ε₄ := one_div_nonneg.2 (pow_nonneg (Nat.cast_nonneg _) _)
  have mem : q ∈ S.heavy σ.ε₄ :=
    Finset.mem_filter.2 ⟨mem_queriesUpTo.2 (h.of_weight_pos (nonneg.trans_lt heavy)).2, free, p, heavy⟩
  exact Finset.mem_filter.2 ⟨mem, fun lt => out (Finset.mem_filter.2 ⟨mem, lt⟩)⟩

/-- What a view still holds, outside the deferred queries, it held before, and was not heavy. -/
theorem Proper.lightlyHeld_of_defer (h : S.Proper) (held : S.deferBoard.Holds (S.deferView p w) q)
    (free : q ∉ S.deferBoard.deferred) : S.lightlyHeld σ.ε₄ w q := by
  unfold deferView at held; split_ifs at held with spoilt
  · simp at held
  have old : S.board.Holds w q := ⟨held.1, held.2.imp_right (Or.imp_right fun res =>
    (Finset.mem_union.1 res).resolve_right fun new => free (Finset.mem_union_right _ (Finset.mem_filter.1 new).1))⟩
  exact ⟨old, mt (Finset.mem_union_left _) free, (h.light_or_likely free).resolve_right fun mem => spoilt ⟨q, mem, old⟩⟩

theorem Proper.weight_defer_le (h : S.Proper) (free : q ∉ S.deferBoard.deferred) :
    S.defer.weight p q ≤ S.weight p q := (S.law p).pr_mono fun _ held => (h.lightlyHeld_of_defer held free).1

/-- Every heavy query is now deferred or has weight zero. -/
theorem Proper.light_defer (h : S.Proper) (t : σ.Tuned) (p : Party) : S.defer.Light p σ.ε₄ := by
  intro q free
  by_cases light : S.weight p q ≤ σ.ε₄
  · exact (h.weight_defer_le free).trans light
  · exact ((S.law p).pr_eq_zero fun _ held => light ((h.lightlyHeld_of_defer held free).2.2 p)).le.trans
      (t.inv_pos _).le

theorem allows_deferView (t : σ.Tuned) (allowed : S.board.Allows w) : S.deferBoard.Allows (S.deferView p w) := by
  unfold deferView; split_ifs
  · exact Board.allows_abort
  refine ⟨fun dead => ⟨(allowed.dead dead).1, ?_⟩, allowed.short, allowed.large, allowed.size_le,
    Finset.union_subset_union allowed.reserved_subset (Finset.filter_subset _ _)⟩
  have gone : ¬w.alive := dead
  have silent q : S.predicts p w q = 0 := by cases p <;> simp [predicts, Board.hit_dead, gone]
  simp [Reserves, silent, Board.Holds, Board.Owns, allowed.dead dead, t.d_pos.ne']

theorem slackAfter_defer_le : S.defer.slackAfter W ≤ S.slackAfter W :=
  Finset.sum_le_sum fun p _ => (S.law p).ex_mono fun w => Nat.cast_le.2 <| by
    unfold deferView; split_ifs
    exacts [by simp [Board.slackAfter_abort], le_rfl]

/-- Reservations do not affect the continuation, and an abort empties it. -/
theorem hit_defer_le (a b : View σ) (X : Query → Prop) :
    S.deferBoard.hit (S.deferView .alice a) (S.deferView .bob b) X ≤ S.board.hit a b X := by
  simp only [deferView]
  split_ifs
  iterate 3 exact (Board.hit_dead (by simp [View.abort])).le.trans Board.hit_nonneg
  refine Board.hit_mono fun H => Board.future_subset fun new => ⟨⟨fun p => ?_, fun p p' => ?_, fun p p' => ?_⟩, ?_⟩
  · cases p; exacts [new.alive .alice, new.alive .bob]
  · have := new.agree p p'; cases p <;> cases p' <;> exact this
  · have := new.unique p p'; cases p <;> cases p' <;> exact this
  · exact (congrArg (World.touched σ.F _ <| σ.C.rest _ _ ·) (funext fun p => by cases p <;> rfl)).subset

/-- Deferring does not raise the potential. -/
theorem Proper.Φ_defer_le (h : S.Proper) (board : S.deferBoard.Proper) : S.defer.Φ σ.d σ.ε₄ ≤ S.Φ σ.d σ.ε₄ := by
  refine (ex_Φ_update_le (S := S) (η := 0) (η' := 0) (.pure ()) (fun _ => S.deferBoard)
    (fun _ p w => .pure (S.deferView p w)) le_rfl (fun _ => board)
    (fun a _ b _ X => (hit_defer_le a b X).trans (add_zero _).ge)
    fun _ p q => Law.ex_le_const _ fun w => ?_).trans (by simp)
  rw [Law.pr_pure, ite_eq_right]
  exact fun new => new.2 (h.lightlyHeld_of_defer new.1.1 new.1.2.1)

/-! ## Queries that both parties reserve -/

/-- The probability that a party reserves a query, by Markov's inequality. -/
theorem pr_reserves_le (t : σ.Tuned) (p : Party) (q : Query) :
    (S.law p).pr (S.Reserves p · q) ≤ S.weight p q + σ.d * S.chance q := by
  have pos : (0 : ℝ) < σ.d := Nat.cast_pos.2 t.d_pos
  refine (Law.pr_or_le _ _ _).trans
    (add_le_add le_rfl ((Law.pr_ge_le _ (S.predicts_nonneg p · q) (one_div_pos.2 pos)).trans ?_))
  rw [ex_predicts, div_div_eq_mul_div, div_one, mul_comm]

/-- A newly deferred query is reserved with probability at most `2 d θ` (Lemma A.10(d)). -/
theorem pr_reserves_unlikely_le (t : σ.Tuned) (light : S.Light p σ.ρ) (mem : q ∈ S.unlikely) :
    (S.law p).pr (S.Reserves p · q) ≤ 2 * σ.inv 112 := by
  obtain ⟨heavy, unlikely⟩ := Finset.mem_filter.1 mem
  rw [two_mul]
  exact (pr_reserves_le t p q).trans (add_le_add ((light q (Finset.mem_filter.1 heavy).2.1).trans (t.inv_le 343 112))
    ((mul_le_mul_of_nonneg_left unlikely.le (Nat.cast_nonneg _)).trans (t.card_mul_inv (a := 100) le_rfl 212 112)))

/-- The parties make their reservations independently. -/
theorem Γ_defer_le : S.defer.Γ ≤ S.Γ + ∑ q ∈ S.unlikely, ∏ p, (S.law p).pr (S.Reserves p · q) := by
  simp only [Γ, views, defer, Law.pi_map, Law.pr_map, ← Law.pr_pi_forall]
  refine (Law.pr_le_add _ fun v ⟨q, secret, all⟩ => ?_).trans (add_le_add le_rfl (Law.pr_exists_mem_le _ _ _))
  have each p : q ∈ (v p).reserved ∨ q ∈ S.unlikely ∧ S.Reserves p (v p) q := by
    have := all p
    unfold deferView at this; split_ifs at this <;> simpa [View.abort] using this
  by_cases new : q ∈ S.unlikely
  · exact .inr ⟨q, new, fun p => (each p).elim (fun res => .inl ⟨secret, .inr (.inr res)⟩) And.right⟩
  · exact .inl ⟨q, secret, fun p => (each p).resolve_right (new ·.1)⟩

/-! ## Deferring after a decoupling step -/

namespace Decoupled
variable (h : S.Decoupled W σ.ε₁ σ.ε₂) (ready : S.Ready i k σ.ρ) (t : σ.Tuned)
include h t

/-- Only evaluations of `W` are heavy enough to be deferred. -/
theorem unlikely_subset : S.unlikely ⊆ W.image .eval := fun q mem => by_contra fun out => by
  obtain ⟨free, p, heavy⟩ := (Finset.mem_filter.1 (Finset.mem_filter.1 mem).1).2
  refine not_le.2 heavy ?_
  cases q with
  | eval e => exact (h.rest p e (mt (Finset.mem_image_of_mem _) out) free).trans (t.inv_le 388 363)
  | _ => exact (h.plain p _ free (Board.plain_of_isPlain (by simp))).trans (t.inv_le 794 363)

include ready

theorem proper_deferBoard : S.deferBoard.Proper :=
  { ready.proper.board with
    deferred_eval := fun q mem => (Finset.mem_union.1 mem).elim (ready.proper.board.deferred_eval q) fun new => by
      obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 (h.unlikely_subset t new)
      exact ⟨by simp, (h.fresh e he).2.2⟩ }

/-- After deferring, the state is poised for programming `W`. -/
theorem poised (few : W.card ≤ σ.n ^ 390) : S.defer.Poised W i (k + σ.n ^ 390) where
  proper := ⟨h.proper_deferBoard ready t, fun p _ mem => by
    obtain ⟨w, hw, rfl⟩ := Law.mem_support_map.1 mem
    exact allows_deferView t (ready.proper.views p w hw)⟩
  round := ready.round
  prog := (Finset.card_union_le _ _).trans (Nat.add_le_add ready.prog few)
  card := few
  ready := h.fresh
  settled q mem := by
    rcases Finset.mem_union.1 mem with old | new
    · exact ready.settled.program h.fresh q old
    · obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 (h.unlikely_subset t new)
      exact .inl (Board.plain_eval.2 (Finset.mem_union_right _ he))
  once p _ mem twice := by
    obtain ⟨w, hw, rfl⟩ := Law.mem_support_map.1 mem
    unfold deferView at twice; split_ifs at twice
    exacts [by simp [Board.RunsTwice] at twice, h.once p w hw twice]
  plain p q plain := (ready.proper.weight_defer_le ((h.proper_deferBoard ready t).not_deferred plain)).trans
    (h.plain p q (ready.proper.board.not_deferred plain) (Board.plain_of_isPlain plain))
  rest p e out free := (ready.proper.weight_defer_le free).trans (h.rest p e out (mt (Finset.mem_union_left _) free))
  light := ready.proper.light_defer t
  listed p e mem := by
    refine le_trans ((S.law p).pr_mono fun w listed => ⟨(h.fresh e mem).2.1, .inl ?_⟩)
      (ready.light p (.eval e) (ready.settled.not_deferred h.fresh mem))
    unfold deferView at listed; split_ifs at listed
    exacts [by simp [View.abort] at listed, listed]

/-- On average a party reserves at most `2 n d` queries: it holds at most `n`, and predicts `n d`. -/
theorem sum_pr_reserves_le (p : Party) : ∑ q ∈ S.unlikely, (S.law p).pr (S.Reserves p · q) ≤ 2 * (σ.n * σ.d) := by
  have held : ∑ q ∈ S.unlikely, S.weight p q ≤ σ.n := by
    refine (Finset.sum_le_sum_of_subset_of_nonneg (h.unlikely_subset t) fun _ _ _ => S.weight_nonneg _ _).trans ?_
    simp only [Finset.sum_image fun _ _ _ _ => Query.eval.inj, weight, ← Law.ex_card_filter]
    exact Law.ex_le_const_support _ fun w mem => Nat.cast_le.2
      ((ready.proper.views _ w mem).card_held_le (h.once _ w mem) fun _ => ready.settled.not_deferred h.fresh)
  refine (Finset.sum_le_sum fun q _ => pr_reserves_le t p q).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  linarith [mul_le_mul_of_nonneg_left (S.sum_chance_le ready.proper.board S.unlikely) (Nat.cast_nonneg σ.d),
    le_mul_of_one_le_right (Nat.cast_nonneg σ.n) (show (1 : ℝ) ≤ σ.d by exact_mod_cast t.d_pos)]

/-- The parties seldom reserve the same query (first paragraph of the proof of Lemma A.11). -/
theorem Γ_defer : S.defer.Γ ≤ S.Γ + σ.inv 10 := by
  refine Γ_defer_le.trans (add_le_add le_rfl ?_)
  calc _ ≤ ∑ q ∈ S.unlikely, (S.law .alice).pr (S.Reserves .alice · q) * (2 * σ.inv 112) :=
        Finset.sum_le_sum fun q mem => (Finset.prod_pair (a := Party.alice) (b := .bob) (by simp)).le.trans
          (mul_le_mul_of_nonneg_left (pr_reserves_unlikely_le t (ready.light .bob) mem) (Law.pr_nonneg _ _))
    _ ≤ 2 * (σ.n * σ.d) * (2 * σ.inv 112) := by
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (h.sum_pr_reserves_le ready t .alice) (by linarith [t.inv_pos 112])
    _ = 4 * (σ.n * (σ.d * σ.inv 112)) := by ring
    _ ≤ _ := by
      rw [Setting.d, Nat.cast_pow, t.pow_mul_inv 100 112 12, t.n_mul_inv 12 11]
      linarith [t.inv_small 11 10, t.inv_pos 10]

/-- **(P1).** If Eve wins from poised states, then she wins from the end of a decoupling step. She pays `5 Ψ / d²` for
the risk that the parties will make a deferred query that neither has reserved. -/
theorem wins_defer (few : W.card ≤ σ.n ^ 390) {b : ℕ} {base a c : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c)
    (done : ∀ S' : State σ, S'.Poised W i (k + σ.n ^ 390) → Wins S' b (base + S'.loss a c W)) :
    Wins S b (base + (2 * σ.inv 6 + 5 / σ.d ^ 2 * S.Ψ σ.d σ.ε₄) + S.loss a c W) := by
  refine ((leads_defer ready.proper t ready.light).wins (done _ (h.poised ready t few))).mono (Nat.zero_add _).le ?_
  have potential := mul_le_mul_of_nonneg_left (ready.proper.Φ_defer_le (h.proper_deferBoard ready t)) ha
  have common := t.div_ε₅_le (h.Γ_defer ready t) 6
  have slack := mul_le_mul_of_nonneg_left (slackAfter_defer_le (S := S) (W := W)) hc
  simp only [loss]
  linarith [t.inv_small 130 6, t.inv_pos 6]

end Decoupled
end Garbling.Blind.State
