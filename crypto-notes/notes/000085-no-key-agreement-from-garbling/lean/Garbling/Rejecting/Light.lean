import Garbling.Rejecting.Product

/-!
# Eve stays ahead

Whenever a party takes a turn, ordinary or postponed, the views are nearly independent and each of its queries is
unlikely to be held by the other party. For a postponed turn this is because the shortest heavy evaluation is examined
first (Section 3.3).
-/

noncomputable section
namespace Garbling.Rejecting
open Cryptography Classical

variable {σ : Setting} {S : State σ} {B : Board σ} {w : View σ} {p : Party} {q : Query} {e : GarbledPair}

/-- A list that is worth little holds few hashes and garblings. -/
theorem exists_held (pub : Pub) (K : Known) :
    ∃ s : Finset Query, 4 * s.card ≤ (K.map pub.worth).sum ∧ ∀ q, pub.HoldsPlain K q → q ∈ s := by
  induction K with
  | nil => exact ⟨∅, by simp, fun q ⟨_, _, _, h⟩ => nomatch h⟩
  | cons x K ih =>
    obtain ⟨s, card, covers⟩ := ih
    refine ⟨if pub x.1 = none then insert x.1 s else s, ?_, fun q ⟨plain, unpublished, r, mem⟩ => ?_⟩
    · rw [List.map_cons, List.sum_cons]
      split_ifs with h
      · have : x.1.length ≤ pub.worth x := Board.length_le_worth h
        have := x.1.four_le_length
        have := Finset.card_insert_le x.1 s
        omega
      · omega
    · rcases List.mem_cons.1 mem with rfl | mem
      · simp [unpublished]
      · split_ifs <;> simp [covers q ⟨plain, unpublished, r, mem⟩]

namespace State

theorem Sound.credit_le (sound : S.Sound) (h : w ∈ (S.law p).support) : S.board.credit w ≤ 2 * σ.n := by
  obtain ⟨s, hs, rfl⟩ := Law.mem_support_map.1 h
  exact sound.credit p s ((Law.mem_support_cond (sound.possible p)).1 hs).2.1

/-- Eve's queries are short, because some view holds them. -/
theorem Sound.learn_short (sound : S.Sound) (h : S.Allows (.learn p q)) : q.length ≤ 2 * σ.n := by
  obtain ⟨w, hw, -, unpublished, r, mem⟩ := exists_holds_of_heavy h
  exact (Board.length_le_credit mem unpublished).trans (sound.credit_le hw)

theorem Sound.examine_short (sound : S.Sound) (h : S.Allows (.examine p e)) : (Query.eval e).length ≤ 2 * σ.n := by
  obtain ⟨w, hw, -, -, z, unpublished, r, mem, matched⟩ := Law.pr_pos_iff.1 (σ.ε_pos.trans_le h.2.1)
  exact matched.length_eq ▸ (Board.length_le_credit mem unpublished).trans (sound.credit_le hw)

/-- Disjoint views have positive probability. -/
def Viable (S : State σ) : Prop := ∀ p, 0 < jointly S.HoldsPlain S.law p fun _ => True

theorem mean_eq_zero (h : ¬S.Viable) (p : Party) (φ : View σ → View σ → Table → ℝ) : S.mean p φ = 0 := by
  refine (Law.ex_congr_support _ fun s hs => ?_).trans (Law.ex_const _ 0)
  refine (Law.ex_congr_support _ fun b hb => ite_eq_right fun apart => h fun p' => ?_).trans (Law.ex_const _ 0)
  rw [jointly_true p, ← Law.ex_const (S.law p) 0]
  exact Law.ex_lt_ex _ (fun a _ => by simp [Law.pr_nonneg])
    ⟨_, Law.mem_support_map.2 ⟨s, hs, rfl⟩, by simpa using Law.pr_pos_iff.2 ⟨b, hb, apart⟩⟩

/-- No hash or garbling is heavy, so (R1) does not apply. -/
def Quiet (S : State σ) : Prop := ∀ p q, ¬S.Heavy p q

theorem quiet_or_learn (S : State σ) : S.Quiet ∨ ∃ p q, S.action = .learn p q := by
  have h := S.allows_action
  cases act : S.action <;> rw [act] at h
  exacts [.inr ⟨_, _, rfl⟩, .inl h.1, .inl h.1, .inl h.1]

/-- **Lemma 6.2(b).** If nothing is heavy, then every view is very likely to be disjoint from the other party's. -/
theorem Sound.nearly_independent (sound : S.Sound) (viable : S.Viable) (quiet : S.Quiet) (p : Party) :
    ∀ a ∈ (S.law p).support, 1 - σ.ε / 2 ≤ (S.law p.other).pr (Apart S.HoldsPlain a) := by
  intro a ha
  have := Rejecting.nearly_independent (holds := S.HoldsPlain) (α := S.law) (n := σ.n) σ.η_pos.le
    (by linarith [σ.n_mul_η, σ.ε_le_one])
    (fun p w hw => by
      obtain ⟨s, card, covers⟩ := exists_held S.board.pub w.known
      have := sound.credit_le hw
      exact ⟨s, by unfold Board.credit at this; omega, covers⟩)
    viable (fun p q => not_lt.1 (quiet p q)) p a ha
  linarith [σ.n_mul_η]

/-- If nothing is heavy, then each hash and garbling is unlikely to be held, even without the condition of
disjointness. -/
theorem Sound.plain_light (sound : S.Sound) (viable : S.Viable) (quiet : S.Quiet) (p : Party) (q : Query) :
    (S.law p).pr (S.HoldsPlain · q) ≤ σ.ε := by
  have lower := le_jointly (sound.nearly_independent viable quiet p) (S.HoldsPlain · q)
  have upper := (not_lt.1 (quiet p q)).trans (mul_le_mul_of_nonneg_left (jointly_le_one _ _) σ.η_pos.le)
  nlinarith [σ.η_le, σ.ε_pos, σ.ε_le_one, Law.pr_nonneg (S.law p) (S.HoldsPlain · q)]

end State

/-- The queries of a postponed turn are shorter than the evaluation that caused it. -/
theorem Board.of_asked_examine {H : Table} (h : q ∈ (B.task w (.examine p e)).asked H) :
    q.length < (Query.eval e).length ∧ ∃ z, B.pub.Private w.known e z := by
  simp only [Board.task] at h
  split at h
  · cases h
  · next z hz =>
    have own := of_first_eq_some hz
    have ⟨_, _, _, matched⟩ := own
    split_ifs at h
    · cases h
    · rw [QueryAlg.asked_map] at h
      rw [matched.length_eq]
      have paid := List.le_sum_of_mem (List.mem_map_of_mem (f := price) h)
      exact ⟨((length_le_price q).trans paid).trans_lt (Board.price_run _ _ _ _ _), z, own⟩

/-- In a round or a postponed turn, the other party holds each query with probability at most `ε`. -/
theorem State.Sound.asked_light (sound : S.Sound) (viable : S.Viable) (quiet : S.Quiet) {H : Table}
    (h : q ∈ (S.board.task w S.action).asked H) (p : Party) :
    ((S.law p).pr fun b => S.board.pub.Holds b.known q) ≤ σ.ε := by
  by_cases plain : q.IsPlain
  · exact (Law.pr_mono _ fun b held => held.resolve_right fun ⟨e, h, _⟩ => plain e h).trans
      (sound.plain_light viable quiet p q)
  obtain ⟨e, rfl⟩ : ∃ e, q = .eval e := by simpa [Query.IsPlain] using plain
  refine le_trans (Law.pr_mono _ fun b held => by simpa [Pub.Holds, Pub.HoldsPlain] using held)
    (?_ : S.weight p e ≤ σ.ε)
  have allowed := S.allows_action
  cases act : S.action <;> rw [act] at h allowed
  · exact absurd allowed (quiet _ _)
  · have shorter := (Board.of_asked_examine h).1
    exact (allowed.2.2 p e (by simp only [Query.length] at shorter; omega)).le
  · exact (allowed.2.1 p e).le
  · cases h

end Garbling.Rejecting
