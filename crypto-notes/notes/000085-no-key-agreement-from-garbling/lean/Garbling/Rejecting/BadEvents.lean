import Garbling.Rejecting.Light
import Garbling.Common.Guessing

/-!
# The bad events, one action at a time (Lemma 6.3)

Each bound is proved for independent views in a fixed state, and is carried over to the process by Lemma 6.2(a).
-/

noncomputable section
namespace Garbling.Rejecting
open Cryptography Classical

variable {σ : Setting} {S : State σ}

/-- An event in terms of the state, the acting party's view, the other view and the table. -/
abbrev Event (σ : Setting) : Type := State σ → View σ → View σ → Table → Prop

/-- The event occurs in action number `t`, which starts from disjoint views. -/
def Occurs (E : Event σ) (t : ℕ) (ω : σ.Sample) : Prop := DisjointAt ω t ∧ atTime E ω t

/-- The probability that independent views are disjoint and that the event occurs. -/
def State.chance (S : State σ) (E : Event σ) : ℝ :=
  (S.seeds S.actor).ex fun s => (S.law S.actor.other).pr fun b =>
    Apart S.HoldsPlain (S.view S.actor s) b ∧ E S (S.view S.actor s) b s.2

theorem transfer_pr {E E' : Event σ} (c c' : ℝ) (ignores : ∀ S : State σ, S.Ignores (E S))
    (ignores' : ∀ S : State σ, S.Ignores (E' S))
    (h : ∀ S : State σ, S.Sound → S.Viable → c * S.chance E ≤ c' * S.chance E') (t : ℕ) :
    c * σ.samples.pr (Occurs E t) ≤ c' * σ.samples.pr (Occurs E' t) := by
  have linear {Ω : Type} (μ : Law Ω) (D A A' : Ω → Prop) :
      (μ.ex fun ω => if D ω then c * (if A ω then 1 else 0) - c' * (if A' ω then 1 else 0) else 0) =
        c * (μ.pr fun ω => D ω ∧ A ω) - c' * μ.pr fun ω => D ω ∧ A' ω := by
    rw [Law.pr_eq, Law.pr_eq, ← Law.ex_const_mul, ← Law.ex_const_mul, ← Law.ex_sub]
    exact Law.ex_congr _ fun ω => by by_cases h : D ω <;> simp [h]
  refine sub_nonpos.1 ((linear σ.samples (DisjointAt · t) (atTime E · t) (atTime E' · t)).ge.trans
    (transfer (φ := fun S a b H => c * (if E S a b H then 1 else 0) - c' * (if E' S a b H then 1 else 0))
      (fun S a b H H' same => by simp only [ignores S a b same, ignores' S a b same]) (fun S sound => ?_) t))
  by_cases viable : S.Viable
  · simp only [State.mean, linear, Law.ex_sub, Law.ex_const_mul]
    exact sub_nonpos.2 (h S sound viable)
  · exact (State.mean_eq_zero viable _ _).le

/-- The process has not ended. -/
def Busy : Event σ := fun S _ _ _ => S.action ≠ .stop

/-- The action is one of the `5n` of Lemma 6.1. -/
def Hit : Event σ := fun S a _ _ => S.board.Hits a S.action

/-- In a round or the run of a circuit, a party makes a query that the other holds. -/
def Intersection : Event σ := fun S a b H =>
  S.Quiet ∧ ∃ q ∈ (S.board.task a S.action).asked H, S.board.pub.Holds b.known q

/-- A party examines a query that the other holds. -/
def WrongParty : Event σ := fun S _ b _ => ∃ p e, S.action = .examine p e ∧ S.board.pub.HoldsEval b.known e

theorem State.chance_eq_jointly (S : State σ) (E : State σ → View σ → Prop) :
    S.chance (fun S a _ _ => E S a) = jointly S.HoldsPlain S.law S.actor (E S) :=
  Law.ex_congr (S.seeds S.actor) fun s => by by_cases h : E S (S.view S.actor s) <;> simp [h]

/-- Every action has a fair chance of hitting, so the process soon ends. -/
theorem pr_busy_le (t : ℕ) : σ.η * σ.samples.pr (Occurs Busy t) ≤ σ.samples.pr (Occurs Hit t) := by
  refine le_of_le_of_eq ?_ (one_mul _)
  refine transfer_pr _ _ (fun _ _ _ _ _ _ => rfl) (fun _ _ _ _ _ _ => rfl) (fun S sound viable => ?_) t
  rw [one_mul, show S.chance Busy = _ from S.chance_eq_jointly fun S _ => S.action ≠ .stop,
    show S.chance Hit = _ from S.chance_eq_jointly fun S a => S.board.Hits a S.action, State.actor]
  have allowed := S.allows_action
  cases act : S.action <;> rw [act] at allowed <;> simp only [ne_eq, reduceCtorEq, not_false_eq_true]
  · exact le_of_lt allowed
  · next p e =>
    refine le_trans ?_ (le_jointly (sound.nearly_independent viable allowed.1 p) _)
    refine (mul_le_mul_of_nonneg_left (jointly_le_one _ _) σ.η_pos.le).trans (?_ : _ ≤ S.weight p e * _)
    nlinarith [σ.η_le, σ.ε_pos, σ.ε_le_one, allowed.2.1]
  · exact mul_le_of_le_one_left (viable _).le (by linarith [σ.η_le, σ.ε_le_one])
  · simp [jointly, Board.Hits]

/-- A turn, ordinary or postponed, makes at most `n` queries, each held by the other party with probability at most
`ε`. -/
theorem pr_intersection_le (t : ℕ) :
    σ.samples.pr (Occurs Intersection t) ≤ 2 * (σ.n * σ.ε) * σ.samples.pr (Occurs Hit t) := by
  refine (one_mul _).ge.trans ?_
  refine transfer_pr _ _ (fun S a b H H' same => ?_) (fun _ _ _ _ _ _ => rfl) (fun S sound viable => ?_) t
  · exact propext (and_congr_right fun _ => QueryAlg.exists_asked_congr fun q h => same q fun held => h (.inl held))
  have nε : 0 ≤ σ.n * σ.ε := mul_nonneg σ.n.cast_nonneg σ.ε_pos.le
  rw [one_mul, State.chance, State.chance, ← Law.ex_const_mul]
  refine Law.ex_mono_support _ fun s hs => ?_
  have ha : S.view S.actor s ∈ (S.law S.actor).support := Law.mem_support_map.2 ⟨s, hs, rfl⟩
  generalize S.view S.actor s = a at *
  by_cases turn : S.Quiet ∧ ∃ q, q ∈ (S.board.task a S.action).asked s.2
  · obtain ⟨quiet, q, asked⟩ := turn
    have hit : S.board.Hits a S.action := by
      have allowed := S.allows_action
      have permitted := S.permits_action
      cases act : S.action <;> rw [act] at asked allowed permitted
      exacts [absurd allowed (quiet _ _), ⟨permitted.1, permitted.2, (Board.of_asked_examine asked).2⟩,
        trivial, nomatch asked]
    have meets := Law.pr_exists_mem_le_card_mul (S.law S.actor.other) ((S.board.task a S.action).asked s.2).toFinset
      fun q hq => sound.asked_light viable quiet (List.mem_toFinset.1 hq) S.actor.other
    have few : (((S.board.task a S.action).asked s.2).toFinset.card : ℝ) ≤ σ.n := by
      exact_mod_cast (Board.atMost_task (sound.credit_le ha) _).card_le _
    refine le_trans (Law.pr_mono _ fun b ⟨_, _, q, hq, held⟩ => ⟨q, List.mem_toFinset.2 hq, held⟩) (meets.trans ?_)
    simp only [Hit, hit, and_true]
    have half : 1 / 2 ≤ (S.law S.actor.other).pr (Apart S.HoldsPlain a) := by
      linarith [sound.nearly_independent viable quiet _ a ha, σ.ε_le_one]
    nlinarith [mul_le_mul_of_nonneg_right few σ.ε_pos.le, mul_le_mul_of_nonneg_left half nε]
  · rw [Law.pr_eq_zero _ fun b ⟨_, quiet, q, hq, _⟩ => turn ⟨quiet, q, hq⟩]
    exact mul_nonneg (by linarith) (Law.pr_nonneg _ _)

/-- Disjoint views can hold the same evaluation only if two garbled circuits collide. -/
theorem collision_of_both {ω : σ.Sample} {t : ℕ} (h : Occurs (fun S a b H => WrongParty S a b H ∧ Hit S a b H) t ω) :
    ¬CollisionFree σ.n ω.1 := fun free => by
  obtain ⟨disjoint, ⟨p, e, act, -, -, z, unpublished, r, mem, matched⟩, hit⟩ := h
  rw [Hit, act] at hit
  obtain ⟨-, -, z', -, r', mem', matched'⟩ := hit
  have large : e.shape.Large σ.n := by
    by_contra small
    rw [small_published ω t (matched.shape_eq ▸ small)] at unpublished; cases unpublished
  obtain rfl : ω.1 (.garble z) = r := agrees_view ω t _ (seedOf ω _) _ mem
  obtain rfl : ω.1 (.garble z') = r' := agrees_view ω t _ (seedOf ω _) _ mem'
  obtain rfl := free.unique large matched matched'
  have plain := Query.isPlain_garble z
  exact Set.disjoint_left.1 (disjoint _) ⟨plain, unpublished, _, mem'⟩ ⟨plain, unpublished, _, mem⟩

/-- If the other party holds an examined query, there is a fair chance that both do (Section 3.4). -/
theorem pr_wrongParty_le (t : ℕ) :
    σ.ε / 2 * σ.samples.pr (Occurs WrongParty t) ≤ σ.samples.pr fun ω => ¬CollisionFree σ.n ω.1 := by
  refine (transfer_pr (E' := fun S a b H => WrongParty S a b H ∧ Hit S a b H) _ 1 (fun _ _ _ _ _ _ => rfl)
    (fun _ _ _ _ _ _ => rfl) (fun S sound viable => ?_) t).trans
    ((one_mul _).le.trans (Law.pr_mono _ fun _ => collision_of_both))
  have swap (E : State σ → View σ → View σ → Prop) : S.chance (fun S a b _ => E S a b) =
      (S.law S.actor.other).ex fun b => (S.law S.actor).pr fun a => Apart S.HoldsPlain b a ∧ E S a b := by
    simp only [State.chance, Law.pr_eq, apart_comm (a := S.view _ _)]
    exact Law.ex_comm _ _ _
  unfold WrongParty Hit
  rw [swap fun S _ b => ∃ p e, S.action = .examine p e ∧ S.board.pub.HoldsEval b.known e,
    swap fun S a b => (∃ p e, S.action = .examine p e ∧ S.board.pub.HoldsEval b.known e) ∧ S.board.Hits a S.action,
    one_mul, ← Law.ex_const_mul]
  refine Law.ex_mono_support _ fun b hb => ?_
  by_cases wrong : ∃ p e, S.action = .examine p e ∧ S.board.pub.HoldsEval b.known e
  · simp only [wrong, and_true, true_and]
    obtain ⟨p, e, act, -⟩ := wrong
    have allowed := act ▸ S.allows_action
    have apart := sound.nearly_independent viable allowed.1 _ b hb
    rw [Party.other_other] at apart
    have heavy : σ.ε ≤ (S.law S.actor).pr fun a => S.board.Hits a S.action := by
      rw [State.actor, act]; exact allowed.2.1
    have := Law.le_pr_and (S.law S.actor) (Apart S.HoldsPlain b) fun a => S.board.Hits a S.action
    nlinarith [Law.pr_le_one (S.law S.actor) (Apart S.HoldsPlain b), σ.ε_pos]
  · simp only [wrong, and_false, false_and, Law.pr_false, mul_zero, le_refl]

end Garbling.Rejecting
