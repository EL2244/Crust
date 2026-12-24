import SymmetricActions.Agreement.Strings
import Shared.Probability.Basic

/-! # The protocol without a common input (Lemma 13.9)

Alice sends `k` samples. The parties run the protocol on each of them, side by side, and add up their keys. An eavesdropper on
the sum is as good against any one session, since she can play out the others herself (Lemma 8.16). -/

noncomputable section
namespace SymmetricActions.Parties
open Complexity Cryptography
open Function (update)

variable {X M : Type} (P : Parties X M) {k r : ℕ} (draw : Str r → Fin k → X × Str P.coins)

/-- The moves in session `l`. The sample is that of the first message, and the party's own until there is one. -/
def sessionMoves (ρ : Str r) (t : List (Fin k → X × Option M)) (l : Fin k) : X × M × M × F2 × F2 :=
  let x := t.head?.elim (draw ρ l).1 fun first => (first l).1
  (x, P.moves x (draw ρ l).2 (t.filterMap fun m => (m l).2))

/-- Every message repeats the samples. There is one message more than in `P`, so that they are sent in any case. -/
@[reducible] def sampled : Parties Unit (Fin k → X × Option M) where
  coins := r
  messages := P.messages + 1
  sayA _ ρ t l := ((P.sessionMoves draw ρ t l).1, if t.length < P.messages then some (P.sessionMoves draw ρ t l).2.1 else none)
  sayB _ ρ t l := ((P.sessionMoves draw ρ t l).1, if t.length < P.messages then some (P.sessionMoves draw ρ t l).2.2.1 else none)
  keyA _ ρ t := ∑ l, (P.sessionMoves draw ρ t l).2.2.2.1
  keyB _ ρ t := ∑ l, (P.sessionMoves draw ρ t l).2.2.2.2

/-- The messages of the whole protocol, from those of the sessions. -/
def joinViews {N : ℕ} (xs : Fin k → X) (views : Fin k → Fin N → M) (i : Fin (N + 1)) (l : Fin k) : X × Option M :=
  (xs l, if h : i.val < N then some (views l ⟨i, h⟩) else none)

variable {draw} {μ : Law X}

theorem outcome_sampled (fair : law draw = (μ.prod (unif _)).iid (Fin k)) : ((P.sampled draw).on ()).outcome =
    (μ.iid (Fin k)).bind fun xs => (Law.pi fun l => P.play (xs l)).map fun o =>
      (joinViews xs fun l => (o l).1, ∑ l, (o l).2.1, ∑ l, (o l).2.2) := by
  let result (a b : Fin k → X × Str P.coins) :=
    (joinViews (fun l => (a l).1) fun l => (P.on (a l).1).view (a l).2 (b l).2,
      ∑ l, P.keyA (a l).1 (a l).2 ((P.on (a l).1).transcript (a l).2 (b l).2),
      ∑ l, P.keyB (a l).1 (b l).2 ((P.on (a l).1).transcript (a l).2 (b l).2))
  have sessions : ((P.sampled draw).on ()).outcome = (law draw).bind fun a => (law draw).map (result a) := by
    refine congrArg (unif _).bind (funext fun a => congrArg (unif _).map (funext fun b => ?_))
    let own (l) (i) := (P.on (draw a l).1).history (draw a l).2 (draw b l).2 i
    let whole := ((P.sampled draw).on ()).history a b
    let Follows (i : ℕ) := ∀ ρ l, ρ = a ∨ i ≠ 0 → (whole i).head?.elim (draw ρ l).1 (fun m => (m l).1) = (draw a l).1 ∧
      (whole i).filterMap (fun m => (m l).2) = own l (min i P.messages)
    have next {i} (h : Follows i) (l) : ((P.sampled draw).on ()).next a b (whole i) l =
        ((draw a l).1, if i < P.messages then some ((P.on (draw a l).1).next (draw a l).2 (draw b l).2 (own l i)) else none) := by
      have length : (whole i).length = i ∧ (own l i).length = i := ⟨Protocol.history_length .., Protocol.history_length ..⟩
      by_cases even : i % 2 = 0
      · simp +contextual only [Protocol.next, length, even, ite_true, sessionMoves, h a l (.inl rfl), moves, min_eq_left_of_lt]
      · simp +contextual only [Protocol.next, length, even, ite_false, sessionMoves, h b l (.inr (by omega)), moves, min_eq_left_of_lt]
    have follows (i) : Follows i := by
      induction i with
      | zero => rintro ρ l (rfl | h); exacts [⟨rfl, by rw [Nat.zero_min]; rfl⟩, (h rfl).elim]
      | succ i ih =>
        intro ρ l _
        obtain ⟨sample, said⟩ := ih a l (.inl rfl)
        have last := next ih l
        rw [show whole (i + 1) = whole i ++ [_] from rfl]
        generalize ((P.sampled draw).on ()).next a b _ = m at last
        refine ⟨by cases h : whole i <;> simp_all only [List.nil_append, List.cons_append, List.head?_cons, Option.elim_some], ?_⟩
        by_cases lt : i < P.messages
        · simp [said, last, lt, lt.le, Nat.add_one_le_of_lt lt, own, Protocol.history]
        · simp [said, last, lt, not_lt.1 lt, Nat.le_add_right_of_le (not_lt.1 lt)]
    have last (ρ l) := follows (P.messages + 1) ρ l (.inr P.messages.succ_ne_zero)
    refine Prod.ext (funext fun i => funext fun l => next (follows i) l) (Prod.ext ?_ ?_) <;>
      simp only [sessionMoves, moves, show ((P.sampled draw).on ()).transcript a b = whole (P.messages + 1) from rfl,
        last a, last b, min_eq_right (P.messages.le_add_right 1)] <;> rfl
  simp only [sessions, fair, Law.iid, Law.pi_prod]
  simp only [play, Protocol.outcome, Law.pi_bind, Law.pi_map]
  simp only [Law.prod, Law.map, Law.bind_bind, Law.pure_bind, result, Law.bind_const]

theorem error_sampled (fair : law draw = (μ.prod (unif _)).iid (Fin k)) {ε : ℝ} (h : ∀ x, (P.on x).error ≤ ε) :
    ((P.sampled draw).on ()).error ≤ k * ε := by
  rw [Protocol.error_eq_outcome, P.outcome_sampled fair]
  refine (μ.iid (Fin k)).ex_le_const fun xs => le_trans ((Law.pi fun l => P.play (xs l)).pr_mono fun o ne => ?_)
    ((Law.pr_exists_le_card_mul_const _ fun l => (Law.pr_pi_apply (fun l => P.play (xs l)) l fun o => o.2.1 ≠ o.2.2).trans_le
      (h _)).trans_eq (by rw [Fintype.card_fin]))
  by_contra! same
  exact ne (by simp only [same])

/-- Given session `i`, play out the others, on the samples `xs`. The result is all the messages, and the sum of Bob's other keys. -/
def playOthers (i : Fin k) (xs : Fin k → X) (given : X × (Fin P.messages → M)) :
    Law ((Unit × (Fin (P.messages + 1) → Fin k → X × Option M)) × F2) :=
  (Law.pi fun l => P.play (update xs i given.1 l)).map fun o =>
    (((), joinViews (update xs i given.1) fun l => if l = i then given.2 else (o l).1), ∑ l, if l = i then 0 else (o l).2.2)

/-- The eavesdropper on session `i`. -/
def single (eve : (P.sampled draw).Eavesdropper) (i : Fin k) (xs : Fin k → X) : P.Eavesdropper := fun given =>
  (P.playOthers i xs given).bind fun y => (eve y.1).map (· + y.2)

theorem advantage_sampled (fair : law draw = (μ.prod (unif _)).iid (Fin k)) (eve : (P.sampled draw).Eavesdropper) :
    ∃ adv : (Fin k → X) → ℝ, (∀ xs, adv xs ≤ 1) ∧ (P.sampled draw).advantage () eve = (μ.iid (Fin k)).ex adv ∧
      ∀ i xs x, P.advantage x (P.single eve i xs) = adv (update xs i x) := by
  refine ⟨fun xs => ((Law.pi fun l => P.play (xs l)).ex fun o =>
    (eve ((), joinViews xs fun l => (o l).1)).mass (∑ l, (o l).2.2)) - 1 / 2,
    fun xs => (sub_le_self _ (by norm_num)).trans (Law.ex_le_const _ fun _ => Law.mass_le_one ..), ?_, fun i xs x => ?_⟩
  · rw [advantage_eq, play, P.outcome_sampled fair, Law.ex_sub, Law.ex_const]
    rfl
  · dsimp only
    rw [advantage_eq, Law.ex_pi_update _ i, Law.ex_comm, Function.update_self]
    refine congrArg (· - _) (congrArg _ (funext fun own => congrArg (Law.pi _).ex (funext fun o => ?_)))
    have views : (fun l => (update o i own l).1) = fun l => if l = i then own.1 else (o l).1 :=
      funext fun l => by rw [Function.update_apply, apply_ite Prod.fst]
    have keys : ∑ l, (update o i own l).2.2 = own.2.2 + ∑ l, if l = i then 0 else (o l).2.2 := by
      rw [← Fintype.sum_ite_eq' i fun _ => own.2.2, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun l _ => by by_cases h : l = i <;> simp [h]
    rw [views, keys]
    exact Eq.trans (by rw [add_add_cancel_right]; rfl)
      (Law.mass_map_of_injective _ (add_left_injective (∑ l, if l = i then 0 else (o l).2.2)) _)

end Parties

open Complexity Cryptography

variable {α : Type} {e : α → Tree} {X M : α → Type} [∀ a, Coded (X a)] [∀ a, Coded (M a)]
  {P : ∀ a, Parties (X a) (M a)} {k r : α → ℕ}

theorem Timed.sampled {draw : ∀ a, Str (r a) → Fin (k a) → X a × Str (P a).coins} (h : Timed e P) (hk : PTime e k) (hr : PTime e r)
    (hdraw : PTime (ext e fun a => Str (r a)) fun p => draw p.1 p.2) (hX : Bounded e X) : Timed e fun a => (P a).sampled (draw a) := by
  have := h.short
  refine ⟨hr, h.messages.succ, by ptime, ?_⟩
  dsimp only [Parties.moves, Parties.sessionMoves]
  ptime

theorem Timed.playOthers (h : Timed e P) (hk : PTime e k) :
    PSample (ext (ext e fun a => Fin (k a) × (Fin (k a) → X a)) fun p => X p.1 × (Fin (P p.1).messages → M p.1))
      fun p => (P p.1.1).playOthers p.1.2.1 p.1.2.2 p.2 := by
  unfold Parties.playOthers Parties.joinViews
  ptime

end SymmetricActions
