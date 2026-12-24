import Garbling.Blind.Decoupling.Resampling
import Garbling.Blind.Decoupling.Transfer
import Garbling.Blind.Ties
import Garbling.Blind.Session
import Garbling.Blind.Potentials

/-!
# The remaining rounds, before and after the learning

Here we fit the protocol into the count. The count needs a run of the remaining rounds that reads only the entries that
it touches, so we run them as a session. This almost always makes the queries of `future`, and these almost always stay
the same when the learner publishes (Corollary A.18). The paper deduces that corollary from a coupling with the real
execution, while we prove it directly.
-/

noncomputable section
namespace Garbling.Blind
open Cryptography Classical Crowd

variable {σ : Setting}

/-- The queries of the remaining rounds, run as a session that starts from the two private lists. -/
def Board.rehearsal (B : Board σ) (v : Party → View σ) (H : Table) : Finset Query :=
  if B.Compatible v then (B.session ((lists v).overlay H) (B.rest v) (lists v).keys).2 else ∅

/-- The session differs from the true continuation only if a garbled circuit is guessed. -/
theorem Board.Proper.pr_rehearsal_ne {B : Board σ} (proper : B.Proper) (v : Party → View σ) :
    (σ.table.pr fun H => B.rehearsal v H ≠ B.future v H) ≤ (2 * σ.n : ℕ) / (σ.x : ℝ) ^ 18 := by
  refine le_trans (Law.pr_mono _ ?_) (proper.pr_session_ne (A := B.rest v) (lists v) (σ.C.rest_cost _ _ _))
  exact fun H ne same => ne (by rw [Board.rehearsal, same, Board.future])

/-- The table does not matter where there is a published answer. -/
theorem Board.future_overlay (B : Board σ) (new : Entries) (v : Party → View σ) (H : Table) :
    (B.publish new).future v (new.overlay H) = (B.publish new).future v H := by
  have : (B.publish new).pub.overlay ((lists v).overlay (new.overlay H)) =
      (B.publish new).pub.overlay ((lists v).overlay H) :=
    funext fun _ => Entries.overlay_congr fun h => Entries.overlay_congr fun _ =>
      Entries.overlay_of_notMem fun mem => h (Finmap.mem_union.2 (.inr mem))
  simp only [Board.future, Board.world, this]

namespace State
variable {S : State σ} {P : Seating} {ε τ : ℝ} (proper : S.Proper) (sparse : (S.crowd P).Sparse S.board.Carries ε)
  (large : 1 ≤ σ.n * τ) (cap : ℕ)

/-- The remaining rounds of the protocol have the properties that the count needs. -/
abbrev continuation : (S.crowd P).Continuation where
  n := σ.n
  ε := ε
  X := S.board.Carries
  sparse := sparse
  listed _ _ := Board.carries_of_learnable
  short := proper.card_learnable_le
  probes q := ⟨.look q, fun _ => rfl⟩
  Q a b := S.board.rehearsal (Party.alice.pair a b)
  small a b H := by
    unfold Board.rehearsal
    split_ifs
    exacts [Nat.le_of_mul_le_mul_left (proper.board.card_session_le (σ.C.rest_cost _ _ _)) Nat.two_pos, Nat.zero_le _]
  agree a b H H' h := by
    have same := fun agree => ((S.board.reads_session (lists (Party.alice.pair a b))
      (S.board.rest (Party.alice.pair a b))).eq_of_agree (H := H) (H' := H') agree).1
    unfold Board.rehearsal at h ⊢
    split_ifs at h ⊢
    · refine congrArg Prod.snd (same fun q mem mem' => ?_)
      simp only [Finset.mem_sdiff, Finset.mem_union, not_or, Finmap.mem_keys, mem_lists, not_exists] at mem mem'
      exact h q mem.1 mem'.1 (fun h => mem.2.2 .alice (Board.mem_learnable.1 h).1)
        fun h => mem.2.2 .bob (Board.mem_learnable.1 h).1
    · rfl
  τ := τ
  τ_large := large
  cap := cap

variable (S P) in
/-- The queries of the remaining rounds, after the entries of the record have been published. -/
def newFuture (R : (S.crowd P).Record) (a b : View σ) : Table → Finset Query :=
  (S.board.publish R.pub).future (Party.alice.pair a b)

include proper in
/-- Lemma A.7(b), for any record at all. -/
theorem Proper.card_newFuture_le (R : (S.crowd P).Record) (a b : View σ) (H : Table) :
    (S.newFuture P R a b H).card ≤ σ.n := by
  rw [newFuture, Board.future]
  split_ifs
  swap
  · exact Nat.zero_le _
  refine Nat.le_of_mul_le_mul_left
    (World.Typed.card_touched_le (fun e z chosen => ?_) _ (σ.C.rest_cost _ _ _)) Nat.two_pos
  simp only [Board.world_select, Board.publish, Option.ite_none_left_eq_some, Option.or_eq_some_iff] at chosen
  rcases chosen.2 with (old | ⟨-, new⟩) | ⟨-, valid⟩
  · exact (proper.board.circuit_some e z old).elim fun _ h => h.2.shape_eq
  · exact (of_first_eq_some new).elim fun _ h => h.2.shape_eq
  · have valid := of_first_eq_some valid
    exact GarbledPair.Matches.shape_eq valid

variable (S P) in
/-- The remaining rounds of the views in the two given seats need a query that a third view holds. -/
def NeedsThird (seat : Party → (S.crowd P).Seat) (ω : (S.crowd P).Sample) : Prop :=
  ∃ k, (∀ p, seat p ≠ k) ∧
    Meets ((S.board.world ((lists (ω.1 ∘ seat)).overlay ω.2)).needs σ.F (S.board.rest (ω.1 ∘ seat)))
      (S.board.Carries (ω.1 k))

include proper sparse in
theorem pr_needsThird_le (seat : Party → (S.crowd P).Seat) :
    (S.crowd P).sample.pr (S.NeedsThird P seat) ≤ (S.crowd P).size * ((2 * σ.n : ℕ) * ε) := by
  rw [Law.pr_prod']
  refine Law.ex_le_const _ fun H => ?_
  let needs (v : Party → View σ) := (S.board.world ((lists v).overlay H)).needs σ.F (S.board.rest v)
  refine sparse.pr_meets_le (fun k => ∀ p, seat p ≠ k) (A := fun u => needs (u ∘ seat))
    (fun _ => proper.board.card_needs_le _ _) fun k ne u w => ?_
  rw [Function.update_comp_eq_of_forall_ne u w ne]

include proper in
/-- The published answers do not change the remaining rounds of two views of the crowd, unless these need a query that a
third view holds, or two circuits have the same garbling. -/
theorem future_learn (settled : S.board.Settled) {t : ℕ} {ω : (S.crowd P).Sample} {seat : Party → (S.crowd P).Seat}
    (untied : S.board.Compatible (ω.1 ∘ seat) → S.board.Untied ((lists (ω.1 ∘ seat)).overlay ω.2))
    (away : ¬S.NeedsThird P seat ω) :
    (S.board.publish ((S.crowd P).record t ω).pub).future (ω.1 ∘ seat) ω.2 ⊆ S.board.future (ω.1 ∘ seat) ω.2 := by
  refine Board.future_subset fun h => ?_
  have compatible : S.board.Compatible (ω.1 ∘ seat) := ⟨h.alive, h.agree, h.unique⟩
  refine ⟨compatible, subset_of_eq (World.touched_congr (proper.board.agreesAt_of_misses
    (A := S.board.rest (ω.1 ∘ seat)) (fun q a get _ wrong => ?_) (untied compatible)))⟩
  -- A published answer that the two views would not have given comes from the list of some seat,
  have learnable := proper.learnable_of_published (Finmap.mem_of_lookup_eq_some get)
  rw [pub_record, Entries.lookup_of_eq_some] at get
  obtain ⟨-, rfl⟩ := get
  obtain ⟨b, listed⟩ : ∃ b, (S.crowd P).Lists ω.1 q b := by_contra fun none =>
    wrong ((merged_of_unlisted (not_exists.1 none)).trans (Entries.overlay_of_notMem fun mem =>
      have ⟨p, mem⟩ := mem_lists.1 mem
      none ⟨_, seat p, Board.lookup_learnable.2 ⟨Entries.lookup_eq_overlay mem ω.2, learnable⟩⟩).symm)
  obtain ⟨k, get⟩ := lists_merged listed
  refine misses_of_not_carries settled get fun q' needed carries => away ⟨k, ?_, q', needed, carries⟩
  -- and that seat is neither of theirs.
  rintro p rfl
  exact wrong (compatible.lists_overlay (p := p) learnable.1 (Board.lookup_learnable.1 get).1).symm

/-- **Corollary A.18,** for a decoupling step. The three terms are for a guess, a collision and a third view. -/
theorem pr_grows_le (settled : S.board.Settled) (t : ℕ) (c : Fin P.d × Fin P.d) :
    (S.crowd P).sample.pr ((continuation proper sparse large cap).Grows (S.newFuture P) t c) ≤
      (2 * σ.n : ℕ) / (σ.x : ℝ) ^ 18 + (σ.table.pr (¬CollisionFree σ.x ·) + 2 * σ.n * (1 / (σ.x : ℝ) ^ 18)) +
        (S.crowd P).size * ((2 * σ.n : ℕ) * ε) := by
  have ties (v : Party → View σ) (allowed : ∀ p, S.board.Allows (v p)) :
      (σ.table.pr fun H => S.board.Compatible v ∧ ¬S.board.Untied ((lists v).overlay H)) ≤
        σ.table.pr (¬CollisionFree σ.x ·) + 2 * σ.n * (1 / (σ.x : ℝ) ^ 18) := by
    by_cases compatible : S.board.Compatible v
    · exact (Law.pr_mono _ fun _ => And.right).trans (compatible.pr_tie_le proper.board allowed)
    · exact (Law.pr_eq_zero _ fun _ h => compatible h.1).trans_le (add_nonneg (Law.pr_nonneg _ _) (by positivity))
  let seat : Party → (S.crowd P).Seat := Party.alice.pair (.alice, .inl c.1) (.bob, .inl c.2)
  have pair (ω : (S.crowd P).Sample) :
      Party.alice.pair ((S.crowd P).watch ω (.alice, c.1)) ((S.crowd P).watch ω (.bob, c.2)) = ω.1 ∘ seat :=
    funext fun p => by cases p <;> rfl
  refine (Law.pr_le_add _ (F := fun ω => S.board.rehearsal (ω.1 ∘ seat) ω.2 ≠ S.board.future (ω.1 ∘ seat) ω.2 ∨
      S.board.Compatible (ω.1 ∘ seat) ∧ ¬S.board.Untied ((lists (ω.1 ∘ seat)).overlay ω.2)) ?_).trans
    (add_le_add ?_ (pr_needsThird_le proper sparse seat))
  · refine fun ω grows => by_contra fun good => grows ?_
    simp only [not_or, not_not, ne_eq, not_and] at good
    simp only [newRun, newFuture, Continuation.made, Continuation.run, Board.future_overlay, pair, good.1.1]
    exact future_learn proper settled good.1.2 good.2
  · exact (S.crowd P).views.ex_le_const_support fun u mem => (σ.table.pr_or_le _ _).trans
      (add_le_add (proper.board.pr_rehearsal_ne (u ∘ seat))
        (ties (u ∘ seat) fun p => proper.views _ _ (Law.mem_support_pi.1 mem (seat p))))

/-- The potential in the count is that of the state, up to the chance of a guess. -/
theorem sum_potential_le (light : ∀ p, S.Light p ε) : ∑ p, (continuation proper sparse large cap).potential p ≤
    S.Φ P.d ε + 2 * (P.d ^ 2 * ((2 * σ.n : ℕ) / (σ.x : ℝ) ^ 18)) := by
  have each (a b w : View σ) :
      (σ.table.pr fun H => Meets (S.board.rehearsal (Party.alice.pair a b) H) (S.board.Carries w)) ≤
        S.board.hit a b (S.lightlyHeld ε w) + (2 * σ.n : ℕ) / (σ.x : ℝ) ^ 18 := by
    refine (Law.pr_le_add _ fun H meets => ?_).trans
      (add_le_add le_rfl (proper.board.pr_rehearsal_ne (Party.alice.pair a b)))
    exact (Classical.em _).imp_left fun same =>
      Meets.mono meets (subset_of_eq same) fun q h => ⟨h.1, h.2, fun p => light p q h.2⟩
  refine (Finset.sum_le_sum fun p _ => (S.law p).ex_mono fun w => (S.sample P.d).ex_mono
    (ψ := fun Y => S.board.ψ Y (S.lightlyHeld ε w) + P.d ^ 2 * ((2 * σ.n : ℕ) / (σ.x : ℝ) ^ 18))
      fun Y => min_one_le_add (by positivity) ?_).trans ?_
  · rw [← Fintype.sum_prod_type', ← sub_le_iff_le_add', ← Finset.sum_sub_distrib]
    exact sum_pairs_le fun c => sub_le_iff_le_add'.2 (each _ _ w)
  · simp only [Law.ex_add, Law.ex_const, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, card_party,
      nsmul_eq_mul]
    exact add_le_add le_rfl (by norm_num)

end State
end Garbling.Blind
