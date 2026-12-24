import Garbling.Blind.Message.Examination

/-!
# Learning about one party (M2)

While the other party is much lighter, Eve can examine all that one party is likely to hold, and miss all that the other
holds. An examination of a query of weight `η` publishes, on average, `η` of the party's at most `n` entries. So about
`n / η` examinations suffice (Lemma A.12).

Deferred queries may be as heavy for the one party as for the other. If both are likely to have reserved such a query,
then `Γ` falls when it is examined, and this fall pays for the risk (Lemma A.11).

The paper's loop runs until nothing is heavy, and bounds its expected length. Here Eve fixes the number of examinations
in advance, and gives up if they do not suffice.
-/

noncomputable section
namespace Garbling.Blind
open Cryptography Classical

variable {σ : Setting} {S : State σ} {p : Party} {q : Query}

namespace State

/-- Before `p` examines `q`, the other party is aborted if it claims `q`. -/
def cleared (S : State σ) (p : Party) (q : Query) : State σ :=
  S.abortIf (p.pair (fun _ => False) (S.board.Claims · q))

theorem law_cleared : (S.cleared p q).law p = S.law p := by
  have : View.abortIf (σ := σ) (fun _ => False) = id := funext fun _ => ite_eq_right id
  simp [cleared, abortIf, this]

/-- This abort lowers `Γ` by the probability that both parties claim the query. -/
theorem Γ_cleared (deferred : q ∈ S.board.deferred) :
    (S.cleared p q).Γ + (S.law p).pr (S.board.Claims · q) * (S.law p.other).pr (S.board.Claims · q) ≤ S.Γ := by
  have both : (S.views.pr fun v => S.board.Claims (v p) q ∧ S.board.Claims (v p.other) q) =
      (S.law p).pr (S.board.Claims · q) * (S.law p.other).pr (S.board.Claims · q) := by
    rw [← Law.pr_prod_and, Law.pr_eq, Law.pr_eq, views, Party.ex_pi p, Law.ex_prod]; simp
  rw [← both, cleared, Γ_abortIf,
    ← Law.pr_or_of_disjoint _ fun v ⟨_, _, all⟩ claims => (all p.other).1 (by simpa using claims.2)]
  refine Law.pr_mono _ fun v h => h.elim (fun ⟨q, secret, all⟩ => ⟨q, secret, fun p => (all p).2⟩) fun claims =>
    ⟨q, claims.1.1.1, fun p' => ?_⟩
  rcases p.eq_or_other p' with rfl | rfl
  exacts [claims.1.2 deferred, claims.2.2 deferred]

/-- The expected number of published entries in the list of `p`. -/
def exposed (S : State σ) (p : Party) : ℝ := (S.law p).ex fun w => S.board.exposed w

theorem Proper.exposed_le (h : S.Proper) (p : Party) : S.exposed p ≤ σ.n := Law.ex_le_const_support _ fun w mem => by
  exact_mod_cast (Finset.card_le_card Finset.inter_subset_left).trans (h.views p w mem).card_le

/-- The deferred queries that are not yet public. -/
def waiting (S : State σ) : Finset Query := S.board.deferred.filter (¬S.board.Public ·)

/-- A state after `i` messages in which Eve can learn about `p`, because the other party has weights at most `ε`. -/
structure Listening (S : State σ) (p : Party) (i : ℕ) (ε : ℝ) : Prop where
  proper : S.Proper
  settled : S.board.Settled
  round : S.board.msgs.length = i
  light : S.Light p.other ε

variable {i : ℕ} {ε : ℝ}

theorem Listening.card_waiting_le (h : S.Listening p i ε) : S.waiting.card ≤ S.board.prog.card := by
  refine le_trans (Finset.card_le_card fun q mem => ?_) (Finset.card_image_le (f := Query.eval))
  obtain ⟨deferred, secret⟩ := Finset.mem_filter.1 mem
  obtain ⟨e, rfl⟩ : ∃ e, q = .eval e := by simpa [Query.IsPlain] using (h.proper.board.deferred_eval q deferred).1
  exact Finset.mem_image_of_mem _ ((h.settled _ deferred).resolve_right secret e rfl)

/-- One examination, with the abort that precedes it. -/
theorem Listening.examine (h : S.Listening p i ε) (nonneg : 0 ≤ ε) (held : 0 < S.weight p q) :
    ∃ μ : Law (State σ), Leads S μ (S.board.prog.card + (σ.Λ + 1))
      ((S.law p.other).pr (S.board.Claims · q) + (S.board.pending q).card * (1 / (σ.x : ℝ) ^ 18 + σ.n * ε)) ∧
    (∀ S' ∈ μ.support, S'.Listening p i ε ∧ S'.board.prog.card ≤ S.board.prog.card + (S.board.pending q).card ∧
      S'.waiting ⊆ S.waiting ∧ (S.board.Plain q → q ∉ S'.waiting)) ∧
    μ.ex Γ ≤ (S.cleared p q).Γ ∧
    S.exposed p + (if q ∈ S.board.deferred then 0 else S.weight p q) ≤ μ.ex (·.exposed p) := by
  obtain ⟨secret, short⟩ := h.proper.of_weight_pos held
  have proper : (S.cleared p q).Proper := h.proper.abortIf _
  have light : (S.cleared p q).Light p.other ε := fun q out => weight_abortIf_le.trans (h.light q out)
  have lawful : (S.board.examine q).Lawful (S.cleared p q).board :=
    h.proper.board.lawful_examine h.settled secret short
  refine ⟨(S.cleared p q).announce p (S.board.examine q), ?_, fun S' mem => ?_, lawful.ex_Γ_le proper p, ?_⟩
  · have exam := leads_examine (p := p) proper h.settled secret short (fun b mem claims => by
      obtain ⟨w, -, rfl⟩ := Law.mem_support_map.1 mem
      have kept := (Board.holds_abortIf.1 claims.1).1
      rw [View.abortIf, ite_eq_right kept] at claims
      exact kept (by rwa [Party.pair_other])) light nonneg
    intro b loss wins
    refine ((leads_abortIf S _).wins (exam b loss wins)).mono (Nat.zero_add _).le ?_
    rw [Party.sum_eq p, Party.pair_self, Party.pair_other, Law.pr_false, zero_add, add_assoc]; rfl
  · have board := lawful.extends_board proper mem
    obtain ⟨w, -, H, eq⟩ := board_of_announce mem
    refine ⟨⟨lawful.proper proper mem, board.settled, by rw [eq]; exact h.round, lawful.light proper mem light⟩,
      ?_, fun q' mem => ?_, fun plain mem => (Finset.mem_filter.1 mem).2 ?_⟩
    · rw [eq]
      exact (Finset.card_union_le _ _).trans (Nat.add_le_add_left (Finset.card_le_card Board.pending_target_subset) _)
    · obtain ⟨deferred, secret⟩ := Finset.mem_filter.1 mem
      rw [board.deferred] at deferred
      exact Finset.mem_filter.2 ⟨deferred, mt (board.public_mono q') secret⟩
    · rw [eq]; exact Board.public_publish_of_mem (by simp [plain.target_eq])
  · refine le_trans ?_ ((S.cleared p q).ex_announce_law p _ fun B w => B.exposed w).ge
    have gain : (if q ∈ S.board.deferred then 0 else S.weight p q) =
        (S.law p).pr fun w => S.board.Holds w q ∧ q ∉ S.board.deferred := by
      split_ifs with d <;> simp [d, weight]
    rw [law_cleared, gain, Law.pr_eq, exposed, ← Law.ex_add]
    refine Law.ex_mono_support _ fun w mem => Law.const_le_ex _ fun H => ?_
    have := Board.exposed_examine (q := q) (H := H) (h.proper.views p w mem)
    split_ifs at this ⊢ <;> exact_mod_cast this

/-- **Lemma A.11.** Examining a deferred query that `p` claims with probability above `θ` risks at most `1 / θ` times
the fall of `Γ`, and leaves one deferred query fewer to examine. -/
theorem Listening.examine_deferred {θ : ℝ} (h : S.Listening p i ε) (nonneg : 0 ≤ ε) (hθ : 0 < θ)
    (deferred : q ∈ S.board.deferred) (heavy : θ < (S.law p).pr (S.board.Claims · q)) :
    ∃ μ : Law (State σ), Leads S μ (S.board.prog.card + (σ.Λ + 1)) (S.Γ / θ - μ.ex Γ / θ) ∧
      (∀ S' ∈ μ.support,
        S'.Listening p i ε ∧ S'.board.prog.card ≤ S.board.prog.card ∧ S'.waiting.card < S.waiting.card) ∧
      S.exposed p ≤ μ.ex (·.exposed p) := by
  have held : 0 < S.weight p q := (hθ.trans heavy).trans_le (Law.pr_mono _ fun _ => And.left)
  have secret := (h.proper.of_weight_pos held).1
  have plain := (h.settled q deferred).resolve_right secret
  obtain ⟨μ, leads, next, common, gain⟩ := h.examine nonneg held
  simp only [plain.pending_eq, Finset.card_empty, Nat.cast_zero, zero_mul, add_zero, ite_eq_left deferred] at leads next gain
  refine ⟨μ, leads.mono le_rfl ?_, fun S' mem => ?_, gain⟩
  · rw [← sub_div, le_div_iff₀ hθ]
    linarith [Γ_cleared (p := p) deferred,
      mul_le_mul_of_nonneg_right heavy.le ((S.law p.other).pr_nonneg (S.board.Claims · q))]
  · obtain ⟨h', prog, fewer, gone⟩ := next S' mem
    have waits : q ∈ S.waiting := Finset.mem_filter.2 ⟨deferred, secret⟩
    exact ⟨h', prog, Finset.card_lt_card ⟨fewer, fun all => gone plain (all waits)⟩⟩

/-- Examining any other query of weight above `η` publishes `η` entries on average, and the light party is unlikely to
notice. -/
theorem Listening.examine_heavy {η : ℝ} (h : S.Listening p i ε) (nonneg : 0 ≤ ε) (hη : 0 < η)
    (free : q ∉ S.board.deferred) (heavy : η < S.weight p q) :
    ∃ μ : Law (State σ), Leads S μ (S.board.prog.card + (σ.Λ + 1)) (ε + (1 / (σ.x : ℝ) ^ 18 + σ.n * ε)) ∧
      (∀ S' ∈ μ.support,
        S'.Listening p i ε ∧ S'.board.prog.card ≤ S.board.prog.card + 1 ∧ S'.waiting.card ≤ S.waiting.card) ∧
      μ.ex Γ ≤ S.Γ ∧ S.exposed p + η ≤ μ.ex (·.exposed p) := by
  obtain ⟨μ, leads, next, common, gain⟩ := h.examine nonneg (hη.trans heavy)
  have one := S.board.card_pending_le (q := q)
  rw [ite_eq_right free] at gain
  refine ⟨μ, leads.mono le_rfl (add_le_add ?_ ?_), fun S' mem => ?_, common.trans (Γ_abortIf_le _), by linarith⟩
  · exact (Law.pr_mono _ fun _ => And.left).trans (h.light q free)
  · exact mul_le_of_le_one_left (by positivity) (by exact_mod_cast one)
  · obtain ⟨h', prog, fewer, -⟩ := next S' mem
    exact ⟨h', by omega, Finset.card_le_card fewer⟩

/-- **Learning about one party.** With `N` examinations, and one more for each deferred query, Eve brings the weights of
`p` down to `η`, and its claims on deferred queries down to `θ`. She pays the risk of the `N` examinations, and the
probability `n / (η N)` that they do not suffice. -/
theorem Listening.learn (h : S.Listening p i ε) {η θ loss : ℝ} {N k b : ℕ} (nonneg : 0 ≤ ε) (hη : 0 < η) (hθ : 0 < θ)
    (hN : 0 < N) (hloss : 0 ≤ loss) (few : S.board.prog.card + N ≤ k)
    (done : ∀ S' : State σ, S'.Listening p i ε → S'.board.prog.card ≤ k → S'.Light p η →
      (∀ q ∈ S'.board.deferred, (S'.law p).pr (S'.board.Claims · q) ≤ θ) → Wins S' b (loss + S'.Γ / θ)) :
    Wins S ((k + 1) * (k + (σ.Λ + 1)) + b)
      (loss + S.Γ / θ + N * (ε + (1 / (σ.x : ℝ) ^ 18 + σ.n * ε)) + σ.n / (η * N)) := by
  set risk := ε + (1 / (σ.x : ℝ) ^ 18 + σ.n * ε) with risk_eq
  have hrisk : 0 ≤ risk := by positivity
  have scale : 0 < η * N := by positivity
  -- Eve's loss with `j` examinations left. The last term is Markov's bound on the probability that she uses them all.
  let bound (j : ℕ) (S : State σ) := loss + S.Γ / θ + j * risk + (σ.n - S.exposed p + η * (N - j)) / (η * N)
  have mean j (μ : Law (State σ)) : μ.ex (bound j) =
      loss + μ.ex Γ / θ + j * risk + (σ.n - μ.ex (·.exposed p) + η * (N - j)) / (η * N) := by
    simp only [bound, Law.ex_add, Law.ex_const, Law.ex_div_const, Law.ex_sub]
  -- Each examination uses up one of the `j`, or one of the waiting deferred queries.
  suffices all : ∀ t j (S : State σ), S.Listening p i ε → j ≤ N → S.board.prog.card + j ≤ k → S.waiting.card + j < t →
      Wins S (t * (k + (σ.Λ + 1)) + b) (bound j S) by
    refine (all (k + 1) N S h le_rfl few (by have := h.card_waiting_le; omega)).mono le_rfl ?_
    have : 0 ≤ S.exposed p := Law.ex_nonneg _ _ fun _ => Nat.cast_nonneg _
    simp only [bound]; gcongr; linarith
  intro t
  induction t with
  | zero => omega
  | succ t ih =>
  intro j S h le few time
  have room := h.proper.exposed_le p
  have hΓ := div_nonneg S.Γ_nonneg hθ.le
  obtain _ | j := j
  · -- With no examination left she gives up, and the bound is at least 1.
    have : 1 ≤ (σ.n - S.exposed p + η * N) / (η * N) := (le_div_iff₀ scale).2 (by linarith)
    exact (wins_half S _).mono le_rfl (by simp only [bound, Nat.cast_zero, sub_zero]; linarith)
  have price : S.board.prog.card + (σ.Λ + 1) + (t * (k + (σ.Λ + 1)) + b) ≤ (t + 1) * (k + (σ.Λ + 1)) + b := by
    rw [Nat.succ_mul]; omega
  by_cases claimed : ∃ q ∈ S.board.deferred, θ < (S.law p).pr (S.board.Claims · q)
  · -- She examines a deferred query.
    obtain ⟨q, deferred, heavy⟩ := claimed
    obtain ⟨μ, leads, next, gain⟩ := h.examine_deferred nonneg hθ deferred heavy
    refine (leads _ (bound (j + 1)) fun S' mem => ?_).mono price ?_
    · obtain ⟨h', prog, fewer⟩ := next S' mem
      exact ih _ S' h' le (by omega) (by omega)
    · have : (σ.n - μ.ex (·.exposed p) + η * (N - (j + 1 : ℕ))) / (η * N) ≤
          (σ.n - S.exposed p + η * (N - (j + 1 : ℕ))) / (η * N) := by gcongr
      rw [mean]; simp only [bound]; linarith
  by_cases light : S.Light p η
  · -- Nothing is heavy, and she stops.
    refine (done S h (by omega) light (by simpa using claimed)).mono (Nat.le_add_left _ _) ?_
    have left : (0 : ℝ) ≤ N - (j + 1 : ℕ) := sub_nonneg.2 (Nat.cast_le.2 le)
    have := div_nonneg (add_nonneg (sub_nonneg.2 room) (mul_nonneg hη.le left)) scale.le
    have := mul_nonneg (Nat.cast_nonneg (j + 1)) hrisk
    simp only [bound]; linarith
  -- She examines a heavy query.
  obtain ⟨q, free, heavy⟩ : ∃ q ∉ S.board.deferred, η < S.weight p q := by simpa [Light] using light
  obtain ⟨μ, leads, next, common, gain⟩ := h.examine_heavy nonneg hη free heavy
  refine (leads _ (bound j) fun S' mem => ?_).mono price ?_
  · obtain ⟨h', prog, fewer⟩ := next S' mem
    exact ih _ S' h' (by omega) (by omega) (by omega)
  · have paid := div_le_div_of_nonneg_right common hθ.le
    have : (σ.n - μ.ex (·.exposed p) + η * (N - j)) / (η * N) ≤ (σ.n - S.exposed p + η * (N - (j + 1))) / (η * N) :=
      div_le_div_of_nonneg_right (by linarith) scale.le
    rw [mean]; simp only [bound]; push_cast; linarith

end State

end Garbling.Blind
