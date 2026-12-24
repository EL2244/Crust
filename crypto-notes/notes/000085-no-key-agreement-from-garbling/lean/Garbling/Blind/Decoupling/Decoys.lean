import Garbling.Blind.Decoupling.Pinning
import Garbling.Blind.Decoupling.SmallSets
import Garbling.Blind.Decoupling.Sparse
import Garbling.Blind.Holding

/-!
# The crowd of a state

Here garbling comes back into the picture. The views are drawn from the two laws of a state. The real views take two of
the seats, and decoys take all the others. As in (D2), the learner looks up plain queries that are not deferred, and
tests doubletons.
-/

noncomputable section
namespace Garbling.Blind
open Classical

variable {σ : Setting}

/-- The two operations of a learning phase. -/
inductive Probe
  /-- Publish the query. -/
  | look (q : Query)
  /-- Publish the private circuits that both garbled pairs match. -/
  | test (e e' : GarbledPair)

/-- A query that is looked up is published even if no view lists it. -/
def Probe.asks : Probe → Finset Query
  | look q => {q}
  | test _ _ => ∅

/-- The probe publishes this entry, if some view lists it. -/
def Probe.Finds : Probe → Query → Answer → Prop
  | look q, q', _ => q' = q
  | test e e', q, a => e ≠ e' ∧ ∃ z, q = .garble z ∧ e.Matches z a ∧ e'.Matches z a

namespace Board
variable (B : Board σ) (w : View σ)

/-- The query may be published in a decoupling step. -/
def Learnable (q : Query) : Prop := B.Plain q ∧ q ∉ B.deferred ∧ q ∉ B.pub

/-- The part of a private list that may be published. -/
def learnable : Entries := .of (w.list.overlay fun _ => .error) (w.list.keys.filter B.Learnable)

/-- The view holds the query, and it is not deferred. -/
def Carries (q : Query) : Prop := B.Holds w q ∧ q ∉ B.deferred

variable {B w} {q : Query} {a : Answer}

theorem mem_learnable : q ∈ B.learnable w ↔ q ∈ w.list ∧ B.Learnable q := by simp [learnable]

theorem lookup_learnable : (B.learnable w).lookup q = some a ↔ w.list.lookup q = some a ∧ B.Learnable q := by
  rw [learnable, Entries.lookup_of_eq_some, Finset.mem_filter]
  exact ⟨fun ⟨h, e⟩ => ⟨e ▸ Entries.lookup_eq_overlay h.1 _, h.2⟩,
    fun h => ⟨⟨Finmap.mem_of_lookup_eq_some h.1, h.2⟩, Entries.overlay_of_lookup h.1⟩⟩

theorem Learnable.not_public (h : B.Learnable q) : ¬B.Public q := h.1.public_iff.not.2 h.2.2

theorem carries_of_learnable (h : q ∈ B.learnable w) : B.Carries w q :=
  have h := mem_learnable.1 h
  ⟨⟨h.2.not_public, .inl h.1⟩, h.2.2.1⟩

theorem Proper.learnable_garble (h : B.Proper) {z : LabeledCircuit} (secret : .garble z ∉ B.pub) :
    B.Learnable (.garble z) :=
  ⟨plain_of_isPlain (by simp), h.not_deferred (by simp), secret⟩

end Board

namespace State
variable (S : State σ) (P : Seating)

/-- The crowd of the state `S`, with the sizes `P`. -/
abbrev crowd : Crowd where
  toSeating := P
  View := View σ
  Probe := Probe
  law := S.law
  queries := queriesUpTo σ.L
  list := S.board.learnable
  asks := Probe.asks
  finds := Probe.Finds

/-- The state that a record leads to. Its views are independent, which is the resampling (D5). -/
def learn (R : (S.crowd P).Record) : State σ := ⟨S.board.publish R.pub, R.posterior⟩

variable {S P} {R : (S.crowd P).Record} {q : Query} {e e' : GarbledPair} {ε : ℝ}

/-! ## The crowd is sparse, and its lists are short -/

theorem sparse_of_light (light : ∀ p, S.Light p ε) (nonneg : 0 ≤ ε) :
    (S.crowd P).Sparse S.board.Carries ε := fun p q => by
  by_cases deferred : q ∈ S.board.deferred
  · exact (Law.pr_eq_zero _ fun _ h => h.2 deferred).trans_le nonneg
  · exact (Law.pr_mono _ fun _ => And.left).trans (light p q deferred)

theorem Proper.carries_short (proper : S.Proper) (p : Party) (w : View σ) (mem : w ∈ (S.law p).support) (q : Query)
    (h : S.board.Carries w q) : q ∈ queriesUpTo σ.n :=
  mem_queriesUpTo.2 (h.1.length_le proper.board (proper.views p w mem))

theorem Proper.card_learnable_le (proper : S.Proper) (p : Party) (w : View σ) (mem : w ∈ (S.law p).support) :
    (S.board.learnable w).keys.card ≤ σ.n :=
  (Finset.card_le_card fun _ h => (Board.mem_learnable.1 h).1).trans (proper.views p w mem).card_le

/-- A private list can be described with `O(n²)` bits. -/
theorem Proper.listEntropy (proper : S.Proper) (large : 2 ≤ σ.n) : (S.crowd P).ListEntropy (10 * σ.n ^ 2) := fun p => by
  obtain ⟨answers, few, all⟩ := exists_short_answers σ.n
  let graph (w : View σ) := (S.board.learnable w).entries.toFinset
  have mem_graph (w : View σ) (q a) : ⟨q, a⟩ ∈ graph w ↔ (S.board.learnable w).lookup q = some a :=
    Multiset.mem_toFinset.trans Finmap.lookup_eq_some_iff.symm
  refine ((S.law p).entropy_map_mono _ graph fun w _ w' _ e => Finmap.ext_lookup fun q => Option.ext fun a => ?_).trans
    ((entropy_small_set _ graph ((queriesUpTo σ.n).sigma fun _ => answers) (z := σ.n) (b := 10 * σ.n) ?_ fun w mem =>
      ⟨fun ⟨q, a⟩ h => ?_, le_trans ?_ (proper.card_learnable_le p w mem)⟩).trans (by push_cast; linarith))
  · exact (mem_graph w q a).symm.trans (e ▸ mem_graph w' q a)
  · rw [Finset.card_sigma, Finset.sum_const, smul_eq_mul]
    refine (Nat.mul_le_mul (card_queriesUpTo_le _) few).trans_lt ?_
    rw [← Nat.pow_add]
    exact Nat.pow_lt_pow_right (by norm_num) (by omega)
  · have short := (proper.views p w mem).short q a (Board.lookup_learnable.1 ((mem_graph w q a).1 h)).1
    exact Finset.mem_sigma.2 ⟨mem_queriesUpTo.2 short.1, all a short.2⟩
  · exact (Multiset.toFinset_card_le _).trans (Multiset.card_map Sigma.fst _).ge

/-! ## The learner publishes only what it may -/

/-- A probe is made only if it finds an entry of some possible view. -/
theorem Proper.exists_finds (proper : S.Proper) {r : Probe} (h : R.probe = some r) :
    ∃ q a, r.Finds q a ∧ S.board.Learnable q ∧ q.length ≤ σ.n := by
  obtain ⟨p, lt⟩ := of_first_eq_some h
  obtain ⟨w, mem, q, a, get, finds, -⟩ := Law.pr_pos_iff.1 (P.threshold_pos.trans lt)
  have get := Board.lookup_learnable.1 get
  exact ⟨q, a, finds, get.2, ((proper.views p w (Crowd.support_posterior mem)).short q a get.1).1⟩

theorem Proper.of_look (proper : S.Proper) (h : R.probe = some (.look q)) :
    S.board.Learnable q ∧ q.length ≤ σ.n := by
  obtain ⟨_, _, rfl, found⟩ := proper.exists_finds h
  exact found

theorem Proper.of_test (proper : S.Proper) (h : R.probe = some (.test e e')) :
    e.shape.Large σ.x ∧ (Query.eval e).length ≤ σ.n ∧ (Query.eval e').length ≤ σ.n := by
  obtain ⟨_, _, ⟨-, z, rfl, m, m'⟩, learnable, short⟩ := proper.exists_finds h
  exact ⟨m.shape_eq ▸ by_contra fun small => learnable.2.2 (proper.board.small z small), m.length_eq.trans_le short,
    m'.length_eq.trans_le short⟩

theorem Proper.learnable_of_published (proper : S.Proper) {t : ℕ} {ω : (S.crowd P).Sample}
    (h : q ∈ ((S.crowd P).record t ω).pub) : S.board.Learnable q := by
  induction t with
  | zero => simp [Crowd.record] at h
  | succ t ih =>
    rcases Crowd.mem_pub_succ.1 h with old | ⟨r, hr, new⟩
    · exact ih old
    rcases Crowd.mem_exposed.1 new with asked | ⟨a, ⟨k, get⟩, -⟩
    · cases r with
      | look q' => exact Finset.mem_singleton.1 asked ▸ (proper.of_look hr).1
      | test => exact absurd asked (Finset.notMem_empty q)
    · exact (Board.lookup_learnable.1 get).2

theorem Proper.learn (proper : S.Proper) (t : ℕ) (ω : (S.crowd P).Sample) :
    (S.learn P ((S.crowd P).record t ω)).Proper :=
  ⟨proper.board.publish fun _ h => (proper.learnable_of_published h).1,
    fun p w h => (proper.views p w (Crowd.support_posterior (K := S.crowd P) h)).publish _⟩

end State
end Garbling.Blind
