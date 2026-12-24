import Garbling.Blind.Entries
import Garbling.Common.Tables

/-!
# Hiding two views in a crowd

This is (D1) and (D2) of Appendix A.2, with garbling left out of the picture. Many independent views of each party take
their seats, and a table is overwritten with their lists. A learner, who does not know the views, probes the result
wherever a view is likely to have an entry that is not yet published. Every so often one view of each party is opened,
and the learner stops after a random number of openings.

There are two differences from the paper. If two views list the same query, the paper aborts both, while we let a fixed
rule choose among their answers, which is just as symmetric. And a learning phase has a fixed number of probes, so that
it may end unfinished.
-/

noncomputable section
namespace Garbling.Blind
open Classical

/-- The sizes of a crowd. The paper's `M` is `d + G + M` here, and its `M'` is our `M`. -/
structure Seating where
  /-- Each party has `d` seats that the analysis watches, `G` more that stay hidden, and `M` that are opened in turn. -/
  (d G M : ℕ)
  [watched_pos : NeZero d]
  [hidden_pos : NeZero G]
  [opened_pos : NeZero M]
  /-- There is an opening after every `N + 1` probes. -/
  N : ℕ
  /-- A probe is worth making if it has more than this chance of finding something new in a given view. -/
  threshold : ℝ
  threshold_pos : 0 < threshold

attribute [instance] Seating.watched_pos Seating.hidden_pos Seating.opened_pos

/-- The laws from which the views are drawn, and the ways in which the learner can probe their lists. -/
structure Crowd extends Seating where
  (View Probe : Type)
  law : Party → Law View
  /-- The queries on which the table is random. -/
  queries : Finset Query
  /-- The entries of a view that may be published. -/
  list : View → Entries
  /-- The queries that a probe publishes in any case. -/
  asks : Probe → Finset Query
  /-- The entries that a probe publishes if some view lists them. -/
  finds : Probe → Query → Answer → Prop

namespace Crowd
variable (K : Crowd)

/-- A seat belongs to a party, and is watched, hidden, or due to be opened. The learner treats the first two kinds
alike, and they differ only in the analysis. -/
abbrev Seat : Type := Party × (Fin K.d ⊕ Fin K.G ⊕ Fin K.M)

abbrev watched (p : Party) (i : Fin K.d) : K.Seat := (p, .inl i)
abbrev hidden (p : Party) (g : Fin K.G) : K.Seat := (p, .inr (.inl g))
abbrev opened (p : Party) (u : Fin K.M) : K.Seat := (p, .inr (.inr u))

/-- The seat of a party's real view. -/
abbrev real (p : Party) : K.Seat := K.watched p 0

/-- All the views, and the table. -/
abbrev Sample : Type := (K.Seat → K.View) × Table

abbrev table : Law Table := tableOn .blind K.queries

/-- The views in the seats are independent, of one another and of the table. -/
abbrev views : Law (K.Seat → K.View) := Law.pi fun k => K.law k.1

abbrev sample : Law K.Sample := K.views.prod K.table

/-- The watched views, which are the paper's `Y`. -/
def watch (ω : K.Sample) (i : Party × Fin K.d) : K.View := ω.1 (K.watched i.1 i.2)

/-- Some view lists `q` with the answer `a`. -/
def Lists (v : K.Seat → K.View) (q : Query) (a : Answer) : Prop := ∃ k, (K.list (v k)).lookup q = some a

/-- The table, overwritten with all the lists. -/
def merged (ω : K.Sample) : Table := fun q => (first (K.Lists ω.1 q)).getD (ω.2 q)

/-- The queries that a probe publishes. -/
def exposed (v : K.Seat → K.View) (r : K.Probe) : Finset Query :=
  K.asks r ∪ (Finset.univ.biUnion fun k => (K.list (v k)).keys).filter fun q => ∃ a, K.Lists v q a ∧ K.finds r q a

/-- The seat has been opened by the time `t`. -/
def IsOpen (t : ℕ) (k : K.Seat) : Prop := ∃ u : Fin K.M, k.2 = .inr (.inr u) ∧ (u + 1) * (K.N + 1) ≤ t

/-! ## The learner -/

/-- What the learner has: the published entries, and the samples that fit all that it has seen. -/
structure Record where
  pub : Entries
  fits : K.Sample → Prop

namespace Record
variable {K}

/-- The law of a party's view, given the record. -/
def posterior (R : K.Record) (p : Party) : Law K.View := (K.sample.cond R.fits).map fun ω => ω.1 (K.real p)

/-- The probe finds an unpublished entry of the view. -/
def Hits (R : K.Record) (r : K.Probe) (w : K.View) : Prop :=
  ∃ q a, (K.list w).lookup q = some a ∧ K.finds r q a ∧ q ∉ R.pub

/-- The next probe, if one is worth making. -/
def probe (R : K.Record) : Option K.Probe := first fun r => ∃ p, K.threshold < (R.posterior p).pr (R.Hits r)

/-- Nothing is left to learn. -/
def Finished (R : K.Record) : Prop := R.probe = none

/-- The published entries after the next probe. -/
def nextPub (R : K.Record) (ω : K.Sample) : Entries := .of (K.merged ω) (R.pub.keys ∪ R.probe.elim ∅ (K.exposed ω.1))

theorem nextPub_eq (R : K.Record) (ω : K.Sample) :
    R.nextPub ω = .of (K.merged ω) (R.pub.keys ∪ R.probe.elim ∅ (K.exposed ω.1)) := rfl

end Record

/-- The record after the learner has seen the entries `pub`, and the views of `v` that are open at the time `t + 1`. -/
def extend (t : ℕ) (R : K.Record) (pub : Entries) (v : K.Seat → K.View) : K.Record :=
  ⟨pub, fun ω => R.fits ω ∧ R.nextPub ω = pub ∧ ∀ k, K.IsOpen (t + 1) k → ω.1 k = v k⟩

/-- The record at the time `t`. -/
def record : ℕ → K.Sample → K.Record
  | 0, _ => ⟨∅, fun _ => True⟩
  | t + 1, ω => K.extend t (record t ω) ((record t ω).nextPub ω) ω.1

/-- The moment just before the opening number `s`. The learner stops at a random one of these. -/
def time (s : ℕ) : ℕ := s * (K.N + 1) + K.N

/-- The entries that the learner has read from the table. -/
def read (t : ℕ) (ω : K.Sample) : Finset Query := (K.record t ω).pub.keys.filter fun q => ∀ a, ¬K.Lists ω.1 q a

/-- The number of openings, and the sample. -/
abbrev Run : Type := Fin K.M × K.Sample

abbrev runs : Law K.Run := (unif (Fin K.M)).prod K.sample

/-- The record with which the learner stops, which is the paper's `F`. -/
abbrev Run.final {K : Crowd} (r : K.Run) : K.Record := K.record (K.time r.1) r.2

/-! ## First facts -/

variable {K} {t t' : ℕ} {ω ω' : K.Sample} {q : Query} {v : K.Seat → K.View} {R : K.Record}

theorem card_party : Fintype.card Party = 2 := rfl

theorem mem_exposed {r : K.Probe} : q ∈ K.exposed v r ↔ q ∈ K.asks r ∨ ∃ a, K.Lists v q a ∧ K.finds r q a := by
  simp only [exposed, Finset.mem_union, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ, true_and]
  exact or_congr_right (and_iff_right_of_imp fun ⟨_, ⟨k, h⟩, _⟩ => ⟨k, Finmap.mem_of_lookup_eq_some h⟩)

theorem mem_read : q ∈ K.read t ω ↔ q ∈ (K.record t ω).pub ∧ ∀ a, ¬K.Lists ω.1 q a := by simp [read]

theorem merged_of_unlisted (h : ∀ a, ¬K.Lists ω.1 q a) : K.merged ω q = ω.2 q := by
  simp [merged, first_eq_none.2 h]

theorem lists_merged {a : Answer} (h : K.Lists ω.1 q a) : K.Lists ω.1 q (K.merged ω q) := by
  unfold merged
  cases e : first (K.Lists ω.1 q) with
  | none => exact absurd h (first_eq_none.1 e a)
  | some b => exact of_first_eq_some e

theorem Record.Finished.le (h : R.Finished) (p : Party) (r : K.Probe) : (R.posterior p).pr (R.Hits r) ≤ K.threshold :=
  not_lt.1 fun lt => first_eq_none.1 h r ⟨p, lt⟩

theorem IsOpen.mono {k : K.Seat} (h : K.IsOpen t k) (le : t ≤ t') : K.IsOpen t' k :=
  h.imp fun _ h => ⟨h.1, h.2.trans le⟩

@[simp] theorem not_isOpen_watched {p : Party} {i : Fin K.d} : ¬K.IsOpen t (K.watched p i) := by simp [IsOpen]

@[simp] theorem not_isOpen_hidden {p : Party} {g : Fin K.G} : ¬K.IsOpen t (K.hidden p g) := by simp [IsOpen]

theorem isOpen_opened {p : Party} {u : Fin K.M} : K.IsOpen t (K.opened p u) ↔ K.time u < t := by
  simp only [IsOpen, time, Sum.inr.injEq, exists_eq_left', Nat.add_mul]
  omega

theorem time_mono {s s' : ℕ} (le : s ≤ s') : K.time s ≤ K.time s' := Nat.add_le_add_right (Nat.mul_le_mul_right _ le) _

/-- The published answers are those of the merged table. -/
theorem pub_record (t : ℕ) (ω : K.Sample) : (K.record t ω).pub = .of (K.merged ω) (K.record t ω).pub.keys := by
  cases t <;> simp [record, extend, Record.nextPub_eq]

theorem overlay_record (H : Table) :
    (K.record t ω).pub.overlay H q = if q ∈ (K.record t ω).pub then K.merged ω q else H q :=
  (congrArg (·.overlay H q) (pub_record t ω)).trans (by simp only [Entries.overlay_of, Finmap.mem_keys])

theorem mem_pub_succ : q ∈ (K.record (t + 1) ω).pub ↔
    q ∈ (K.record t ω).pub ∨ ∃ r, (K.record t ω).probe = some r ∧ q ∈ K.exposed ω.1 r := by
  refine Entries.mem_of.trans ?_
  cases (K.record t ω).probe <;> simp

theorem pub_mono : Monotone fun t => (K.record t ω).pub.keys :=
  monotone_nat_of_le_succ fun t _ h => (mem_pub_succ (t := t)).2 (.inl h)

theorem read_mono (le : t ≤ t') : K.read t ω ⊆ K.read t' ω := fun _ h =>
  mem_read.2 ⟨pub_mono le (mem_read.1 h).1, (mem_read.1 h).2⟩

/-! ## What the record depends on -/

theorem fits_self (t : ℕ) (ω : K.Sample) : (K.record t ω).fits ω := by
  induction t with
  | zero => trivial
  | succ t ih => exact ⟨ih, rfl, fun _ _ => rfl⟩

/-- The samples that fit a record are those that lead to it. -/
theorem fits_iff : (K.record t ω).fits ω' ↔ K.record t ω' = K.record t ω := by
  refine ⟨fun h => ?_, fun h => h ▸ fits_self t ω'⟩
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [record, extend, ih h.1, h.2.1]
    congr 1
    funext ω''
    exact propext (and_congr_right' (and_congr_right' (forall₂_congr fun k hk => by rw [h.2.2 k hk])))

theorem posterior_record (p : Party) :
    (K.record t ω).posterior p = (K.sample.cond (K.record t · = K.record t ω)).map fun ω => ω.1 (K.real p) := by
  rw [Record.posterior, show (K.record t ω).fits = (K.record t · = K.record t ω) from funext fun _ => propext fits_iff]

/-- The learner forgets nothing. -/
theorem record_of_le (le : t ≤ t') (h : K.record t' ω' = K.record t' ω) : K.record t ω' = K.record t ω := by
  induction le with
  | refl => exact h
  | step _ ih => exact ih (fits_iff.1 (fits_iff.2 h).1)

theorem eq_of_isOpen {k : K.Seat} (h : K.record t ω' = K.record t ω) (isOpen : K.IsOpen t k) : ω'.1 k = ω.1 k := by
  cases t with
  | zero => obtain ⟨u, -, le⟩ := isOpen; simp at le
  | succ t => exact (fits_iff.2 h).2.2 k isOpen

/-- The record depends only on which entries are listed, on the opened views and on the entries that were read. -/
theorem record_congr (lists : K.Lists ω'.1 = K.Lists ω.1) (opened : ∀ k, K.IsOpen t k → ω'.1 k = ω.1 k)
    (table : ∀ q ∈ K.read t ω, ω'.2 q = ω.2 q) : K.record t ω' = K.record t ω := by
  rw [← fits_iff]
  induction t with
  | zero => trivial
  | succ t ih =>
    refine ⟨ih (fun k h => opened k (h.mono t.le_succ)) fun q h => table q (read_mono t.le_succ h), ?_, opened⟩
    have same : K.exposed ω'.1 = K.exposed ω.1 := funext fun r => Finset.ext fun q => by simp only [mem_exposed, lists]
    simp only [Record.nextPub_eq, same]
    refine Entries.of_congr fun q mem => ?_
    simp only [merged, lists]
    cases e : first (K.Lists ω.1 q) with
    | none => exact table q (mem_read.2 ⟨Entries.mem_of.2 mem, first_eq_none.1 e⟩)
    | some a => rfl

/-! ## The rest of the table is fresh -/

theorem reads_record (t : ℕ) (v : K.Seat → K.View) : Reads (fun H => K.record t (v, H)) fun H => K.read t (v, H) := by
  intro H H' agree
  have same : K.record t (v, H') = K.record t (v, H) := record_congr rfl (fun _ _ => rfl) agree
  exact ⟨same, Finset.ext fun q => by simp only [mem_read, same]⟩

variable (K) in
/-- The sample in which the entries that have not been read are taken from `H`. -/
def redraw (t : ℕ) (ω : K.Sample) (H : Table) : K.Sample := (ω.1, (K.read t ω).piecewise ω.2 H)

@[simp] theorem redraw_fst (H : Table) : (K.redraw t ω H).1 = ω.1 := rfl

@[simp] theorem record_redraw (H : Table) : K.record t (K.redraw t ω H) = K.record t ω :=
  record_congr rfl (fun _ _ => rfl) fun _ h => ite_eq_left h

theorem overlay_redraw (H : Table) : (K.record t ω).pub.overlay (K.redraw t ω H).2 = (K.record t ω).pub.overlay H :=
  funext fun _ => Entries.overlay_congr fun h => ite_eq_right fun read => h (mem_read.1 read).1

/-- The entries that have not been read are fresh. -/
theorem ex_redraw (t : ℕ) (φ : K.Sample → ℝ) :
    (K.sample.ex fun ω => K.table.ex fun H => φ (K.redraw t ω H)) = K.sample.ex φ :=
  K.views.ex_congr fun v => (reads_record t v).ex_resample fun _ H => φ (v, H)

theorem pr_redraw (t : ℕ) (E : K.Sample → Prop) :
    (K.sample.ex fun ω => K.table.pr fun H => E (K.redraw t ω H)) = K.sample.pr E :=
  ex_redraw t fun ω => if E ω then 1 else 0

/-- The sample of a run, with the entries that the learner never reads taken from `H`. -/
abbrev Run.redraw (r : K.Run) (H : Table) : K.Sample := K.redraw (K.time r.1) r.2 H

variable (K) in
/-- The probability of an event that concerns a run and a fresh table. -/
def chance (E : K.Run → Table → Prop) : ℝ := K.runs.ex fun r => K.table.pr (E r)

theorem chance_redraw (E : K.Sample → Prop) : (K.chance fun r H => E (r.redraw H)) = K.sample.pr E :=
  ((unif (Fin K.M)).ex_congr fun s => pr_redraw (K.time s) E).trans (Law.ex_const _ _)

end Crowd
end Garbling.Blind
