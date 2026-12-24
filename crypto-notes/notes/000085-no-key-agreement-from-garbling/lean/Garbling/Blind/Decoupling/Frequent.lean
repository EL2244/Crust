import Garbling.Blind.Decoupling.Continuation
import Garbling.Blind.Decoupling.Pinning
import Garbling.Blind.Decoupling.SmallSets
import Garbling.Blind.Decoupling.Stopping

/-!
# The frequent queries (Lemma A.20(b))

A continuation that meets the list of a third view may be led astray by it, and we will discard it if it does so at a
*frequent* query, one that many continuations make. The frequent queries in the lists of the unwatched views are the
paper's set `Z`. The paper forms this set once, when the learner has stopped. For us a query that is frequent at some
moment stays so. By Doob's inequality there are few all the same, and so their whole history is side information of
little entropy.
-/

noncomputable section
namespace Garbling.Blind.Crowd.Continuation
open Classical

variable {K : Crowd} (C : K.Continuation)

/-- The expected number of continuations that make `q`, given the views and the entries that the learner has read. -/
def frequency (s : ℕ) (ω : K.Sample) (q : Query) : ℝ := ∑ c, K.table.pr fun H => q ∈ C.made c (K.redraw (K.time s) ω H)

variable (K) in
/-- The queries that the unwatched views list. -/
def others (v : K.Seat → K.View) : Finset Query :=
  (Finset.univ.filter fun k : K.Seat => k.2.isRight).biUnion fun k => (K.list (v k)).keys

/-- The queries that an unwatched view lists and that have been frequent at one of the moments up to `s`. -/
def frequent (s : ℕ) (ω : K.Sample) : Finset Query := (others K ω.1).filter fun q => ∃ s' ≤ s, C.τ ≤ C.frequency s' ω q

/-- The queries at which a continuation is discarded: the frequent ones, or all if too many are frequent. -/
def Discards (s : ℕ) (ω : K.Sample) (q : Query) : Prop := C.cap < (C.frequent s ω).card ∨ q ∈ C.frequent s ω

variable {C} {s : ℕ} {ω : K.Sample} {q : Query}

theorem mem_others {v : K.Seat → K.View} : q ∈ others K v ↔ ∃ k : K.Seat, k.2.isRight ∧ q ∈ K.list (v k) := by
  simp only [others, Finset.mem_biUnion, Finset.mem_filter_univ, Finmap.mem_keys]

theorem mem_frequent : q ∈ C.frequent s ω ↔ q ∈ others K ω.1 ∧ ∃ s' ≤ s, C.τ ≤ C.frequency s' ω q := by
  simp only [frequent, Finset.mem_filter]

theorem frequent_mono : Monotone C.frequent := fun _ _ le _ _ h =>
  mem_frequent.2 ((mem_frequent.1 h).imp_right (Exists.imp fun _ h => ⟨h.1.trans le, h.2⟩))

/-- A continuation that makes a query of an unwatched list is in contact with a third view. -/
theorem contact_of_mem_others {c : Fin K.d × Fin K.d} (made : q ∈ C.made c ω) (other : q ∈ others K ω.1) :
    C.Contact c ω :=
  let ⟨k, right, mem⟩ := mem_others.1 other
  ⟨k, foreign_of_isRight right, q, made, C.listed _ _ mem⟩

variable (C)

/-- For fixed views the frequency of a query is a martingale, so it rarely rises far above its starting value. -/
theorem pr_frequency_ge_le (s : ℕ) (v : K.Seat → K.View) (q : Query) :
    (K.table.pr fun H => ∃ s' ≤ s, C.τ ≤ C.frequency s' (v, H) q) ≤
      (∑ c, K.table.pr fun H => q ∈ C.made c (v, H)) / C.τ := by
  have doob := pr_ever_large_le (mode := .blind) (s := K.queries) (read := fun s H => K.read (K.time s) (v, H))
    (fun s H H' h => have e := (reads_record (K.time s) v H H' h).2; ⟨e, e⟩) (fun _ _ le _ => read_mono (time_mono le))
    (f := fun H => ∑ c, indicator (q ∈ C.made c (v, H))) (fun _ => Finset.sum_nonneg fun _ _ => indicator_nonneg _)
    C.τ_pos s
  simp only [Law.ex_sum, ex_indicator] at doob
  exact doob

/-- A continuation makes at most `n` queries of the unwatched lists, and none unless it is in contact with one. -/
theorem sum_others_le (v : K.Seat → K.View) (c : Fin K.d × Fin K.d) :
    ∑ q ∈ others K v, K.table.pr (fun H => q ∈ C.made c (v, H)) ≤ C.n * K.table.pr fun H => C.Contact c (v, H) := by
  rw [← K.table.ex_card_filter (others K v) fun q H => q ∈ C.made c (v, H), Law.pr_eq, ← Law.ex_const_mul]
  refine Law.ex_mono _ fun H => ?_
  split_ifs with h
  · rw [mul_one]
    exact Nat.cast_le.2 ((Finset.card_le_card fun _ h => (Finset.mem_filter.1 h).2).trans (C.small _ _ _))
  · rw [Finset.filter_eq_empty_iff.2 fun q other made => h (contact_of_mem_others made other)]
    simp

/-- There are few frequent queries on average. -/
theorem ex_card_frequent_le (s : ℕ) :
    (K.sample.ex fun ω => (C.frequent s ω).card) ≤ K.d ^ 2 * (C.n * C.contact) / C.τ := by
  have given (v : K.Seat → K.View) : (K.table.ex fun H => (C.frequent s (v, H)).card) ≤
      (∑ c, C.n * K.table.pr fun H => C.Contact c (v, H)) / C.τ := by
    refine (K.table.ex_card_filter (others K v) fun q H => ∃ s' ≤ s, C.τ ≤ C.frequency s' (v, H) q).le.trans
      ((Finset.sum_le_sum fun q _ => C.pr_frequency_ge_le s v q).trans ?_)
    rw [← Finset.sum_div, Finset.sum_comm]
    exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun c _ => C.sum_others_le v c) C.τ_pos.le
  refine (K.views.ex_mono given).trans ?_
  rw [Law.ex_div_const, Law.ex_sum]
  refine div_le_div_of_nonneg_right (sum_pairs_le fun c => ?_) C.τ_pos.le
  rw [Law.ex_const_mul]
  exact mul_le_mul_of_nonneg_left (C.pr_contact_le c) (Nat.cast_nonneg _)

/-- So there are rarely too many. -/
theorem pr_overflow_le (pos : 0 < C.cap) (s : ℕ) :
    (K.sample.pr fun ω => C.cap < (C.frequent s ω).card) ≤ K.d ^ 2 * (C.n * C.contact) / C.τ / C.cap := calc
  _ ≤ K.sample.pr fun ω => (C.cap : ℝ) < (C.frequent s ω).card := K.sample.pr_mono fun _ h => Nat.cast_lt.2 h
  _ ≤ (K.sample.ex fun ω => (C.frequent s ω).card) / C.cap :=
    K.sample.pr_gt_le (fun _ => Nat.cast_nonneg _) (Nat.cast_pos.2 pos)
  _ ≤ _ := div_le_div_of_nonneg_right (C.ex_card_frequent_le s) (Nat.cast_nonneg _)

/-- The frequent queries do not tell a hidden view from the one that is opened next. -/
theorem frequent_swap (s : Fin K.M) (p : Party) (g : Fin K.G) (ω : K.Sample) :
    C.frequent s (swap (K.hidden p g) (K.opened p s) ω) = C.frequent s ω := by
  have right (k : K.Seat) : (Equiv.swap (K.hidden p g) (K.opened p s) k).2.isRight = k.2.isRight :=
    Equiv.apply_swap_eq_self (v := fun k : K.Seat => k.2.isRight) (by rfl) k
  ext q
  simp only [mem_frequent, mem_others]
  refine and_congr ⟨fun ⟨k, r, h⟩ => ⟨_, (right k).trans r, h⟩,
      fun ⟨k, r, h⟩ => ⟨_, (right k).trans r, by simpa [swap] using h⟩⟩
    (exists_congr fun s' => and_congr_right fun le => ?_)
  have closed : ¬K.IsOpen (K.time s') (K.opened p s) := isOpen_opened.not.2 (not_lt.2 (time_mono le))
  have read : K.read (K.time s') (swap (K.hidden p g) (K.opened p s) ω) = K.read (K.time s') ω :=
    Finset.ext fun _ => by simp only [mem_read, record_swap not_isOpen_hidden closed, lists_swap]
  have watched (p' : Party) (i : Fin K.d) :
      (swap (K.hidden p g) (K.opened p s) ω).1 (K.watched p' i) = ω.1 (K.watched p' i) :=
    swap_of_ne (by simp) (by simp)
  simp only [frequency, made, run, watch, redraw, watched]
  rw [read]
  rfl

/-- **Lemma A.20(b).** The history of the frequent queries has little entropy. -/
theorem sideInfo {U : Finset Query} (within : ∀ p, ∀ w ∈ (K.law p).support, ∀ q, C.X w q → q ∈ U) {b : ℕ}
    (bits : (U.card + 1) * K.M < 2 ^ b) : K.SideInfo C.Discards ((C.cap + 1) * b) where
  symm s p g ω := by funext q; simp only [Discards, frequent_swap]
  entropy_le := by
    refine entropy_capped_set K.sample C.frequent C.cap bits frequent_mono fun ω possible s q h => ?_
    obtain ⟨k, -, mem⟩ := mem_others.1 (mem_frequent.1 h).1
    exact within _ _ (mem_support_seat possible k) q (C.listed _ _ mem)

end Garbling.Blind.Crowd.Continuation
