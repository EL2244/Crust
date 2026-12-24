import Garbling.Blind.Decoupling.Symmetry
import Garbling.Blind.Decoupling.Indicators

/-!
# The learner is usually finished

Each probe has a fair chance of publishing an entry of the real views, and these have only `2n` entries. So there are
few probes in all, as in Lemma A.12, and few learning phases use up their allowance.
-/

noncomputable section
namespace Garbling.Blind.Crowd
open Classical

variable {K : Crowd} {t n : ℕ} {ω : K.Sample}

/-- A learner that is finished learns nothing until the next opening. -/
theorem record_succ_of_finished (h : (K.record t ω).Finished) (closed : ∀ k, K.IsOpen (t + 1) k → K.IsOpen t k) :
    K.record (t + 1) ω = K.record t ω := by
  have idle {ω' : K.Sample} (same : K.record t ω' = K.record t ω) : (K.record t ω).nextPub ω' = (K.record t ω).pub := by
    rw [Record.nextPub_eq, show (K.record t ω).probe = none from h, ← same]
    simpa using (pub_record t ω').symm
  rw [record, extend, idle rfl]
  refine congrArg (Record.mk _) (funext fun ω' => propext (and_iff_left_of_imp fun fits => ?_))
  exact ⟨idle (fits_iff.1 fits), fun k hk => eq_of_isOpen (fits_iff.1 fits) (closed k hk)⟩

/-- So it is still finished at the end of the phase. -/
theorem finished_time {s j : ℕ} (le : j ≤ K.N) (h : (K.record (s * (K.N + 1) + j) ω).Finished) :
    (K.record (K.time s) ω).Finished := by
  suffices ∀ i, j ≤ i → i ≤ K.N → (K.record (s * (K.N + 1) + i) ω).Finished from this _ le le_rfl
  intro i ji
  induction ji with
  | refl => exact fun _ => h
  | @step i _ ih =>
    intro lt
    have ih := ih (Nat.le_of_succ_le lt)
    rwa [Nat.succ_eq_add_one, ← Nat.add_assoc, record_succ_of_finished ih]
    refine fun k ⟨u, e, hu⟩ => ⟨u, e, ?_⟩
    have : (u + 1 : ℕ) < s + 1 := Nat.lt_of_mul_lt_mul_right (a := K.N + 1) (by rw [Nat.add_mul s]; omega)
    exact (Nat.mul_le_mul_right _ (Nat.le_of_lt_succ this)).trans (Nat.le_add_right _ _)

variable (K) in
/-- The number of entries of a party's real view that have been published by the time `t`. -/
def found (t : ℕ) (p : Party) (ω : K.Sample) : ℝ := ((K.list (ω.1 (K.real p))).keys ∩ (K.record t ω).pub.keys).card

variable (K) in
/-- The expected number of published entries in the two real views. -/
def progress (t : ℕ) : ℝ := ∑ p, K.sample.ex (K.found t p)

theorem progress_nonneg (t : ℕ) : 0 ≤ K.progress t :=
  Finset.sum_nonneg fun _ _ => K.sample.ex_nonneg _ fun _ => Nat.cast_nonneg _

theorem progress_le (short : ∀ p, ∀ w ∈ (K.law p).support, (K.list w).keys.card ≤ n) (t : ℕ) :
    K.progress t ≤ 2 * n := by
  have each (p : Party) : K.sample.ex (K.found t p) ≤ n := K.sample.ex_le_const_support fun ω hω =>
    Nat.cast_le.2 ((Finset.card_le_card Finset.inter_subset_left).trans (short p _ (mem_support_seat hω (K.real p))))
  rw [progress, Party.sum_eq .alice, two_mul]
  exact add_le_add (each _) (each _)

/-- The next probe finds an unpublished entry of the view. -/
def Record.Scores (R : K.Record) (w : K.View) : Prop := ∃ r, R.probe = some r ∧ R.Hits r w

theorem found_succ (t : ℕ) (p : Party) (ω : K.Sample) :
    K.found t p ω + indicator ((K.record t ω).Scores (ω.1 (K.real p))) ≤ K.found (t + 1) p ω := by
  have sub := Finset.inter_subset_inter_left (s := (K.list (ω.1 (K.real p))).keys) (pub_mono (ω := ω) t.le_succ)
  simp only [found, indicator]
  split_ifs with h
  · obtain ⟨r, hr, q, a, get, finds, new⟩ := h
    refine mod_cast Nat.succ_le_of_lt (Finset.card_lt_card ⟨sub, fun back => new (Finset.mem_inter.1 (back ?_)).2⟩)
    exact Finset.mem_inter.2 ⟨Finmap.mem_of_lookup_eq_some get,
      mem_pub_succ.2 (.inr ⟨r, hr, mem_exposed.2 (.inr ⟨a, ⟨_, get⟩, finds⟩)⟩)⟩
  · rw [add_zero]; exact mod_cast Finset.card_le_card sub

/-- A probe is made only if it is likely to score against one of the parties. -/
theorem Record.scores_often (R : K.Record) :
    K.threshold * indicator (¬R.Finished) ≤ ∑ p, (R.posterior p).pr R.Scores := by
  by_cases finished : R.Finished
  · rw [indicator_neg (not_not.2 finished), mul_zero]
    exact Finset.sum_nonneg fun _ _ => Law.pr_nonneg _ _
  obtain ⟨r, chosen⟩ := Option.ne_none_iff_exists'.1 finished
  obtain ⟨p, lt⟩ := of_first_eq_some chosen
  rw [indicator_pos finished, mul_one, Party.sum_eq p]
  exact (lt.le.trans (Law.pr_mono _ fun _ hits => ⟨r, chosen, hits⟩)).trans (le_add_of_nonneg_right (Law.pr_nonneg _ _))

/-- A learner that is not finished makes progress. -/
theorem progress_succ (t : ℕ) :
    K.progress t + K.threshold * K.sample.pr (fun ω => ¬(K.record t ω).Finished) ≤ K.progress (t + 1) := by
  have likely := K.sample.ex_mono fun ω => (K.record t ω).scores_often
  have gain := Finset.sum_le_sum fun p (_ : p ∈ Finset.univ) => K.sample.ex_mono (found_succ t p)
  rw [Law.ex_const_mul, ex_indicator, Law.ex_sum] at likely
  simp only [Law.ex_add, Finset.sum_add_distrib] at gain
  refine (add_le_add le_rfl (likely.trans_eq (Finset.sum_congr rfl fun p _ => ?_))).trans gain
  exact ex_posterior t p fun R w => indicator (R.Scores w)

/-- A phase that ends unfinished was unfinished at each of its `N + 1` probes. -/
theorem progress_phase (s : ℕ) :
    K.progress (s * (K.N + 1)) + (K.N + 1) * (K.threshold * K.sample.pr fun ω => ¬(K.record (K.time s) ω).Finished) ≤
      K.progress ((s + 1) * (K.N + 1)) := by
  have part (j : ℕ) (le : j ≤ K.N + 1) :
      K.progress (s * (K.N + 1)) + j * (K.threshold * K.sample.pr fun ω => ¬(K.record (K.time s) ω).Finished) ≤
        K.progress (s * (K.N + 1) + j) := by
    induction j with
    | zero => simp
    | succ j ih =>
      have := mul_le_mul_of_nonneg_left
        (K.sample.pr_mono fun ω => mt (finished_time (ω := ω) (s := s) (Nat.le_of_succ_le_succ le))) K.threshold_pos.le
      push_cast
      rw [← Nat.add_assoc]
      linarith [ih (Nat.le_of_succ_le le), progress_succ (K := K) (s * (K.N + 1) + j)]
  rw [Nat.succ_mul]
  exact_mod_cast part _ le_rfl

/-- **The learner is unlikely to stop unfinished.** -/
theorem pr_unfinished_le (short : ∀ p, ∀ w ∈ (K.law p).support, (K.list w).keys.card ≤ n) (probes : 0 < K.N) :
    (K.runs.pr fun r => ¬r.final.Finished) ≤ 2 * n / (K.N * K.threshold) / K.M := by
  have pos := K.threshold_pos
  have phases (m : ℕ) : (K.N + 1) * K.threshold *
      ∑ s ∈ Finset.range m, K.sample.pr (fun ω => ¬(K.record (K.time s) ω).Finished) ≤ K.progress (m * (K.N + 1)) := by
    induction m with
    | zero => simpa using progress_nonneg (K := K) 0
    | succ m ih => rw [Finset.sum_range_succ]; linarith [progress_phase (K := K) m]
  have few := (phases K.M).trans (progress_le short _)
  rw [Finset.sum_range] at few
  rw [Law.pr_prod, ex_unif, Fintype.card_fin]
  refine div_le_div_of_nonneg_right ((le_div_iff₀' (mul_pos (Nat.cast_pos.2 probes) pos)).2 (le_trans ?_ few))
    (Nat.cast_nonneg _)
  exact mul_le_mul_of_nonneg_right (by linarith) (Finset.sum_nonneg fun _ _ => Law.pr_nonneg _ _)

end Garbling.Blind.Crowd
