import Garbling.Blind.Decoupling.Detours

/-!
# Few continuations go off track

This is the third detour, in which the published answers lead a continuation to an unpublished entry of a hidden view.
There are two bounds on the number of continuations that do so at one view. It is never more than `n τ`, because the
rest are discarded. And it is rarely positive at all, because the learner leaves only light entries unpublished and, by
pinning, a hidden view is no easier to predict than a fresh sample. We use the product of the two.
-/

noncomputable section
namespace Garbling.Blind.Crowd.Continuation
open Classical

variable {K : Crowd} (C : K.Continuation) {h : ℝ}

/-- The learner is finished, and the continuation goes off track at the seat `k` when the unread entries are those of
`H`. -/
def GoesOff (c : Fin K.d × Fin K.d) (k : K.Seat) (r : K.Run) (H : Table) : Prop :=
  r.final.Finished ∧ C.OffTrack c r.final (C.Discards r.1 r.2) k (r.redraw H)

/-- The expected number of continuations that the answers of a finished learner lead to an unpublished entry of `w`. -/
def misled (R : K.Record) (Y : Party × Fin K.d → K.View) (w : K.View) : ℝ :=
  ∑ c, K.table.pr fun H => R.Finished ∧ Meets (C.run Y c (R.pub.overlay H)) (Unpublished R w)

/-- A continuation that goes off track makes one of the `n` queries of the list, and that query is not frequent. -/
theorem sum_goesOff_le {r : K.Run} (possible : r ∈ K.runs.support) (p : Party) (g : Fin K.G) :
    ∑ c, K.table.pr (C.GoesOff c (K.hidden p g) r) ≤ C.n * C.τ := by
  let A := (K.list (r.2.1 (K.hidden p g))).keys.filter (¬C.Discards r.1 r.2 ·)
  have few : A.card ≤ C.n := (Finset.card_filter_le _ _).trans
    (C.short p _ (mem_support_seat (Law.mem_support_prod.1 possible).2 (K.hidden p g)))
  have enters (c) :
      K.table.pr (C.GoesOff c (K.hidden p g) r) ≤ ∑ q ∈ A, K.table.pr fun H => q ∈ C.made c (r.redraw H) := by
    refine le_trans (Law.pr_mono _ ?_) (K.table.pr_exists_mem_le A fun q H => q ∈ C.made c (r.redraw H))
    exact fun H ⟨_, ⟨q, made, mem⟩, _⟩ => ⟨q, Finset.mem_filter.2 mem, made⟩
  refine (Finset.sum_le_sum fun c _ => enters c).trans
    (Finset.sum_comm.trans_le (sum_few_le few C.τ_pos.le fun q hq => le_of_not_ge fun often => ?_))
  obtain ⟨listed, kept⟩ := Finset.mem_filter.1 hq
  exact kept (.inr (mem_frequent.2 ⟨mem_others.2 ⟨K.hidden p g, rfl, listed⟩, _, le_rfl, often⟩))

theorem sum_goesOff_le_misled (k : K.Seat) (r : K.Run) :
    ∑ c, K.table.pr (C.GoesOff c k r) ≤ C.misled r.final (K.watch r.2) (r.2.1 k) :=
  Finset.sum_le_sum fun _ _ => Law.pr_mono _ fun H h => ⟨h.1, overlay_redraw (K := K) H ▸ h.2.2⟩

/-- The unpublished entries of a fresh sample are light, so the continuations rarely find one. -/
theorem ex_misled_le (R : K.Record) (Y : Party × Fin K.d → K.View) (p : Party) :
    (R.posterior p).ex (C.misled R Y) ≤ K.d ^ 2 * (C.n * K.threshold) := by
  unfold misled
  rw [Law.ex_sum]
  refine sum_pairs_le fun c => (Law.ex_comm _ _ _).trans_le (Law.ex_le_const _ fun H => ?_)
  show (R.posterior p).pr (fun w => R.Finished ∧ Meets (C.run Y c (R.pub.overlay H)) (Unpublished R w)) ≤ _
  by_cases finished : R.Finished
  · refine (Law.pr_mono _ fun _ => And.right).trans (pr_meets_le (fun q => ?_) (C.small _ _ _))
    obtain ⟨r, finds⟩ := C.probes q
    exact (Law.pr_mono _ fun w h => ⟨q, _, Entries.lookup_eq_overlay h.1 H, finds _, h.2⟩).trans (finished.le p r)
  · exact (Law.pr_eq_zero _ fun _ h => finished h.1).trans_le (mul_nonneg C.n.cast_nonneg K.threshold_pos.le)

/-- A bound on the expected number of continuations that go off track at one hidden view, if a list has `h` bits of
entropy. -/
def offTrackBound (h : ℝ) : ℝ := C.n * C.τ * (2 * (K.d ^ 2 * (C.n * K.threshold)) + 2 * (2 * K.d * h / K.M))

/-- **Few continuations go off track at a hidden view.** -/
theorem offTrack_le (lists : K.ListEntropy h) (p : Party) (g : Fin K.G) :
    ∑ c, K.chance (C.GoesOff c (K.hidden p g)) ≤ C.offTrackBound h := by
  have pinned := (sideInfo_none.pinning lists p g (φ := fun R Y _ w => min 1 (C.misled R Y w))
    (fun _ _ _ _ => le_min zero_le_one (sum_pr_nonneg _ _)) (fun _ _ _ _ => min_le_left _ _) one_pos le_rfl).1
  rw [add_zero, div_one] at pinned
  have fresh : (K.runs.ex fun r => (r.final.posterior p).ex fun w => min 1 (C.misled r.final (K.watch r.2) w)) ≤
      K.d ^ 2 * (C.n * K.threshold) :=
    K.runs.ex_le_const fun r => (Law.ex_mono _ fun _ => min_le_right _ _).trans (C.ex_misled_le _ _ p)
  calc _ = K.runs.ex fun r => ∑ c, K.table.pr (C.GoesOff c (K.hidden p g) r) := (Law.ex_sum _ _ _).symm
    _ ≤ K.runs.ex fun r => C.n * C.τ * min 1 (C.misled r.final (K.watch r.2) (r.2.1 (K.hidden p g))) := by
      refine K.runs.ex_mono_support fun r possible => ?_
      rw [mul_min_of_nonneg _ _ (zero_le_one.trans C.τ_large), mul_one]
      exact le_min (C.sum_goesOff_le possible p g)
        ((C.sum_goesOff_le_misled _ r).trans (le_mul_of_one_le_left (sum_pr_nonneg _ _) C.τ_large))
    _ ≤ _ := by
      rw [Law.ex_const_mul]
      exact mul_le_mul_of_nonneg_left (by linarith) (zero_le_one.trans C.τ_large)

end Garbling.Blind.Crowd.Continuation
