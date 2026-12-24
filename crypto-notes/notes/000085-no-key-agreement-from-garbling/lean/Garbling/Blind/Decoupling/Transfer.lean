import Garbling.Blind.Decoupling.Count
import Garbling.Blind.Decoupling.Targets

/-!
# Passing to the new state (Steps 2 and 3 of Lemma A.21)

The potentials after the step use the continuations of the new state, and views that are exactly independent. Both
changes go wrong with a probability that is much larger than the potentials themselves. This does no harm, because even
when they go wrong a continuation is unlikely to meet an independent set of light queries.
-/

noncomputable section
namespace Garbling.Blind.Crowd
open Classical Continuation

variable {K : Crowd} (C : K.Continuation) (Q' : K.Record → K.View → K.View → Table → Finset Query) {h η δ u ε : ℝ}

/-- The queries of the pair `c` in the state that the record leads to, whose continuations are given by `Q'`. -/
def newRun (R : K.Record) (Y : Party × Fin K.d → K.View) (c : Fin K.d × Fin K.d) (H : Table) : Finset Query :=
  Q' R (Y (.alice, c.1)) (Y (.bob, c.2)) (R.pub.overlay H)

/-- The function `ψ` of the new state. -/
def newHits (R : K.Record) (Y : Party × Fin K.d → K.View) (X : Query → Prop) : ℝ :=
  min 1 (∑ c, K.table.pr fun H => Meets (newRun Q' R Y c H) X)

/-- The continuation is discarded, or that of the new state makes a query that it does not make. This is the paper's
event `E_ij`. -/
def Continuation.Lost (c : Fin K.d × Fin K.d) (r : K.Run) (H : Table) : Prop :=
  ¬(C.Kept r.final (K.watch r.2) (C.Discards r.1 r.2) c H ∧
    newRun Q' r.final (K.watch r.2) c H ⊆ C.run (K.watch r.2) c (r.final.pub.overlay H))

/-- At the time `t`, the new continuation makes a query that the old one does not make on the true table. -/
def Continuation.Grows (t : ℕ) (c : Fin K.d × Fin K.d) (ω : K.Sample) : Prop :=
  ¬newRun Q' (K.record t ω) (K.watch ω) c ω.2 ⊆ C.made c ω

variable {C Q'}

/-- There are four ways to be lost. -/
theorem Continuation.Lost.reason {c : Fin K.d × Fin K.d} {r : K.Run} {H : Table} (lost : C.Lost Q' c r H) :
    (¬r.final.Finished ∨ C.cap < (C.frequent r.1 r.2).card) ∨
      C.Contact c (r.redraw H) ∨ C.Grows Q' (K.time r.1) c (r.redraw H) := by
  by_contra good
  simp only [Grows, newRun, Run.redraw, not_or, not_not] at good
  obtain ⟨⟨finished, fits⟩, apart, sub⟩ := good
  have same := run_overlay_eq (t := K.time r.1) apart
  rw [← same] at sub
  rw [record_redraw, overlay_redraw] at sub same
  refine lost ⟨⟨finished, fun ⟨q, mem, discards⟩ => ?_⟩, sub⟩
  exact apart (contact_of_mem_others (same ▸ mem) (mem_frequent.1 (discards.resolve_left fits)).1)

/-- A continuation is rarely lost, given that it rarely grows (Corollary A.18). -/
theorem pr_lost_le {c : Fin K.d × Fin K.d} (shrinks : ∀ t, K.sample.pr (C.Grows Q' t c) ≤ η)
    (finished : (K.runs.pr fun r => ¬r.final.Finished) ≤ u) (pos : 0 < C.cap) :
    K.chance (C.Lost Q' c) ≤ u + K.d ^ 2 * (C.n * C.contact) / C.τ / C.cap + (C.contact + η) := calc
  _ ≤ K.runs.ex fun r => indicator (¬r.final.Finished) + indicator (C.cap < (C.frequent r.1 r.2).card) +
      K.table.pr fun H => C.Contact c (r.redraw H) ∨ C.Grows Q' (K.time r.1) c (r.redraw H) := by
    refine K.runs.ex_mono fun r => ?_
    rw [← K.table.ex_const (indicator (¬r.final.Finished)), ← K.table.ex_const (indicator (_ < _))]
    exact (Law.pr_le_add _ fun _ => Lost.reason).trans (add_le_add (Law.pr_or_le _ _ _) le_rfl)
  _ ≤ _ := by
    rw [Law.ex_add, Law.ex_add]
    refine add_le_add (add_le_add finished ((unif (Fin K.M)).ex_le_const fun s => C.pr_overflow_le pos s))
      ((unif (Fin K.M)).ex_le_const fun s => ?_)
    exact (pr_redraw (K.time s) fun ω => C.Contact c ω ∨ C.Grows Q' (K.time s) c ω).trans_le
      ((Law.pr_or_le _ _ _).trans (add_le_add (C.pr_contact_le c) (shrinks _)))

variable (small : ∀ R a b H, (Q' R a b H).card ≤ C.n)
include small

/-- Whatever the views are, the total of `ψ` over the targets is small. -/
theorem total_newHits_le (L : Targets ε) (R : K.Record) (Y : Party × Fin K.d → K.View) :
    L.total (newHits Q' R Y) ≤ K.d ^ 2 * (C.n * ε) := by
  refine (L.total_mono fun _ => min_le_right _ _).trans ?_
  rw [Targets.total_sum]
  exact sum_pairs_le fun c => by
    simpa using L.total_meets_le K.table (fun _ => True) (A := newRun Q' R Y c) fun _ => small _ _ _ _

/-- **Step 2 of Lemma A.21.** The continuations that are not lost are covered by the count, as in (7) of the paper. -/
theorem total_newHits_le_count {L : Targets ε} {r : K.Run} {p : Party}
    (dominated : L.Dominated (r.final.posterior p) C.X) :
    L.total (newHits Q' r.final (K.watch r.2)) ≤
      ((r.final.posterior p).ex fun w => C.count r (C.X w)) + ∑ c, K.table.pr (C.Lost Q' c r) * (C.n * ε) := calc
  _ ≤ L.total fun X => C.count r X +
      ∑ c, K.table.pr fun H => C.Lost Q' c r H ∧ Meets (newRun Q' r.final (K.watch r.2) c H) X := by
    refine L.total_mono fun X => min_one_le_add (sum_pr_nonneg _ _) ?_
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun c _ => Law.pr_le_add _ fun H meets => (Classical.em (C.Lost Q' c r H)).symm.imp
      (fun h => ⟨(not_not.1 h).1, meets.mono (not_not.1 h).2 fun _ => id⟩) fun h => ⟨h, meets⟩
  _ ≤ _ := by
    rw [Targets.total_add, Targets.total_sum]
    refine add_le_add (dominated _ (fun _ => le_min zero_le_one (sum_pr_nonneg _ _)) fun X X' sub => ?_)
      (Finset.sum_le_sum fun c _ => L.total_meets_le _ _ fun _ => small _ _ _ _)
    exact min_le_min le_rfl (Finset.sum_le_sum fun c _ => Law.pr_mono _ fun H h => ⟨h.1, h.2.mono (fun _ => id) sub⟩)

/-- **Step 3 of Lemma A.21.** The watched views are replaced by independent samples. So, for targets that can be placed
inside what a fresh view holds, the new potential is hardly more than the count. -/
theorem newHits_le (lists : K.ListEntropy h) {lost : ℝ} (rare : ∀ c, K.chance (C.Lost Q' c) ≤ lost) (pos : 0 < δ)
    (p : Party) (L : K.Record → Targets ε) (dominated : ∀ r : K.Run, (L r.final).Dominated (r.final.posterior p) C.X) :
    (K.runs.ex fun r => r.final.resample.ex fun Y => (L r.final).total (newHits Q' r.final Y)) ≤
      (K.runs.ex fun r => (r.final.posterior p).ex fun w => C.count r (C.X w)) +
        K.d ^ 2 * (C.n * ε) * (lost + (δ + 2 * K.d * (2 * K.d * h / K.M) / δ)) := by
  have nonneg : 0 ≤ C.n * ε := mul_nonneg (Nat.cast_nonneg _) (L ⟨∅, fun _ => True⟩).bound_nonneg
  have independent := (abs_le.1 ((close_resample lists pos).abs_ex_sub_le_mul
    (φ := fun x => (L x.1).total (newHits Q' x.1 x.2))
    (fun x => (L x.1).total_nonneg fun _ => le_min zero_le_one (sum_pr_nonneg _ _))
    fun x => total_newHits_le small (L x.1) x.1 x.2)).1
  have counted := K.runs.ex_mono fun r => total_newHits_le_count small (dominated r)
  simp only [Law.ex_add, Law.ex_sum, Law.ex_mul_const] at counted
  simp only [Law.ex_map, Law.ex_bind] at independent
  simp only [chance] at rare
  linarith [sum_pairs_le fun c => mul_le_mul_of_nonneg_right (rare c) nonneg]

end Garbling.Blind.Crowd
