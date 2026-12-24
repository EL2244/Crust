import Garbling.Blind.Decoupling.OffTrack

/-!
# The count (Lemma A.20(c), and Step 1 of Lemma A.21)

The continuations that are kept meet a hidden view hardly more often than they did before anything was published. The
difference is made up of continuations that have taken a detour. One detour can lead a continuation to only a few of the
many hidden views, so for a typical hidden view it counts for very little. By pinning, the same bound then holds for a
fresh sample from the posterior.
-/

noncomputable section
namespace Garbling.Blind.Crowd.Continuation
open Classical

variable {K : Crowd} (C : K.Continuation) {h γ ξ z : ℝ} {m : ℕ}

/-- One party's share of the potential `Φ` before the step. -/
def potential (p : Party) : ℝ := (K.law p).ex fun w => (Law.pi fun i : Party × Fin K.d => K.law i.1).ex fun Y =>
  min 1 (∑ c, K.table.pr fun H => Meets (C.run Y c H) (C.X w))

/-- The learner is finished, and with the published answers the continuation avoids `Z`. -/
def Kept (R : K.Record) (Y : Party × Fin K.d → K.View) (Z : Query → Prop) (c : Fin K.d × Fin K.d) (H : Table) : Prop :=
  R.Finished ∧ ¬Meets (C.run Y c (R.pub.overlay H)) Z

/-- The expected number, cut off at 1, of the continuations that are kept and meet `X`. -/
def keptHits (R : K.Record) (Y : Party × Fin K.d → K.View) (Z X : Query → Prop) : ℝ :=
  min 1 (∑ c, K.table.pr fun H => C.Kept R Y Z c H ∧ Meets (C.run Y c (R.pub.overlay H)) X)

/-- The paper's `ψ̂(X)`. It depends on the run only through the final record, the watched views and the frequent
queries. -/
def count (r : K.Run) (X : Query → Prop) : ℝ := C.keptHits r.final (K.watch r.2) (C.Discards r.1 r.2) X

/-- The continuation is kept, and meets the view in the seat `k` only because of the published answers. -/
structure Diverted (c : Fin K.d × Fin K.d) (k : K.Seat) (r : K.Run) (H : Table) : Prop where
  kept : C.Kept r.final (K.watch r.2) (C.Discards r.1 r.2) c H
  after : Meets (C.run (K.watch r.2) c (r.final.pub.overlay H)) (C.X (r.2.1 k))
  before : ¬Meets (C.made c (r.redraw H)) (C.X (r.2.1 k))

/-! ## The continuations that are not diverted -/

/-- On the true table the continuations do not depend on a hidden view, and reading the table only lowers the
potential. -/
theorem direct_le (p : Party) (g : Fin K.G) (t : ℕ) :
    (K.sample.ex fun ω =>
      min 1 (∑ c, K.table.pr fun H => Meets (C.made c (K.redraw t ω H)) (C.X (ω.1 (K.hidden p g))))) ≤
        C.potential p := by
  let ψ (Y : Party × Fin K.d → K.View) (w : K.View) := min 1 (∑ c, K.table.pr fun H => Meets (C.run Y c H) (C.X w))
  refine (K.views.ex_mono (ψ := fun v => ψ (fun i => v (K.watched i.1 i.2)) (v (K.hidden p g))) fun v => ?_).trans ?_
  · refine le_min (K.table.ex_le_const fun _ => min_le_left _ _) ((K.table.ex_mono fun _ => min_le_right _ _).trans ?_)
    rw [Law.ex_sum]
    exact Finset.sum_le_sum fun c _ => ((reads_record t v).ex_resample fun _ H =>
      if Meets (C.made c (v, H)) (C.X (v (K.hidden p g))) then 1 else 0).le
  · rw [Law.ex_pi_update _ (K.hidden p g), Law.ex_comm]
    refine Law.ex_mono _ fun w => ?_
    simp (disch := simp) only [Function.update_self, Function.update_of_ne]
    exact (congrArg (·.ex (ψ · w)) (Law.pi_map_comp (fun k : K.Seat => K.law k.1)
      (e := fun i : Party × Fin K.d => K.watched i.1 i.2) fun ⟨_, _⟩ ⟨_, _⟩ e => by simpa using e)).le

/-- So only the diverted continuations can raise the count above the old potential. -/
theorem count_le_add_diverted (p : Party) (g : Fin K.G) :
    (K.runs.ex fun r => C.count r (C.X (r.2.1 (K.hidden p g)))) ≤
      C.potential p + ∑ c, K.chance (C.Diverted c (K.hidden p g)) := calc
  _ ≤ K.runs.ex fun r => min 1 (∑ c, K.table.pr fun H => Meets (C.made c (r.redraw H)) (C.X (r.2.1 (K.hidden p g)))) +
      ∑ c, K.table.pr (C.Diverted c (K.hidden p g) r) := by
    refine K.runs.ex_mono fun r => min_one_le_add (sum_pr_nonneg _ _) ?_
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun c _ => Law.pr_le_add _ fun H h => (Classical.em _).imp_right fun new => ⟨h.1, h.2, new⟩
  _ ≤ _ := by
    rw [Law.ex_add, Law.ex_sum]
    exact add_le_add ((unif (Fin K.M)).ex_le_const fun s => C.direct_le p g (K.time s)) le_rfl

/-! ## The continuations that are diverted -/

variable {C} in
theorem Diverted.took_detour {c : Fin K.d × Fin K.d} {p : Party} {g : Fin K.G} {r : K.Run} {H : Table}
    (h : C.Diverted c (K.hidden p g) r H) :
    C.Double c (r.redraw H) ∨ C.Stray c (r.redraw H) ∨ ∃ j : Party × Fin K.G, C.GoesOff c (K.hidden j.1 j.2) r H := by
  have cases := detour (C := C) (c := c) (t := K.time r.1) (ω := K.redraw (K.time r.1) r.2 H) (Z := C.Discards r.1 r.2)
    (l := K.hidden p g) (foreign_of_isRight rfl)
  rw [record_redraw, overlay_redraw] at cases
  exact (cases h.kept.2 h.after h.before).imp_right (Or.imp_right (Exists.imp fun _ off => ⟨h.kept.1, off⟩))

/-- Unless some query is held by more than `m` views, a detour diverts a continuation to at most `n m` hidden views. -/
theorem sum_diverted_le (m : ℕ) (p : Party) (c : Fin K.d × Fin K.d) (r : K.Run) (H : Table) :
    ∑ g, indicator (C.Diverted c (K.hidden p g) r H) ≤ K.G * indicator (K.Crowded C.X m (r.redraw H).1) +
      C.n * m * (indicator (C.Double c (r.redraw H)) + indicator (C.Stray c (r.redraw H)) +
        ∑ j : Party × Fin K.G, indicator (C.GoesOff c (K.hidden j.1 j.2) r H)) := by
  have double := indicator_nonneg (C.Double c (r.redraw H))
  have stray := indicator_nonneg (C.Stray c (r.redraw H))
  have off : 0 ≤ ∑ j : Party × Fin K.G, indicator (C.GoesOff c (K.hidden j.1 j.2) r H) :=
    Finset.sum_nonneg fun _ _ => indicator_nonneg _
  by_cases crowded : K.Crowded C.X m (r.redraw H).1
  · rw [indicator_pos crowded]
    exact ((Finset.sum_le_sum fun _ _ => indicator_le_one _).trans (by simp)).trans
      (le_add_of_nonneg_right (by positivity))
  rw [indicator_neg crowded, mul_zero, zero_add]
  by_cases diverted : ∃ g, C.Diverted c (K.hidden p g) r H
  · obtain ⟨g, diverted⟩ := diverted
    refine (Finset.sum_le_sum fun g _ => indicator_mono Diverted.after).trans
      ((sum_meets_le crowded p (C.small _ _ _)).trans (le_mul_of_one_le_right (by positivity) ?_))
    rcases diverted.took_detour with h | h | ⟨j, h⟩
    · linarith [indicator_pos h]
    · linarith [indicator_pos h]
    · linarith [indicator_pos h, Finset.single_le_sum (f := fun j : Party × Fin K.G =>
        indicator (C.GoesOff c (K.hidden j.1 j.2) r H)) (fun _ _ => indicator_nonneg _) (Finset.mem_univ j)]
  · rw [Finset.sum_eq_zero fun g _ => indicator_neg fun h => diverted ⟨g, h⟩]
    positivity

/-- The same on average, with the bounds on the first two detours. -/
theorem sum_chance_diverted_le (calm : K.views.pr (K.Crowded C.X m) ≤ γ) (p : Party) (c : Fin K.d × Fin K.d) :
    ∑ g, K.chance (C.Diverted c (K.hidden p g)) ≤ K.G * γ + C.n * m * (C.contact ^ 2 + 2 * (K.d + K.M) * (C.n * C.ε) +
      ∑ j : Party × Fin K.G, K.chance (C.GoesOff c (K.hidden j.1 j.2))) := by
  have crowded := (chance_redraw fun ω => K.Crowded C.X m ω.1).trans_le
    ((Law.pr_prod' _ _ _).trans_le (Law.ex_le_const _ fun _ => calm))
  have double := (chance_redraw _).trans_le (C.pr_double_le c)
  have stray := (chance_redraw _).trans_le (C.pr_stray_le c)
  have mean := K.runs.ex_mono fun r => K.table.ex_mono (C.sum_diverted_le m p c r)
  simp only [Law.ex_sum, Law.ex_add, Law.ex_const_mul, ex_indicator] at mean
  simp only [chance] at crowded double stray ⊢
  grw [mean, crowded, double, stray]

/-- What the detours add to the potential, if except with probability `γ` no query is held by more than `m` views. -/
def detourBound (h γ : ℝ) (m : ℕ) : ℝ :=
  K.d ^ 2 * (γ + C.n * m / K.G * (C.contact ^ 2 + 2 * (K.d + K.M) * (C.n * C.ε))) + 2 * (C.n * m) * C.offTrackBound h

/-- By averaging, few continuations are diverted to some one hidden view. -/
theorem exists_diverted_le (lists : K.ListEntropy h) (calm : K.views.pr (K.Crowded C.X m) ≤ γ) (p : Party) :
    ∃ g, ∑ c, K.chance (C.Diverted c (K.hidden p g)) ≤ C.detourBound h γ m := by
  refine ((unif (Fin K.G)).exists_le_ex fun g => ∑ c, K.chance (C.Diverted c (K.hidden p g))).imp
    fun g best => best.trans ?_
  have total := Finset.sum_le_sum fun c (_ : c ∈ Finset.univ) => C.sum_chance_diverted_le calm p c
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_prod,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul] at total
  have off : ∑ c, ∑ j : Party × Fin K.G, K.chance (C.GoesOff c (K.hidden j.1 j.2)) ≤ 2 * K.G * C.offTrackBound h := by
    rw [Finset.sum_comm]
    exact (Finset.sum_le_sum fun j _ => C.offTrack_le lists j.1 j.2).trans (by simp [card_party])
  have pos : (0 : ℝ) < K.G := Nat.cast_pos.2 (Nat.pos_of_neZero _)
  have expand : C.detourBound h γ m * K.G =
      K.d ^ 2 * (K.G * γ + C.n * m * (C.contact ^ 2 + 2 * (K.d + K.M) * (C.n * C.ε))) +
        C.n * m * (2 * K.G * C.offTrackBound h) := by unfold detourBound; field_simp
  rw [ex_unif, Fintype.card_fin, div_le_iff₀ pos, Finset.sum_comm]
  linarith [mul_le_mul_of_nonneg_left off (by positivity : (0 : ℝ) ≤ C.n * m)]

/-! ## The result -/

/-- **Lemma A.20(c).** For some hidden view, the count is hardly more than the old potential. -/
theorem exists_count_le (lists : K.ListEntropy h) (calm : K.views.pr (K.Crowded C.X m) ≤ γ) (p : Party) :
    ∃ g, (K.runs.ex fun r => C.count r (C.X (r.2.1 (K.hidden p g)))) ≤ C.potential p + C.detourBound h γ m :=
  (C.exists_diverted_le lists calm p).imp fun g few => (C.count_le_add_diverted p g).trans (add_le_add le_rfl few)

/-- **Step 1 of Lemma A.21,** which gives (6) of the paper. The hidden view is replaced by a fresh sample. -/
theorem count_le (lists : K.ListEntropy h) (side : K.SideInfo C.Discards z) (calm : K.views.pr (K.Crowded C.X m) ≤ γ)
    (pos : 0 < ξ) (le : ξ ≤ 1) (p : Party) :
    (K.runs.ex fun r => (r.final.posterior p).ex fun w => C.count r (C.X w)) ≤
      (1 + ξ) * (C.potential p + C.detourBound h γ m) + 2 / ξ * ((2 * K.d * h + z) / K.M) := by
  obtain ⟨g, hidden⟩ := C.exists_count_le lists calm p
  have pinned := side.pinning lists p g (φ := fun R Y Z w => C.keptHits R Y Z (C.X w))
    (fun _ _ _ _ => le_min zero_le_one (sum_pr_nonneg _ _)) (fun _ _ _ _ => min_le_left _ _) pos le
  exact pinned.2.trans (add_le_add (mul_le_mul_of_nonneg_left hidden (by linarith)) le_rfl)

end Garbling.Blind.Crowd.Continuation
