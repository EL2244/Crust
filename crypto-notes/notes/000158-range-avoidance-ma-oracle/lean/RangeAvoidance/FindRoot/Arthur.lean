import RangeAvoidance.FindRoot.Progress

/-!
# Arthur's test of an encoded labeling (Section 9.4)

Arthur is given two tables that claim to encode labelings: the algorithm's current guess, and Merlin's. He picks one
random position. There he runs the local test on Merlin's table, reads the checksums of both, and compares them. Where
the paper has him reject, he charges a cost, so that no test has to be repeated. A table of small expected cost encodes a
labeling, and there is a position at which both readings are right, the samples are accurate and the comparison succeeds.
-/

noncomputable section

namespace RangeAvoidance

open Complexity

variable {N B h : ℕ}

/-- The precision of the checksums. A score is at most `N + 2`, and is wanted to within `slack N`. -/
abbrev precision (N : ℕ) : ℕ := 10 * (N + 2) * (N + 2)

/-- What Arthur reads at a position: the label at the top, and the checksums of the local views at each depth. -/
def report (C : Checksums h (View N) (precision N)) (c : Labeling N h) (a : Str h) : Str N × (Fin (h + 2) → Str C.width) :=
  (c.row 0 a, fun d => C.sums (c.view d.val) a)

/-- Checksums for labelings of height `h`, and an encoding from which they can be read. None of this involves `G`. -/
structure Scheme (N h : ℕ) where
  sums : Checksums h (View N) (precision N)
  code : Encoding (report sums)

namespace Scheme

variable (S : Scheme N h)

/-- A table that claims to be an encoding. -/
abbrev Table : Type := Str h → Str S.code.width

/-- The encoding of a labeling. -/
def encode (c : Labeling N h) : S.Table := S.code.run c S.code.depth

/-- The table gives the checksums of `c` at 99% of the positions. -/
def DecodesTo (E : S.Table) (c : Labeling N h) : Prop :=
  (unif (Str h)).pr (fun a => S.code.read (E a) ≠ report S.sums c a) ≤ 1 / 100

/-- Arthur's samples of the changes at each depth, from two reports. -/
def samples (r r' : Str N × (Fin (h + 2) → Str S.sums.width)) (d : ℕ) : Sample h (View N) :=
  S.sums.sample (orZero r.2 d) (orZero r'.2 d)

open Classical in
/-- The cost of the table `E` at the position `a`: high if the local test fails, and 10 if what is read does not satisfy `P`. -/
def cost (P : Str h → Str N × (Fin (h + 2) → Str S.sums.width) → Prop) (E : S.Table) (a : Str h) : ℕ :=
  (if S.code.test a (around E a) = false then 200 * S.code.loss else 0) + if ¬P a (S.code.read (E a)) then 10 else 0

/-- The expected cost. -/
def meanCost (P : Str h → Str N × (Fin (h + 2) → Str S.sums.width) → Prop) (E : S.Table) : ℝ :=
  (unif (Str h)).ex fun a => (S.cost P E a : ℝ)

/-- The report `r` at the position `a` looks better than that of the table `current`. -/
def Beats (G : Str N → Str B) (Y : Word B) (d t : ℕ) (current : S.Table) (a : Str h)
    (r : Str N × (Fin (h + 2) → Str S.sums.width)) : Prop := Better G Y d t (S.samples (S.code.read (current a)) r)

variable {S} {P : Str h → Str N × (Fin (h + 2) → Str S.sums.width) → Prop} {E current : S.Table}

theorem meanCost_eq : S.meanCost P E =
    (unif (Str h)).pr (fun a => S.code.test a (around E a) = false) * (200 * S.code.loss) +
      (unif (Str h)).pr (fun a => ¬P a (S.code.read (E a))) * 10 := by
  simp only [meanCost, cost, Nat.cast_add, Nat.cast_ite, Law.ex_add, Law.ex_ite]
  push_cast
  ring

/-- An honest encoding never fails the local test. -/
theorem meanCost_encode (c : Labeling N h) :
    S.meanCost P (S.encode c) = (unif (Str h)).pr (fun a => ¬P a (report S.sums c a)) * 10 := by
  simp [meanCost_eq, encode, S.code.test_honest, S.code.read_honest]

/-- A cheap table encodes a labeling, and mostly satisfies `P`. -/
theorem of_meanCost_le (cheap : S.meanCost P E ≤ 2) :
    ∃ c, S.DecodesTo E c ∧ (unif (Str h)).pr (fun a => ¬P a (report S.sums c a)) ≤ 1 / 4 := by
  obtain ⟨c, near⟩ := S.code.sound E
  rw [meanCost_eq] at cheap
  have := (unif (Str h)).pr_nonneg fun a => ¬P a (S.code.read (E a))
  have := (unif (Str h)).pr_nonneg fun a => S.code.read (E a) ≠ report S.sums c a
  have := (unif (Str h)).pr_le_add (E := fun a => ¬P a (report S.sums c a)) (F := fun a => ¬P a (S.code.read (E a)))
    (G := fun a => S.code.read (E a) ≠ report S.sums c a) fun a no => or_iff_not_imp_right.2 fun eq => not_not.1 eq ▸ no
  exact ⟨c, by unfold DecodesTo; linarith, by linarith⟩

/-- The checksums estimate any score. -/
theorem pr_not_estimates (c c' : Labeling N h) {d : ℕ} (lt : d < h + 2) {g : Change h (View N) → ℝ}
    (small : ∀ x, |g x| ≤ N + 2) : (unif (Str h)).pr (fun a =>
      ¬(S.samples (report S.sums c a) (report S.sums c' a) d).Estimates (c.view d) (c'.view d) g (slack N)) ≤ 1 / 100 := by
  have pos : (0 : ℝ) < N + 2 := by positivity
  refine (Law.pr_mono _ fun a => mt fun est => ?_).trans (S.sums.fair (c.view d) (c'.view d) (g · / (N + 2))
    fun x => by rw [abs_div, abs_of_pos pos]; exact (div_le_one pos).2 (small x))
  simp only [Sample.Estimates, ← Finset.sum_div, ← mul_div_assoc, ← sub_div, abs_div, abs_of_pos pos, div_le_iff₀ pos] at est
  simp only [Sample.Estimates, samples, report, orZero, dite_eq_left lt]
  refine est.trans ?_
  rw [mul_right_comm]
  refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
  rw [slack, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
  push_cast
  linarith

variable {G : Str N → Str B} {Y : Word B} {best c : Labeling N h} {d t : ℕ}

/-- At most positions the current table is read correctly and the samples are accurate. -/
theorem pr_misleading (decodes : S.DecodesTo current c) (le : d ≤ h) (c' : Labeling N h) : (unif (Str h)).pr (fun a =>
    ¬Accurate G Y d c c' (S.samples (S.code.read (current a)) (report S.sums c' a))) ≤ 1 / 100 + (1 / 100 + 1 / 100) := by
  have one : ∀ _ : Change h (View N), |(1 : ℝ)| ≤ N + 2 := fun _ => by rw [abs_one]; linarith [N.cast_nonneg (α := ℝ)]
  refine le_trans (Law.pr_le_add _ fun a no => ?_) (add_le_add decodes ((Law.pr_or_le ..).trans
    (add_le_add (S.pr_not_estimates c c' (d := d + 1) (by omega) one)
      (S.pr_not_estimates c c' (d := d) (g := viewScore G Y d) (by omega) fun _ => abs_score_le))))
  exact or_iff_not_imp_left.2 fun eq => not_and_or.1 (by rw [not_not.1 eq] at no; exact no)

/-- If the encoding of the truth is expensive, then the current guess is already within the next bound. -/
theorem within_of_expensive (hbest : IsCanonical G Y best) (le : d ≤ h) (decodes : S.DecodesTo current c)
    (old : Within G Y best d (t + 1) c) (expensive : 1 < S.meanCost (S.Beats G Y d t current) (S.encode best)) :
    Within G Y best d t c := by
  refine ⟨old.1, not_lt.1 fun far => ?_⟩
  have : (unif (Str h)).pr (fun a => ¬S.Beats G Y d t current a (report S.sums best a)) ≤ _ :=
    (Law.pr_mono _ fun a => mt (better_of_far hbest le old.1 far)).trans (pr_misleading decodes le best)
  rw [meanCost_encode] at expensive
  linarith

/-- A cheap table encodes a labeling that is within the next bound. -/
theorem within_of_cheap (hbest : IsCanonical G Y best) (le : d ≤ h) (decodes : S.DecodesTo current c)
    (old : Within G Y best d (t + 1) c) (cheap : S.meanCost (S.Beats G Y d t current) E ≤ 2) :
    ∃ c', S.DecodesTo E c' ∧ Within G Y best d t c' := by
  obtain ⟨c', decodes', passes⟩ := of_meanCost_le cheap
  obtain ⟨a, -, good⟩ := Law.exists_not_of_pr_lt_one _ (((Law.pr_or_le ..).trans
    (add_le_add (pr_misleading (G := G) (Y := Y) decodes le c') passes)).trans_lt (by norm_num))
  rw [not_or, not_not, not_not] at good
  exact ⟨c', decodes', old.of_better hbest le good.1 good.2⟩

end Scheme

end RangeAvoidance
