import ThresholdCircuits.Regions.Stage
import ThresholdCircuits.Regions.Setting
import ThresholdCircuits.Regions.Labels

/-!
# The regions after one more stage

The least used colour varies from term to term. So each branch splits into one branch for each colour, and we run the
stage for that colour. A new label records the statistics of a region and its contributions to the checks, and nothing
else about its history.

There are two kinds of new check. One says that the colour was greedy. The other says that the total slack is
nonnegative. It removes only terms that are zero, but we need it, since later stages could turn such a term into many
that cancel.
-/

noncomputable section

namespace ThresholdCircuits.Tower

open Finset

/-- Regions whose labels carry statistics. -/
structure State (𝒯 : Tower) (n : ℕ) (Top : Type) (N : ℕ) (Ω : Type) extends Regions 𝒯 n Top (Bits N) Ω where
  stats : Label → Stats 𝒯.Gen
  counters_eq : ∀ d, counters d = (stats d).counters

namespace State

variable {𝒯 : Tower} {n N : ℕ} {Top Ω : Type} (S : 𝒯.State (n + 1) Top N Ω)

/-! ## Greedy colours -/

/-- The traffic of one colour at a region. -/
def use (i : 𝒯.Colour) (d : S.Label) : ℕ := (S.stats d).trafficOn (𝒯.Keeps i)

/-- The labels are valid in the branch `b.1`, and `b.2` is their greedy colour. -/
def Greedy (b : S.Branch × 𝒯.Colour) (d : 𝒯.V (n + 1) → S.Label) : Prop :=
  S.Valid b.1 d ∧ IsFirstMin (fun i => ∑ w, (S.use i (d w) : ℤ)) b.2

variable {S} in
/-- The greedy colour carries at most its share of the traffic. -/
theorem Greedy.share_le {b d} (h : S.Greedy b d) :
    Fintype.card 𝒯.Colour * ∑ w, S.use b.2 (d w) ≤ ∑ w, (S.stats (d w)).traffic :=
  calc _ = ∑ _i : 𝒯.Colour, ∑ w, S.use b.2 (d w) := (sum_const _).symm
    _ ≤ ∑ i, ∑ w, S.use i (d w) := sum_le_sum fun i _ => mod_cast h.2.le i
    _ ≤ _ := sum_comm.trans_le (sum_le_sum fun _ _ => Stats.sum_trafficOn_le ..)

/-- The input of a region. -/
def input (y : Top → Ω) (b : S.Branch) (w : 𝒯.V (n + 1)) : (S.Child → Ω) × (S.Place → Bool) :=
  (fun a => y (S.child b (w, a)), S.place b w)

/-- The entries of the regions in one branch, as a function of that input. -/
def entries (b : S.Branch) (ω : (S.Child → Ω) × (S.Place → Bool)) (d : S.Label) : (𝒯.Gen × Bool → List (Bits N)) → ℤ :=
  S.entry b d ω.1 ω.2

open Classical in
/-- Each term belongs to exactly one greedy colour. -/
theorem expands_greedy [Nonempty 𝒯.Colour] {r : ℕ} {a : ℤ} {y : Top → Ω}
    (h : Expands r a (fun t : S.Term => ∑ v, (S.stats (t.2 v).1).counters) (S.value y) 1) :
    Expands r a
      (fun t : Σ _ : S.Branch × 𝒯.Colour, 𝒯.V (n + 1) → Tile S.Label 𝒯.Gen (Bits N) S.bound =>
        ∑ w, (S.stats (t.2 w).1).counters)
      (fun t => (if S.Greedy t.1 fun w => (t.2 w).1 then 1 else 0) *
        tileValue 𝒯.act (fun w => S.entries t.1.1 (S.input y t.1.1 w)) t.2) 1 := by
  refine h.regroup fun φ _ => ?_
  rw [Fintype.sum_sigma, Fintype.sum_prod_type, Fintype.sum_prod_type]
  refine sum_congr rfl fun b _ => sum_comm.trans (sum_congr rfl fun x _ => ?_)
  obtain ⟨i, greedy, unique⟩ := existsUnique_isFirstMin fun i => ∑ w, (S.use i (x w).1 : ℤ)
  rw [Fintype.sum_eq_single i, Regions.value_eq]
  · exact congrArg (fun z : ℤ => _ * ((z * _ : ℤ) : ℝ)) (if_congr (and_iff_left greedy) rfl rfl)
  · intro i' ne
    rw [ite_eq_right <| by exact fun h => ne (unique _ h.2), zero_mul, Int.cast_zero, mul_zero]

/-! ## The new labels -/

variable (P : 𝒯.Setting N) (j : Fin P.J) (R : Rounds)

/-- What has happened in a new region: the labels of the old regions in it, and the outcome of its router. -/
abbrev History (i : 𝒯.Colour) : Type := (𝒯.Fiber → S.Label) × ((P.routers j).router i).Outcome

/-- The statistics of a new region. -/
def nextStats {i : 𝒯.Colour} (d : S.History P j i) : Stats 𝒯.Gen :=
  .next R.count (P.c * S.bound * N) (4 ^ j.1) ((P.routers j).router i) (fun c => S.stats (d.1 c)) d.2

/-- What a new region contributes to the old checks, to the total slack, and to the comparison of the kept colour with
each other colour. -/
def nextCheck {i : 𝒯.Colour} (d : S.History P j i) : S.Check ⊕ Option 𝒯.Colour → ℤ
  | .inl k => ∑ c, S.check (d.1 c) k
  | .inr none => ⌈P.slack (j + 1) (P.nextRounds j R) (S.nextStats P j R d)⌉
  | .inr (some i') => ∑ c, (S.use i' (d.1 c) - S.use i (d.1 c) : ℤ)

/-- All that we remember of a history. -/
def summary {i : 𝒯.Colour} (d : S.History P j i) : Stats 𝒯.Gen × (S.Check ⊕ Option 𝒯.Colour → ℤ) :=
  ((S.nextStats P j R d).trim (P.nextRounds j R).count, S.nextCheck P j R d)

open Classical in
/-- The new labels. -/
def summaries : Finset (Stats 𝒯.Gen × (S.Check ⊕ Option 𝒯.Colour → ℤ)) :=
  univ.image fun d : Σ i, S.History P j i => S.summary P j R d.2

theorem mem_summaries {p} : p ∈ S.summaries P j R ↔ ∃ (i : _) (d : S.History P j i), S.summary P j R d = p := by
  simp only [summaries, mem_image, mem_univ, true_and, Sigma.exists]

/-- The label of a history. -/
def label {i : 𝒯.Colour} (d : S.History P j i) : S.summaries P j R :=
  ⟨S.summary P j R d, (S.mem_summaries P j R).2 ⟨i, d, rfl⟩⟩

/-! ## The new regions -/

open Classical in
/-- **The regions after the stage `j`.** -/
def next : 𝒯.State n Top N Ω where
  Branch := S.Branch × 𝒯.Colour
  Child := 𝒯.Fiber × S.Child
  Place := 𝒯.Fiber × S.Place ⊕ 𝒯.Spot
  Label := S.summaries P j R
  Check := S.Check ⊕ Option 𝒯.Colour
  bound := P.c ^ 5 * S.bound
  child b := (Equiv.prodAssoc ..).symm.trans (((𝒯.host n b.2).prodCongr (.refl _)).trans (S.child b.1))
  place b v := Sum.elim (fun p => S.place b.1 (𝒯.host n b.2 (v, p.1)) p.2) (𝒯.spot n b.2 v)
  entry b d ω p := collapse (S.label P j R) (stageEntry ((P.routers j).router b.2) S.bound (S.entries b.1)
    (fun c => (fun a => ω (c, a), fun a => p (.inl (c, a))), fun s => p (.inr s))) d
  stats d := d.1.1
  counters d := d.1.1.counters
  counters_eq _ := rfl
  check d := d.1.2
  least b := Sum.elim (S.least b.1) fun k => k.elim 0 (tieBreak b.2)

/-- What the new checks say. -/
theorem valid_next_iff (b : S.Branch × 𝒯.Colour) (d : 𝒯.V n → S.History P j b.2) :
    (S.next P j R).Valid b (fun v => S.label P j R (d v)) ↔
      S.Greedy b (𝒯.oldLabels n b.2 d) ∧ 0 ≤ ∑ v, ⌈P.slack (j + 1) (P.nextRounds j R) (S.nextStats P j R (d v))⌉ := by
  change (∀ k, Sum.elim (S.least b.1) (fun k : Option _ => k.elim 0 (tieBreak b.2)) k ≤
    ∑ v, S.nextCheck P j R (d v) k) ↔ _
  have checks (k) := 𝒯.sum_oldLabels n b.2 d (S.check · k)
  have uses (i) := 𝒯.sum_oldLabels n b.2 d fun d => (S.use i d : ℤ)
  simp only [Sum.forall, Option.forall, Sum.elim_inl, Sum.elim_inr, Option.elim, nextCheck, sum_sub_distrib, Greedy,
    Regions.Valid, IsFirstMin, checks, uses]
  exact ⟨fun h => ⟨⟨h.1, h.2.2⟩, h.2.1⟩, fun h => ⟨h.1.1, h.2, h.1.2⟩⟩

/-- Valid labels have a nonnegative total slack, up to rounding. -/
theorem slack_of_valid {b d} (valid : (S.next P j R).Valid b d) :
    -(Fintype.card (𝒯.V n) : ℝ) ≤ ∑ v, P.slack (j + 1) (P.nextRounds j R) ((S.next P j R).stats (d v)) := by
  have rounded (p : S.summaries P j R) : (p.1.2 (.inr none) : ℝ) ≤ P.slack (j + 1) (P.nextRounds j R) p.1.1 + 1 := by
    obtain ⟨i, d, e⟩ := (S.mem_summaries P j R).1 p.2
    rw [← e, summary, Setting.slack, Stats.slack_trim]
    exact (Int.ceil_lt_add_one _).le
  have checked : (0 : ℝ) ≤ ∑ v, ((d v).1.2 (.inr none) : ℝ) := by exact_mod_cast valid (.inr none)
  have total := checked.trans (sum_le_sum fun v _ => rounded (d v))
  rw [sum_add_distrib, sum_const, card_univ, nsmul_one] at total
  exact neg_le_iff_add_nonneg.2 total

end State

end ThresholdCircuits.Tower
