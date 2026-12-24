import MerkleOptimal.Views.Idealized

/-!
# Overlap and failure

An execution *fails* once the overlap that its two views have accumulated reaches a random limit `ζ`. We integrate `ζ`
out, so an execution with accumulated overlap `y` is simply counted with the weight `survival y`. All that matters about
`y` is that it is at least the present overlap. Lemma 8.3 then says, for every pair of views,

    Pr[these views, and no failure] ≤ idealized weight ≤ Pr[these views].

Section 12 needs the same with a slightly smaller measure on the left and a slightly larger one on the right, so the
lemma is proved for a `Sandwich` of two measures.
-/

noncomputable section
namespace MerkleOptimal
open Finset

/-! ## The chance to survive -/

/-- `Pr[ζ > y]`, the chance that an execution with accumulated overlap `y` has not failed. -/
def survival (y : ℝ) : ℝ := max 0 (1 - y) ^ 2

@[simp] theorem survival_zero : survival 0 = 1 := by simp [survival]

theorem survival_nonneg (y : ℝ) : 0 ≤ survival y := sq_nonneg _

theorem survival_anti : Antitone survival := fun _ _ le => by unfold survival; gcongr

/-- The square cancels a factor `1 / (1 - y)`. -/
theorem survival_le {y : ℝ} (nonneg : 0 ≤ y) : survival y ≤ max 0 (1 - y) :=
  (sq _).trans_le (mul_le_of_le_one_left (le_max_left _ _) (max_le zero_le_one (sub_le_self 1 nonneg)))

/-- So does its slope, which is why we chose it. -/
theorem survival_sub_le (y : ℝ) {i : ℝ} (nonneg : 0 ≤ i) : survival y - survival (y + i) ≤ max 0 (1 - y) * (2 * i) := by
  have close : max 0 (1 - y) ≤ max 0 (1 - (y + i)) + i :=
    max_le (add_nonneg (le_max_left _ _) nonneg) (by linarith [le_max_right 0 (1 - (y + i))])
  unfold survival
  linarith [mul_le_mul_of_nonneg_left close (le_max_left 0 (1 - y)), sq_nonneg (max 0 (1 - y) - max 0 (1 - (y + i)))]

namespace Stepwise
variable {Q E C M K : Type} [Fintype Q] [DecidableEq Q] [Fintype E] [DecidableEq E] [Fintype C]
  {O : Oracle Q E} {S : Stepwise O C M K}

/-! ## The overlap of an execution -/

namespace Execution
variable (e : S.Execution) (t : ℕ) (P : Finset E) {i : Party}

/-- The overlap of the two views at time `t`. The entries `P` that Eve knows do not count. -/
def overlap : ℝ := O.overlap (e.knows .alice t \ P) (e.knows .bob t \ P)

/-- `i_t`, the overlap that step `t` adds. -/
def newOverlap : ℝ := e.overlap (t + 1) P - e.overlap t P

/-- The chance of a first failure in step `t`, if the overlap accumulated before it is `y`. -/
def fails (y : ℝ) : ℝ := survival y - survival (y + e.newOverlap t P)

theorem overlap_eq (i : Party) : e.overlap t P = O.overlap (e.knows i t \ P) (e.knows i.other t \ P) := by
  cases i
  exacts [rfl, O.overlap_comm _ _]

@[simp] theorem overlap_zero : e.overlap 0 P = 0 := by simp [overlap, Oracle.overlap]

theorem overlap_nonneg : 0 ≤ e.overlap t P := O.overlap_nonneg _ _

theorem overlap_anti : Antitone (e.overlap t) := fun _ _ sub => by unfold overlap; gcongr

/-- A step adds the overlap of its new entry with the view of the idle party. -/
theorem newOverlap_eq (idle : S.active t ≠ i) :
    e.newOverlap t P = O.overlap (e.knows i t \ P) ((e.asks i.other t).image e.table.entry \ P) := by
  have new : Disjoint (e.knows i.other t) ((e.asks i.other t).image e.table.entry) := by
    obtain nothing | ⟨q, one, new, -⟩ := e.asks_cases i.other t <;> simp [*]
  rw [newOverlap, e.overlap_eq _ _ i, e.overlap_eq _ _ i, knows_succ, knows_succ, e.asks_of_not_active idle,
    image_empty, union_empty, union_sdiff_distrib]
  simp only [Oracle.overlap, sum_union (new.mono sdiff_subset sdiff_subset), sum_add_distrib, add_sub_cancel_left]

theorem newOverlap_nonneg : 0 ≤ e.newOverlap t P :=
  (O.overlap_nonneg _ _).trans_eq (e.newOverlap_eq t P (S.active t).other_ne.symm).symm

theorem newOverlap_anti : Antitone (e.newOverlap t) := fun P P' sub => by
  simp only [e.newOverlap_eq t _ (S.active t).other_ne.symm]
  gcongr

theorem fails_nonneg (y : ℝ) : 0 ≤ e.fails t P y :=
  sub_nonneg.2 (survival_anti (le_add_of_nonneg_right (e.newOverlap_nonneg t P)))

/-- The measure `ω q` bounds the chance that the query `q` causes a failure, whether or not it is a common query. -/
theorem fails_le (idle : S.active t ≠ i) {y : ℝ} (nonneg : 0 ≤ y) :
    e.fails t P y ≤ max 0 (1 - y) * ∑ q ∈ e.asks i.other t, ∑ x ∈ O.answered (e.knows i t \ P), O.ω q x := by
  have sub : e.knows i t \ P ⊆ e.table.entries := sdiff_subset.trans (e.knows_subset i t)
  obtain nothing | ⟨q, one, -⟩ := e.asks_cases i.other t
  · simp [fails, e.newOverlap_eq t P idle, nothing, Oracle.overlap]
  rw [one, sum_singleton]
  by_cases common : e.table.entry q ∈ e.knows i t \ P
  · refine (sub_le_self _ (survival_nonneg _)).trans ((survival_le nonneg).trans ?_)
    exact le_mul_of_one_le_right (le_max_left _ _) ((O.one_le_ω_self q).trans
      (single_le_sum (fun x _ => O.ω_nonneg q x) ((O.mem_answered_iff sub).2 common)))
  · refine (survival_sub_le y (e.newOverlap_nonneg t P)).trans (mul_le_mul_of_nonneg_left ?_ (le_max_left _ _))
    grw [e.newOverlap_eq t P idle, one, image_singleton, sdiff_subset (s := {_}), O.two_mul_overlap_le sub common]

end Execution

/-! ## The idealized weight lies between two real probabilities -/

/-- Two measures on executions, with `lower ≤ Pr ≤ upper`. In every cell of Eve's, two views with overlap `y` satisfy
`(1 - y) lower[C, u, v] ≤ Γ(u, v) ≤ upper[C, u, v]`. The mass `upper - lower` counts as having failed from the start. -/
structure Sandwich (S : Stepwise O C M K) (lower upper : S.Execution → ℝ) : Prop where
  lower_nonneg : ∀ e, 0 ≤ lower e
  lower_le : ∀ e, lower e ≤ S.law.mass e
  le_upper : ∀ e, S.law.mass e ≤ upper e
  below : ∀ {c : S.Cell} {X}, c.OfEve X → ∀ i u v,
    (1 - O.overlap (c.unseen u) (c.unseen v)) * ∑ e ∈ c.withViews i u v, lower e ≤ c.Γ i u v
  above : ∀ {c : S.Cell} {X}, c.OfEve X → ∀ i u v, c.Γ i u v ≤ ∑ e ∈ c.withViews i u v, upper e

namespace Cell
variable (c : S.Cell) (i : Party) (u v : View C E)

theorem Γ_eq (hu : c.IsView i u) (hv : c.IsView i.other v) (apart : c.Apart u v) :
    c.Γ i u v = (S.coins i).mass u.coins * (S.coins i.other).mass v.coins * O.pr c.known *
      (O.prGiven c.known (c.unseen u) * O.prGiven c.known (c.unseen v)) := by
  rw [Γ, weight, weight, ind_of hu, ind_of hv, ind_of apart]
  ring

theorem Γ_eq_zero (h : ¬(c.IsView i u ∧ c.IsView i.other v ∧ c.Apart u v)) : c.Γ i u v = 0 := by
  simp only [not_and_or] at h
  obtain h | h | h := h <;> simp [Γ, weight, h]

/-- A pair of views is at least as likely as its idealized weight says. -/
theorem Γ_le_pr (atLeast : O.AtLeastIndependent) : c.Γ i u v ≤ ∑ e ∈ c.withViews i u v, S.law.mass e := by
  by_cases h : c.IsView i u ∧ c.IsView i.other v ∧ c.Apart u v
  · obtain ⟨hu, hv, apart⟩ := h
    rw [c.Γ_eq i u v hu hv apart, c.pr_withViews hu hv]
    exact mul_le_mul_of_nonneg_left (atLeast _ _ _ apart) (by positivity)
  · exact (c.Γ_eq_zero i u v h).trans_le (by positivity)

/-- If its overlap is `y`, it is at most `1 / (θ (1 - y))` times as likely. Here `θ = 1`, except in Section 12. -/
theorem pr_le_Γ {X : Finset Q} (hc : c.OfEve X) {θ : ℝ} (hθ : 0 ≤ θ)
    (nearly : ∀ F G, Disjoint F G → #F * #G ≤ S.pairs → O.NearlyIndependent F G (θ * (1 - O.overlap F G))) :
    (1 - O.overlap (c.unseen u) (c.unseen v)) * ∑ e ∈ c.withViews i u v, θ * S.law.mass e ≤ c.Γ i u v := by
  obtain common | different := em' (Disjoint (c.unseen u) (c.unseen v))
  · exact (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 (O.one_le_overlap common)) (by positivity)).trans
      (c.Γ_nonneg i u v)
  obtain impossible | ⟨e, occurs⟩ := (c.withViews i u v).eq_empty_or_nonempty
  · simpa [impossible] using c.Γ_nonneg i u v
  obtain ⟨he, viewU, viewV⟩ := c.mem_withViews.1 occurs
  have hu : c.IsView i u := ⟨e, he, viewU⟩
  have hv : c.IsView i.other v := ⟨e, he, viewV⟩
  -- The views lie in one table and have no common entry, so they answer no common query.
  have apart : c.Apart u v := disjoint_left.2 fun x xu xv => disjoint_left.1 different
    ((O.mem_answered_iff ((c.unseen_subset viewU).trans sdiff_subset)).1 xu)
    ((O.mem_answered_iff ((c.unseen_subset viewV).trans sdiff_subset)).1 xv)
  have few : #(c.unseen u) * #(c.unseen v) ≤ S.pairs := by
    rw [S.pairs_eq i]
    exact_mod_cast Nat.mul_le_mul hu.card_unseen_le hv.card_unseen_le
  have bound := nearly _ _ different few X e.table _ (hc.read_eq he).symm
    (union_subset (c.unseen_subset viewU) (c.unseen_subset viewV))
  rw [← mul_sum, c.Γ_eq i u v hu hv apart, c.pr_withViews hu hv]
  exact le_of_eq_of_le (by ring) (mul_le_mul_of_nonneg_left bound (by positivity))

end Cell

/-- **The main step of Lemma 8.3.** For a random oracle or a cipher `(1 - y) Pr ≤ Γ ≤ Pr`, so both measures can be the
real probability. -/
theorem sandwich (S : Stepwise O C M K) (atLeast : O.AtLeastIndependent) (atMost : O.OverlapBoundsCorrelation) :
    S.Sandwich S.law.mass S.law.mass where
  lower_nonneg := S.law.mass_nonneg
  lower_le _ := le_rfl
  le_upper _ := le_rfl
  below hc i u v := by
    simpa only [one_mul] using
      Cell.pr_le_Γ _ i u v hc zero_le_one fun F G different _ => (atMost F G different).mono (one_mul _).le
  above _ i u v := Cell.Γ_le_pr _ i u v atLeast

namespace Sandwich
variable {lower upper y : S.Execution → ℝ} (sandwich : S.Sandwich lower upper)
include sandwich

theorem lower_le_upper (e : S.Execution) : lower e ≤ upper e := (sandwich.lower_le e).trans (sandwich.le_upper e)
theorem upper_nonneg (e : S.Execution) : 0 ≤ upper e := (sandwich.lower_nonneg e).trans (sandwich.lower_le_upper e)

theorem alive_nonneg (e : S.Execution) (y : ℝ) : 0 ≤ lower e * survival y :=
  mul_nonneg (sandwich.lower_nonneg e) (survival_nonneg y)

variable {c : S.Cell} {X : Finset Q} (hc : c.OfEve X) (hy : ∀ e ∈ c.executions, e.overlap c.time c.known ≤ y e)
  (i : Party) (u v : View C E)
include hc hy

theorem sum_lower_le : ∑ e ∈ c.withViews i u v, lower e * max 0 (1 - y e) ≤ c.Γ i u v :=
  calc _ ≤ ∑ e ∈ c.withViews i u v, lower e * max 0 (1 - O.overlap (c.unseen u) (c.unseen v)) := by
        refine sum_le_sum fun e he => mul_le_mul_of_nonneg_left (max_le_max le_rfl ?_) (sandwich.lower_nonneg e)
        obtain ⟨inCell, rfl, rfl⟩ := c.mem_withViews.1 he
        exact sub_le_sub_left ((e.overlap_eq _ _ i).ge.trans (hy e inCell)) 1
    _ ≤ _ := by
        rw [← sum_mul, mul_max_of_nonneg _ _ (sum_nonneg fun e _ => sandwich.lower_nonneg e), mul_zero, mul_comm]
        exact max_le (c.Γ_nonneg i u v) (sandwich.below hc i u v)

/-- **Lemma 8.3(a) (two-sided bound).** The chance to survive takes the place of the factor `1 - y`. -/
theorem two_sided_bound :
    ∑ e ∈ c.withViews i u v, lower e * survival (y e) ≤ c.Γ i u v ∧ c.Γ i u v ≤ ∑ e ∈ c.withViews i u v, upper e := by
  refine ⟨le_trans (sum_le_sum fun e he => ?_) (sandwich.sum_lower_le hc hy i u v), sandwich.above hc i u v⟩
  have nonneg : 0 ≤ y e := (e.overlap_nonneg _ _).trans (hy e (c.mem_withViews.1 he).1)
  exact mul_le_mul_of_nonneg_left (survival_le nonneg) (sandwich.lower_nonneg e)

/-- **Lemma 8.3(b).** The probability of these views and a first failure at the next query. -/
theorem first_failure_le (idle : S.active c.time ≠ i) :
    ∑ e ∈ c.withViews i u v, lower e * e.fails c.time c.known (y e) ≤
      c.Γ i u v * ∑ q ∈ S.asks i.other c.messages v, ∑ x ∈ c.hidden u, O.ω q x := by
  grw [← sandwich.sum_lower_le hc hy i u v, sum_mul]
  refine sum_le_sum fun e he => ?_
  obtain ⟨inCell, rfl, rfl⟩ := c.mem_withViews.1 he
  have nonneg : 0 ≤ y e := (e.overlap_nonneg _ _).trans (hy e inCell)
  rw [mul_assoc, ← (c.mem_executions.1 inCell).1]
  exact mul_le_mul_of_nonneg_left (e.fails_le _ _ idle nonneg) (sandwich.lower_nonneg e)

end Sandwich
end Stepwise
end MerkleOptimal
