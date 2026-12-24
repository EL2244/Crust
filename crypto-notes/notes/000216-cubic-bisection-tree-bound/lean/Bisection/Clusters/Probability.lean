import Bisection.Clusters.Selection
import Bisection.Clusters.Shows
import Bisection.Rule.Truncation

/-! # From patterns to free clusters

If the two branches at an edge show the patterns for a star or a pair, then there is a free star or pair at that edge.
The probabilities of the patterns are taken for the infinite series, and truncating it costs at most `10 ^ (-12)`. -/

noncomputable section

open MeasureTheory

namespace Bisection

open Pattern

variable {a b c : Bool} {k : ℕ}

/-- The two branches at the edge from `root` to `root'` show `P` and `Q`, and send the messages `m` and `m'`. -/
def meet (k : ℕ) (P : Pattern a) (Q : Pattern b) (m m' : ℤ) : Set (Site → ℝ) :=
  {Z | branch (idealLabels Z) root 0 ∈ P.shows k (0 < m + m') m ∧
    branch (idealLabels Z) (root.step 0) 0 ∈ Q.shows k (0 < m + m') m'}

theorem measurableSet_meet (k : ℕ) (P : Pattern a) (Q : Pattern b) (m m' : ℤ) : MeasurableSet (meet k P Q m m') :=
  have side (u) := (measurable_branch u 0).comp measurable_idealLabels
  (side _ (P.measurableSet_shows ..)).inter (side _ (Q.measurableSet_shows ..))

theorem meet_unique {P : Pattern a} {Q : Pattern b} {m m' n n' : ℤ} {Z : Site → ℝ} (h : Z ∈ meet k P Q m m')
    (h' : Z ∈ meet k P Q n n') : m = n ∧ m' = n' :=
  ⟨stable_unique (P.shows_subset_stable le_rfl _ _ h.1) (P.shows_subset_stable le_rfl _ _ h'.1),
    stable_unique (Q.shows_subset_stable le_rfl _ _ h.2) (Q.shows_subset_stable le_rfl _ _ h'.2)⟩

/-- The probability that the two branches at an edge show `P` and `Q`. -/
def patternProbability (k : ℕ) (P : Pattern a) (Q : Pattern b) : ℝ :=
  (gaussians Site).real {Z | ∃ m m', Z ∈ meet k P Q m m'}

theorem dependsOn_freeOfColor {K : Set Vertex} {v : Vertex} (hv : v ∈ K) (c : Bool) :
    DependsOn (· ∈ freeOfColor c K) {w | tree.dist v w ≤ 6} := by
  have atOne (col) : col ∈ freeOfColor c K ↔ IsFree col K ∧ col v = c :=
    and_congr_right fun free => ⟨fun h => h v hv, fun h w hw => (free.1.same_color hw hv).trans h⟩
  intro col col' same
  simp only [atOne, dependsOn_isFree hv same, same v (by simp)]

/-- Two patterns that make a cluster free bound its probability from below. The messages that leave the patterns are
stable by round 230 + 6, and those from above reach the leaves by round 241. -/
theorem patternProbability_le {P : Pattern a} {Q : Pattern b} {K : Set Vertex} (early : k ≤ 230) (hK : root ∈ K)
    (shallow : P.depth ≤ 6 ∧ Q.depth ≤ 6)
    (free : ∀ {col}, P.Matches col root 0 → Q.Matches col (root.step 0) 0 → col ∈ freeOfColor c K) :
    patternProbability k P Q ≤ freeProbability (minSumRule (2 ^ 18) 241) c K + 1 / 10 ^ 12 := by
  refine (measureReal_mono ?_).trans (ideal_le_minSumRule (dependsOn_freeOfColor hK c) (by decide))
  rintro Z ⟨m, m', hP, hQ⟩
  have stableP := P.shows_subset_stable (n := 236) (by omega) _ _ hP
  have stableQ := Q.shows_subset_stable (n := 236) (by omega) _ _ hQ
  rw [add_comm] at hQ
  exact free (matches_of_shows hP stableQ (by omega) (by omega))
    (matches_of_shows hQ (n := 236) (by rwa [root.step_step]) (by omega) (by omega))

theorem le_freeProbability_star (early : k ≤ 230) (c : Bool) : patternProbability k (starCenter c) (starEnd c) ≤
    freeProbability (minSumRule (2 ^ 18) 241) c (starAt root) + 1 / 10 ^ 12 :=
  patternProbability_le early (.inl rfl) (by cases c <;> decide) free_star

theorem le_freeProbability_pair (early : k ≤ 230) (c : Bool) : patternProbability k (pairEnd c) (pairEnd c) ≤
    freeProbability (minSumRule (2 ^ 18) 241) c {root, root'} + 1 / 10 ^ 12 :=
  patternProbability_le early (.inl rfl) (by cases c <;> decide) free_pair

end Bisection
