import Bisection.Clusters.Soundness
import Bisection.Run
import Bisection.Run.BlueClusters
import Bisection.Run.RedClusters

/-! # Stars and pairs (Proposition A.1)

Where the bounds on a message from below and from above have met, the message is known. The program works up from these
stable branches through the patterns that give free stars and pairs, and finds more of them than the proposition asks
for. A random selection then brings their probabilities down to the exact values.

In `Clusters/`, the file `Free` says which stars and pairs are free, and `Patterns` lists colorings that make them so.
`Edges`, `Shows` and `Probability` give events on the labels that force these patterns. `Program` bounds their
probabilities, as `Soundness` proves, and `Selection` makes the selection. -/

namespace Bisection

open Certificate Pattern

/-- **Step 1:** the stable branches. -/
theorem stableTables_bounds {k : ℕ} (reaches : ∀ c, Reaches c k (earlierState c)) :
    stableTables.Bounds fun _ => stable (k + 1) :=
  Family.stable_bounds fun c m hm x z => by
    rw [tails_eq, computeTails]
    exact (Table.value_ofList_nth_le ..).trans ((reaches c).nextTails_le hm x z)

/-- **Steps 2 and 3:** the probabilities of the patterns for free stars and pairs. -/
theorem patternProbability_bounds {k : ℕ} (stable : stableTables.Bounds fun _ => stable k) (c : Bool) :
    (if c then 0.00095 else 0.0007509) ≤ patternProbability k (starCenter c) (starEnd c) ∧
      0.0017 ≤ patternProbability k (pairEnd c) (pairEnd c) := by
  have redLeaf := stable.leaf redOpposed.tabulates
  have blueLeaf := stable.leaf blueOpposed.tabulates
  have blueBoundary := blueBoundary.tabulates.bounds (blueLeaf.mixed redLeaf)
  cases c
  case true =>
    have interior := blueInterior.tabulates.bounds (blueLeaf.node blueLeaf)
    have notCenter := blueNotCenter.tabulates.bounds <|
      (interior.deep blueBoundary).or (blueLeaf.mixed redLeaf) deep_excludes_boundary
    have starless := blueStarless.tabulates.bounds (notCenter.node notCenter)
    have ends := redLeaf.mixed (c := true) starless
    have endTables := redEnd.tabulates.bounds ends
    exact ⟨le_trans (by norm_num [κ]) ((endTables.node endTables).edge ends red_stars),
      le_trans (by norm_num [κ]) (ends.edge ends red_pairs)⟩
  case false =>
    have boundary := redBoundary.tabulates.bounds (redLeaf.mixed blueLeaf)
    have interior := redInterior.tabulates.bounds (redLeaf.node redLeaf)
    have deep := redDeep.tabulates.bounds (interior.deep boundary)
    have clusterless := redClusterless.tabulates.bounds (deep.node deep)
    have ends := blueLeaf.mixed (c := false) clusterless
    exact ⟨le_trans (by norm_num [κ]) ((blueBoundary.node blueBoundary).edge (blueLeaf.mixed redLeaf) blue_stars),
      le_trans (by norm_num [κ]) (ends.edge ends blue_pairs)⟩

/-- **Proposition A.1,** for the rule of Section 7.1. -/
theorem exists_selection_minSumRule : ∃ Selected, IsSelection (2 ^ 18 + 250) (minSumRule (2 ^ 18) 241) Selected ∧
    (∀ v c, (gaussians (Site ⊕ Vertex)).real
      {Z | Selected Z (starAt v) ∧ minSumRule (2 ^ 18) 241 (Z ∘ .inl) v = c} = if c then 0.00094 else 0.00075) ∧
    (∀ u v c, tree.Adj u v → (gaussians (Site ⊕ Vertex)).real
      {Z | Selected Z {u, v} ∧ minSumRule (2 ^ 18) 241 (Z ∘ .inl) v = c} = 0.00169) ∧
    ∀ Z K K', Selected Z K → Selected Z K' → ∀ u ∈ K, ∀ v ∈ K', tree.Adj u v →
      minSumRule (2 ^ 18) 241 (Z ∘ .inl) u = minSumRule (2 ^ 18) 241 (Z ∘ .inl) v := by
  have bounds := patternProbability_bounds (stableTables_bounds reaches_earlierState)
  exact (isLocalRule_minSumRule (2 ^ 18) 241).exists_selection (R' := 2 ^ 18 + 250) (by decide)
    (star := fun c => if c then 0.00094 else 0.00075) (pair := 0.00169)
    (fun c => by
      have := (bounds c).1.trans (le_freeProbability_star (by decide) c)
      split_ifs at this ⊢ <;> constructor <;> linarith)
    (fun c => by
      have := (bounds c).2.trans (le_freeProbability_pair (by decide) c)
      constructor <;> linarith)

end Bisection
