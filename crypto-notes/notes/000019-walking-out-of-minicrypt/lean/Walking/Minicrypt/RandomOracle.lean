import Walking.Statements.RandomOracle
import Walking.Minicrypt.RandomOracle.RisingThreshold.ChoiceOfThresholds
/-! # The theorem of Barak and Mahmoody, with `QA QB / γ` queries

If a random oracle is the only source of hardness, Alice and Bob can share a secret only by asking a common query that
Eve has not asked. So Eve asks every *heavy* query, one that a party is likely to have asked given what she has seen.
When none is left, the parties' views are almost independent given hers, and she guesses Bob's key about as well as
Alice does.

With a fixed threshold for heaviness, a worst-case bound on her queries has order `QA QB / γ²`. Here she raises the
threshold as her budget runs out, and the order falls to `QA QB / γ`. On paper, it cannot fall further. In Merkle's
puzzles on `QA QB / 2γ` points, for small `γ`, the parties meet with probability about `2γ`, and Eve loses `γ` only
if she searches half of the points.

The game of Step 1 and the lemmas cited in Step 2 are in the folder `Minicrypt/HeavyQueries`; see `ExchangingViews`
there. -/
namespace Walking
open QueryModel HeavyQueries Classical

namespace RandomOracle
section
variable {Q A M K RA RB Λ : Type} [Enum Q] [Enum A] [Enum RA] [Enum RB] [Enum (Q → A)] {QA QB : Nat}

omit [Enum Q] [Enum A] [Enum RA] [Enum RB] [Enum (Q → A)] in
/-- **Step 1.** A protocol can be cut into time steps of at most one query each, with the same transcript and keys.
The result is a `Game`. Its main property is that two executions with the same messages can be combined, Alice's side
from one and Bob's from the other, under any oracle that agrees with both sides. -/
theorem one_query_at_a_time (P : Protocol Q A M K RA RB)
    (hA : ∀ a b H, P.costA a b H ≤ QA) (hB : ∀ a b H, P.costB a b H ≤ QB) :
    ∃ G : Game Q A RA RB (List M) K QA QB, (∀ ω, G.tr ω = P.transcript ω.1 ω.2.1 ω.2.2) ∧
      (∀ ω, G.sA ω = P.keyA ω.1 ω.2.1 ω.2.2) ∧ ∀ ω, G.sB ω = P.keyB ω.1 ω.2.1 ω.2.2 :=
  P.exists_game QA QB hA hB

/-- The bound on Eve's loss when she starts with a budget of `N` queries. The structure `Thresholds` holds, for each
remaining budget, her thresholds for heaviness and the constants of the analysis, with the inequalities between them. -/
def lossBound (c : Thresholds QA QB) (N : Nat) : Rat := c.u N + top c N

/-- **Step 2: the heavy-query attack.** Before each time step, and again before she guesses, Eve asks heavy queries
until none is left, with the threshold that `c` gives for her remaining budget. (`D.mass` is probability.)

This is where the independence of the oracle's answers is used. Take two executions that both fit her view. When no
query is heavy, they can nearly always exchange Bob's sides, and the exchange preserves probabilities
(`Game.pairs_swap`). Hence the next query is unlikely to be a common one that she has missed (`Game.fail_A`,
`Game.fail_B`), and at the end some guess that depends only on her view is nearly as good as Alice's key (`Game.guess`).
Each heavy query is, with probability at least the threshold, one of the parties' queries that she does not yet know, so
she rarely uses up her budget. One potential accounts for both effects, by induction on time and budget. -/
theorem heavy_query_attack (D : Randomness Q A RA RB) (G : Game Q A RA RB Λ K QA QB) (c : Thresholds QA QB) (N : Nat) :
    ∃ eve : Λ → QueryTree Q A K, (∀ x H, ((eve x).log H).length ≤ N) ∧
      D.mass (fun ω => G.sA ω = G.sB ω) - lossBound c N ≤ D.mass fun ω => (eve (G.tr ω)).run ω.2.2 = G.sB ω := by
  obtain ⟨ω⟩ : Nonempty (Execution Q A RA RB) := nonempty_of_total D.mass_true
  refine ⟨fun x => G.eveT D c (G.sB ω) x G.T N [], fun x H => G.eve_lenT D c _ x H _ _ _, ?_⟩
  have bound := G.attackT D c (G.sB ω) (G.tr ω) N
  rw [D.mass_true] at bound
  unfold lossBound top
  grind

/-- Steps 1 and 2 together: any choice of thresholds gives an attack on the protocol. -/
theorem broken_of_thresholds (D : Randomness Q A RA RB) (P : Protocol Q A M K RA RB)
    (hA : ∀ a b H, P.costA a b H ≤ QA) (hB : ∀ a b H, P.costB a b H ≤ QB)
    {c : Thresholds QA QB} {N : Nat} {γ : Rat} (small : lossBound c N ≤ γ) : Broken D P N γ := by
  obtain ⟨G, transcript, keyA, keyB⟩ := one_query_at_a_time P hA hB
  obtain ⟨eve, budget, wins⟩ := heavy_query_attack D G c N
  refine ⟨eve, budget, ?_⟩
  simp only [D.Pr_eq_mass]
  simp only [transcript, keyA, keyB] at wins
  grind

/-- **Step 3: a rising threshold.** Eve begins with a threshold proportional to `γ` and raises it as she spends her
budget. The bound on her expected number of further queries applies afresh at every stage, so long attacks are rare, and
a higher threshold during them increases her loss only by a constant factor. Then `42 QA QB / γ` queries give loss
`γ`. -/
theorem rising_thresholds (hA : 0 < QA) (hB : 0 < QB) {γ : Rat} (pos : 0 < γ) (le_one : γ ≤ 1) :
    ∃ (c : Thresholds QA QB) (N : Nat), N * γ ≤ 42 * QA * QB ∧ lossBound c N ≤ γ := by
  obtain ⟨c, N, _, few, small, _⟩ := thresholds_linear hA hB (β := 1) Rat.le_refl pos le_one
  exact ⟨c, N, by rwa [Rat.mul_one] at few, small⟩

/-- A second choice of thresholds, whose bound is the better one when `γ` is near 1. -/
theorem thresholds_for_large_loss (hA : 0 < QA) (hB : 0 < QB) {γ : Rat} (pos : 0 < γ) (le_one : γ ≤ 1) :
    ∃ (c : Thresholds QA QB) (N : Nat), N * (γ * γ) ≤ 17 * QA * QB ∧ lossBound c N ≤ γ :=
  thresholds_quadratic hA hB pos le_one

end
end RandomOracle

open RandomOracle in
/-- **The bound.** Eve runs the heavy-query attack with whichever choice of thresholds needs fewer queries. -/
theorem random_oracle_upper_bound : Statements.RandomOracleUpperBound := by
  intro Q A M K RA RB _ _ _ _ _ D P QA QB γ hA hB pos le_one costA costB
  obtain ⟨c, N, few, small⟩ := rising_thresholds hA hB pos le_one
  obtain ⟨c', N', few', small'⟩ := thresholds_for_large_loss hA hB pos le_one
  rcases Rat.le_total (a := N) (b := N') with h | h
  · exact ⟨N, few, Rat.le_trans (Rat.mul_le_mul_of_nonneg_right h (Rat.le_of_lt (Rat.mul_pos pos pos))) few',
      broken_of_thresholds D P costA costB small⟩
  · exact ⟨N', Rat.le_trans (Rat.mul_le_mul_of_nonneg_right h (Rat.le_of_lt pos)) few, few',
      broken_of_thresholds D P costA costB small'⟩

end Walking
