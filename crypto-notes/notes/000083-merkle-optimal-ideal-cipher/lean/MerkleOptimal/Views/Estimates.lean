import MerkleOptimal.Views.Failure

/-!
# The three estimates

These are (Heavy query), (Time step) and (Output) of Section 9, in a form that the attack in batches uses too. Each
moves from the executions that have not failed to the idealized distribution, where a heavy query is likely and Bob
cannot aim, and then returns to real probabilities. The two attacks use Lemmas 8.1 to 8.3 only through these.

Outside Section 12, `upper e` is the probability of the execution `e`, and `lower e * survival (y e)` is that of `e` and
no failure so far.
-/

noncomputable section
namespace MerkleOptimal.Stepwise
open Finset

variable {Q E C M K : Type} [Fintype Q] [DecidableEq Q] [Fintype E] [DecidableEq E] [Fintype C]
  {O : Oracle Q E} {S : Stepwise O C M K}

/-- The quantity `bad` for the two views of an execution. -/
def Cell.badIn (c : S.Cell) (e : S.Execution) : ℝ :=
  ∑ i : Party, ∑ x ∈ c.hidden (e.view i.other c.time), c.likelihood i x

theorem Cell.badIn_nonneg (c : S.Cell) (e : S.Execution) : 0 ≤ c.badIn e := by unfold badIn; positivity

theorem Cell.badIn_eq (c : S.Cell) (i : Party) (e : S.Execution) :
    c.badIn e = c.bad i (e.view i c.time) (e.view i.other c.time) := by rw [badIn, i.sum_eq, Party.other_other, bad]

namespace Sandwich
variable {lower upper y : S.Execution → ℝ} (sandwich : S.Sandwich lower upper) {c : S.Cell} {X : Finset Q}
  (hc : c.OfEve X) (hy : ∀ e ∈ c.executions, e.overlap c.time c.known ≤ y e) (i : Party)
include sandwich hc hy

/-- From the executions that have not failed to the idealized distribution. -/
theorem idealize (f : View C E → View C E → ℝ) (nonneg : ∀ u v, 0 ≤ f u v) :
    ∑ e ∈ c.executions, lower e * survival (y e) * f (e.view i c.time) (e.view i.other c.time) ≤
      ∑ u, ∑ v, c.Γ i u v * f u v :=
  (c.sum_by_views i _ f).trans_le <| sum_le_sum fun u _ => sum_le_sum fun v _ =>
    mul_le_mul_of_nonneg_right (sandwich.two_sided_bound hc hy i u v).1 (nonneg u v)

/-- From the idealized distribution back to all executions. -/
theorem realize (f : View C E → View C E → ℝ) (nonneg : ∀ u v, 0 ≤ f u v) :
    ∑ u, ∑ v, c.Γ i u v * f u v ≤ ∑ e ∈ c.executions, upper e * f (e.view i c.time) (e.view i.other c.time) :=
  (c.sum_by_views i _ f).ge.trans' <| sum_le_sum fun u _ => sum_le_sum fun v _ =>
    mul_le_mul_of_nonneg_right (sandwich.two_sided_bound hc hy i u v).2 (nonneg u v)

/-- **(Heavy query).** A query that is likely in the idealized distribution really does find one of the party's
entries. -/
theorem heavy_query (x : Q) :
    c.likelihood i x * ∑ e ∈ c.executions, lower e * survival (y e) ≤
      ∑ e ∈ c.executions, upper e * 𝟙[x ∈ c.hidden (e.view i c.time)] :=
  calc _ ≤ c.likelihood i x * c.total := by
        gcongr
        simpa [c.total_eq i] using sandwich.idealize hc hy i (fun _ _ => 1) fun _ _ => zero_le_one
    _ = ∑ u, ∑ v, c.Γ i u v * 𝟙[x ∈ c.hidden u] := by
        simp only [Cell.likelihood, Cell.marginal, sum_mul, ← Cell.total_mul_ν, mul_rotate c.total]
    _ ≤ _ := sandwich.realize hc hy i (fun u _ => 𝟙[x ∈ c.hidden u]) fun _ _ => ind_nonneg _

/-- **(Time step).** The active party is unlikely to cause the first failure, unless the idle party has likely
queries. -/
theorem time_step (idle : S.active c.time ≠ i) :
    ∑ e ∈ c.executions, lower e * e.fails c.time c.known (y e) * max 0 (1 - c.badIn e) ≤
      ∑ e ∈ c.executions, upper e * ∑ q ∈ e.asks i.other c.time, ∑ x, O.ω q x * c.likelihood i x := by
  let asks := S.asks i.other c.messages
  simp only [c.badIn_eq i]
  calc _ ≤ ∑ u, ∑ v, c.Γ i u v * (∑ q ∈ asks v, ∑ x ∈ c.hidden u, O.ω q x) * max 0 (1 - c.bad i u v) :=
        (c.sum_by_views i _ fun u v => max 0 (1 - c.bad i u v)).trans_le <| sum_le_sum fun u _ => sum_le_sum fun v _ =>
          mul_le_mul_of_nonneg_right (sandwich.first_failure_le hc hy i u v idle) (le_max_left _ _)
    _ ≤ ∑ u, ∑ v, c.Γ i u v * ∑ u', c.marginal i u' * ∑ q ∈ asks v, ∑ x ∈ c.hidden u', O.ω q x :=
        c.cannot_aim i fun _ _ => by positivity
    _ = ∑ u, ∑ v, c.Γ i u v * ∑ q ∈ asks v, ∑ x, O.ω q x * c.likelihood i x := by
        refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => congrArg _ ?_
        simp only [← sum_mul_ind_mem (c.hidden _), Cell.likelihood, mul_sum, mul_left_comm (O.ω _ _)]
        exact sum_comm.trans (sum_congr rfl fun _ _ => sum_comm)
    _ ≤ ∑ e ∈ c.executions, upper e * ∑ q ∈ asks (e.view i.other c.time), ∑ x, O.ω q x * c.likelihood i x :=
        sandwich.realize hc hy i _ fun _ _ => by positivity
    _ = _ := sum_congr rfl fun e he => by rw [Execution.asks, (c.mem_executions.1 he).1]

/-- **(Output).** If the execution has not failed, Eve guesses Bob's secret about as well as Alice does. -/
theorem output (final : c.time = S.T) :
    ∑ e ∈ c.executions, lower e * survival (y e) * (𝟙[e.secret .alice = e.secret .bob] * max 0 (1 - c.badIn e)) ≤
      ∑ e ∈ c.executions, upper e * 𝟙[c.guess = e.secret .bob] := by
  let s (i : Party) := S.secret i c.messages
  have secret (i : Party) {e : S.Execution} (he : e ∈ c.executions) : e.secret i = s i (e.view i c.time) := by
    rw [Execution.secret, ← final, (c.mem_executions.1 he).1]
  calc _ ≤ ∑ u, ∑ v, c.Γ .alice u v * (𝟙[s .alice u = s .bob v] * max 0 (1 - c.bad .alice u v)) :=
        le_of_eq_of_le (sum_congr rfl fun e he => by rw [secret _ he, secret _ he, c.badIn_eq .alice]; rfl)
          (sandwich.idealize hc hy .alice _ fun _ _ => by positivity)
    _ ≤ ∑ u, ∑ v, c.Γ .alice u v * ∑ u', c.marginal .alice u' * 𝟙[s .alice u' = s .bob v] := by
        simpa only [mul_assoc] using c.cannot_aim .alice fun u v => ind_nonneg (s .alice u = s .bob v)
    _ ≤ ∑ u, ∑ v, c.Γ .alice u v * 𝟙[c.guess = s .bob v] := c.independent_le_guess
    _ ≤ _ := (sandwich.realize hc hy .alice _ fun _ _ => ind_nonneg _).trans_eq
        (sum_congr rfl fun e he => by rw [secret _ he]; rfl)

end Sandwich
end MerkleOptimal.Stepwise
