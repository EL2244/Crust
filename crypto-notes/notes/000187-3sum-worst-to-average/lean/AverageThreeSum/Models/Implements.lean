import AverageThreeSum.Cost.OneSided
import AverageThreeSum.Models.Calls
import AverageThreeSum.Weakening
import Shared.Complexity.WordRAM.Fast.Step

/-!
# From the statements to a model, and back

The reductions are built once, in an arbitrary `Model` of the companion note 000076. If that model *implements* time or size,
then a solver in the sense of the statements can be called in it, and what is computed in it is computed in the sense of
the statements.
-/

noncomputable section
namespace AverageThreeSum
open MerklePuzzles Filter

attribute [local instance low] Written.same

variable {X Y : ℕ → Type} [∀ N, Written (X N)] [∀ N, Written (Y N)] {A : ∀ N, X N → Law (Y N)} {cost : Cost}
  {Q R : ℕ → Problem} {good : Set ℕ} {a b s t x ι ϑ τ : ℝ}

/-- An algorithm has to write its output. -/
theorem Cost.AtMost.output_le (h : cost.AtMost A a) : ∀ᶠ n in atTop, X n → Written.length (Y n) ≤ ⌊(n : ℝ) ^ a⌋₊ := by
  cases cost with
  | size => exact Eventually.mono h fun n h _ => le_of_add_le_right h.1
  | time =>
    obtain ⟨machine, runs⟩ := h
    filter_upwards [runs] with n runs x
    obtain ⟨y, possible⟩ := (A n x).support_nonempty
    have printed : cells y ∈ ((A n x).map cells).support := Law.mem_support_map.2 ⟨y, possible, rfl⟩
    obtain ⟨_, output⟩ := mem_support_law.1 ((runs x).2 ▸ printed)
    simpa [cells] using (congrArg List.length output).ge.trans (machine.program.length_output_le ..)

/-- At the large `good` lengths, an algorithm of cost `N ^ τ` solves `Q` with error at most `N ^ (-5)`. -/
def Reliably (good : Set ℕ) (cost : Cost) (Q : ℕ → Problem) (τ : ℝ) : Prop :=
  ∃ B : Algorithm Q, cost.AtMost B τ ∧ ∀ᶠ N in atTop, N ∈ good → 1 - 1 / (N : ℝ) ^ 5 ≤ (Q N).success (B N)

theorem Reliably.solvable : Reliably .univ cost Q τ → Solvable cost Q τ
  | ⟨B, cheap, correct⟩ => HasSolver.less ⟨B, cheap, correct.mono fun _ h => h trivial⟩ (by growth)

/-- A problem that is solved without help reduces to any other. -/
theorem Reliably.reduces : Reliably .univ cost Q τ → Reduces cost Q τ R ϑ x ι
  | ⟨B, cheap, correct⟩ => fun _ _ => ⟨B, cheap, correct.mono fun _ h _ => h trivial⟩

variable [Scale] [Model]

/-- A bound on the cost can be rounded up to a number that the model can compute. -/
theorem exists_clock {T : ℕ → ℕ} (h : Grows T b) (lt : b < a) : ∃ t, KnownLength t a ∧ ∀ᶠ N in atTop, T N ≤ t N := by
  obtain ⟨c, above, below⟩ := exists_between lt
  obtain ⟨t, param, grows, enough⟩ := exists_param_between (h.nonneg.trans above.le) below
  exact ⟨t, ⟨param.runs, grows⟩, (h.le c above).mono fun N le => Nat.cast_le.1 (le.trans (enough N).2)⟩

/-- The model at hand measures the given cost, up to factors `N ^ o(1)`. -/
class Implements (cost : Cost) : Prop where
  /-- The model can run an algorithm on instances of any size `n` that it can compute. -/
  realized {X Y : ℕ → Type} [∀ n, Written (X n)] [∀ n, Written (Y n)] {A : ∀ n, X n → Law (Y n)} {n : ℕ → ℕ}
    {ϑ a b : ℝ} : cost.AtMost A ϑ → Param n → Tendsto n atTop atTop → Grows (fun N => ⌊(n N : ℝ) ^ ϑ⌋₊) b → b < a →
    KnownLength (fun N => Written.length (X (n N))) a → Realized a fun N => A (n N)
  /-- What the model does at a cost that is at least linear can be done at nearly the same cost. -/
  atMost {X Y : ℕ → Type} [∀ N, Written (X N)] [∀ N, Written (Y N)] {A : ∀ N, X N → Law (Y N)} {a τ : ℝ} :
    Realized a A → 1 ≤ a → a < τ →
    KnownLength (fun N => Written.length (X N)) a → KnownLength (fun N => Written.length (Y N)) a → cost.AtMost A τ

/-! ## The hypothesis of a theorem -/

theorem Cost.AtMost.callable_at [Implements cost] (h : cost.AtMost A τ) (nonneg : 0 ≤ τ) {n : ℕ → ℕ} [param : Param n]
    {ι : ℝ} (grows : Grows n ι) (large : Tendsto n atTop atTop) (lt : ι * τ < a) : Callable a fun N => A (n N) := by
  obtain ⟨t, known, enough⟩ := exists_clock (grows_floor_rpow grows nonneg) lt
  refine ⟨⟨t, known, ?_⟩, Implements.realized h param large (grows_floor_rpow grows nonneg) lt⟩
  filter_upwards [large.eventually h.output_le, enough] with N short enough x using (short x).trans enough

/-- Calling an algorithm at the length `N` itself. -/
theorem Cost.AtMost.callable [Implements cost] (h : cost.AtMost A τ) (nonneg : 0 ≤ τ) (lt : τ < a) : Callable a A :=
  h.callable_at nonneg Grows.length tendsto_id (by rwa [one_mul])

/-- The problem `R` has a solver that can be called at the cost `N ^ (s + o(1))`. At the `good` lengths, its success is
at least `1 / T = N ^ (-x - o(1))`. -/
structure SolverAt (good : Set ℕ) (R : ℕ → Problem) (s x : ℝ) : Prop where
  solver : ∃ (A : Algorithm R) (T : ℕ → ℕ), Callable s A ∧ Param T ∧ Grows T x ∧
    ∀ᶠ N in atTop, N ∈ good → 1 ≤ T N * (R N).success (A N)

/-- Running a solver on instances of size `n = N ^ ι` multiplies its exponents by `ι`. -/
theorem Cost.AtMost.solverAt [Implements cost] {A : Algorithm R} (h : cost.AtMost A ϑ) {n : ℕ → ℕ} [Param n] {ι y : ℝ}
    (grows : Grows n ι) (large : Tendsto n atTop atTop) (nonneg : 0 ≤ ϑ ∧ 0 ≤ x) (slower : ι * ϑ < s)
    (weaker : ι * x < y) : SolverAt {N | (n N : ℝ) ^ (-x) ≤ (R (n N)).success (A (n N))} (fun N => R (n N)) s y := by
  obtain ⟨T, param, chance, enough⟩ := exists_reciprocal grows large nonneg.2 weaker
  exact ⟨_, T, h.callable_at nonneg.1 grows large slower, param, chance,
    enough.mono fun N enough works => enough.trans (mul_le_mul_of_nonneg_left works (Nat.cast_nonneg _))⟩

/-! ## The conclusion of a theorem -/

variable [∀ N, Stored (X N)] [∀ N, Stored (Y N)] (cost : Cost) [Implements cost] [input : Legible X s]

section
variable [output : Legible Y t] {f : ∀ N, X N → Y N} {correct : ∀ N, X N → Y N → Prop}

private theorem Cost.atMost_of_realized (h : Realized a A) (lt : a < τ) (le : max 1 (max s t) ≤ a) : cost.AtMost A τ :=
  Implements.atMost h (by exponents) lt input.readable.known.mono output.readable.known.mono

theorem Cost.atMost_of_fast (h : Fast a f) (lt : a < τ) (le : max 1 (max s t) ≤ a := by exponents) :
    cost.AtMost (fun N x => Law.pure (f N x)) τ :=
  cost.atMost_of_realized (h.realized (hX := input.readable) (hY := output.readable)) lt le

/-- Fair coins give a sampler's distribution only up to a negligible distance. -/
theorem Cost.exists_close (h : Samples a A) (lt : a < τ) (le : max 1 (max s t) ≤ a := by exponents) :
    ∃ (B : ∀ N, X N → Law (Y N)) (ε : ℕ → ℝ), cost.AtMost B τ ∧ Negligible ε ∧ ∀ N x, Close (ε N) (A N x) (B N x) :=
  let ⟨B, ε, realized, close⟩ := h.realized (hX := input.readable) (hY := output.readable)
  ⟨B, ε, cost.atMost_of_realized realized lt le, close⟩

/-- It is enough to compute a correct output in the model. -/
theorem Cost.reliably [∀ N, Nonempty (X N)] (h : Computes (atLarge good) a f) (spec : ∀ N x, correct N x (f N x))
    (lt : a < τ) (le : max 1 (max s t) ≤ a := by exponents) :
    Reliably good cost (fun N => worstCase (correct N)) τ := by
  obtain ⟨A, ε, samples, small, likely⟩ := h
  obtain ⟨B, δ, cheap, small', close⟩ := cost.exists_close samples lt le
  refine ⟨B, cheap, ?_⟩
  filter_upwards [eventually_inf_principal.1 likely, eventually_gt_atTop 0,
    ((small.add small').mul (Param.poly (m := fun N => N ^ 5))).eventually_le one_pos] with N likely pos small mem
  refine le_success_worstCase.2 fun x => ?_
  have error : ε N + δ N ≤ 1 / (N : ℝ) ^ 5 :=
    (le_div_iff₀' (pow_pos (Nat.cast_pos.2 pos) 5)).2 (by exact_mod_cast small)
  have right : (A N x).pr (· = f N x) ≤ (A N x).pr (correct N x) := Law.pr_mono _ fun _ eq => eq ▸ spec N x
  linarith [likely mem x, (A N x).pr_not (· = f N x), (close N x).pr_le (correct N x)]

end

open Classical in
theorem Cost.decides [∀ N, Nonempty (X N)] {yes : ∀ N, X N → Prop} (h : Computes (atLarge good) a yes) (lt : a < τ)
    (le : max 1 s ≤ a := by exponents) : Reliably good cost (fun N => decision (yes N)) τ :=
  cost.reliably (h.step fun _ _ holds => decide holds) (fun _ _ => decide_eq_true_iff) lt

end AverageThreeSum
