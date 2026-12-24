import MerkleOptimal.Sequential.Moves

/-!
# Eve's loss is at most the initial reserves

This is Lemma 9.1. By backward induction over Eve's moves, the potential has a nonnegative mean in each of her states.
At the start, that is a bound on her loss.
-/

namespace MerkleOptimal.Stepwise.Sandwich
open Finset

variable {Q E C M K : Type} [Fintype Q] [DecidableEq Q] [Fintype E] [DecidableEq E] [Fintype C] {O : Oracle Q E}
  {S : Stepwise O C M K} {lower upper : S.Execution → ℝ} (sandwich : S.Sandwich lower upper) {V : ℝ}
include sandwich

/-- In every state of Eve, the potential has a nonnegative mean over her cell. -/
theorem potential_nonneg {s : Stage} {later : List Stage} (feasible : Feasible (O.β * S.pairs) V s later)
    {c : S.Cell} {X : Finset Q} (hc : c.OfEve X) (y : S.Execution → ℝ)
    (accumulated : ∀ e : S.Execution, e.overlap c.time (O.read X e.table) ≤ y e) :
    0 ≤ ∑ e ∈ c.executions, Φ lower upper V s later X y c e := by
  have hy e (he : e ∈ c.executions) : e.overlap c.time c.known ≤ y e := hc.read_eq he ▸ accumulated e
  match found : c.firstHeavy (s.ε / O.β), later, feasible with
  | some q, [], .last valid last =>
    -- She gives up.
    exact sum_nonneg fun e he =>
      add_nonneg (mul_nonneg (sandwich.upper_nonneg e) (ind_nonneg _)) (sandwich.giving_up valid hy last he)
  | some q, s' :: later, .cons valid next feasible =>
    -- She asks `q`.
    have after := sum_nonneg_of_cells (hc.splits le_rfl (subset_insert q X)) (Φ lower upper V s' later (insert q X) y)
      fun d => potential_nonneg feasible (d.cell_ofEve hc.time_le _) y fun e =>
        (e.overlap_anti _ (O.read_mono (subset_insert q X) _)).trans (accumulated e)
    simp only [Φ, sum_add_distrib] at after ⊢
    refine after.trans (add_le_add ?_ (sandwich.asking valid hy hc next (Cell.heavy_of_firstHeavy found)))
    exact sum_le_sum fun e he => by rw [List.map_cons, hc.outcome_of_heavy he found]
  | none, later, feasible =>
    obtain lt | final := hc.time_le.lt_or_eq
    · -- She lets a step pass.
      let y' (e : S.Execution) := y e + e.newOverlap c.time (O.read X e.table)
      have after := sum_nonneg_of_cells (hc.splits (c.time.le_add_right 1) subset_rfl) (Φ lower upper V s later X y')
        fun d => potential_nonneg feasible (d.cell_ofEve (t := c.time + 1) lt X) y' fun e => by
          simp only [y', Execution.newOverlap]
          linarith [accumulated e]
      simp only [Φ, sum_add_distrib]
      refine after.trans (le_of_eq_of_le ?_ (add_le_add le_rfl (sandwich.waiting feasible.valid hy hc found)))
      rw [← sum_add_distrib]
      exact sum_congr rfl fun e he => by rw [Φ, hc.outcome_of_light he lt found, ← hc.read_eq he]
    · -- She guesses.
      exact (sandwich.guessing feasible.valid hy hc final found).trans_eq
        (sum_congr rfl fun e he => by rw [Φ, hc.outcome_final he final found])
termination_by (later.length, S.T - c.time)

/-- At the start the overlap is 0, so only the mass `upper e - lower e` has failed. The reserves are at most `V` on that
mass, and at most `s.W` on the rest. -/
theorem initial_potential_le {s : Stage} (valid : s.Valid V) (c : S.Cell) (e : S.Execution) (wins : Prop) :
    upper e * 𝟙[wins] + balance lower upper V s c 0 e ≤
      S.law.mass e * (𝟙[wins] - 𝟙[e.secret .alice = e.secret .bob] + s.W) + (1 + V) * (upper e - lower e) := by
  have reserves : s.c * e.unasked c.time + s.d * e.unfound c.known ≤ s.c * 2 + s.d * 2 :=
    add_le_add (mul_le_mul_of_nonneg_left (e.unasked_bounds _).2 valid.c_nonneg)
      (mul_le_mul_of_nonneg_left (e.unfound_bounds _).2 valid.d_nonneg)
  have agrees : 𝟙[e.secret .alice = e.secret .bob] - s.W ≤ 1 := (sub_le_self _ valid.W_nonneg).trans (ind_le_one _)
  simp only [balance, survival_zero, Stage.W] at agrees ⊢
  linarith [mul_le_mul_of_nonneg_left reserves (sandwich.upper_nonneg e),
    mul_le_of_le_one_right (sub_nonneg.2 (sandwich.le_upper e)) (ind_le_one wins),
    mul_le_of_le_one_right (sub_nonneg.2 (sandwich.lower_le e)) agrees]

/-- **Lemma 9.1 (potential).** With the thresholds of a feasible sequence for `μ = β Q_A Q_B`, Eve's loss is at most
`W₀`. The last term is zero except in Section 12. -/
theorem potential {s : Stage} {later : List Stage} (feasible : Feasible (O.β * S.pairs) V s later) :
    S.loss (fun m h => (S.attack (s.ε / O.β) (later.map (·.ε / O.β)) m).run h) ≤
      s.W + (1 + V) * ∑ e, (upper e - lower e) := by
  have start := sum_nonneg_of_cells (s := univ) (fun _ _ => subset_univ _) (Φ lower upper V s later ∅ fun _ => 0)
    fun d => sandwich.potential_nonneg feasible (d.cell_ofEve S.T.zero_le ∅) (fun _ => 0) (by simp)
  have bound := start.trans (sum_le_sum fun e _ => sandwich.initial_potential_le feasible.valid _ e _)
  simp only [sum_add_distrib, ← mul_sum, ← Law.ex_eq_sum_mass, Law.ex_add, Law.ex_sub, Law.ex_const] at bound
  simp only [loss, run_attack, pr_eq_ex_ind]
  linarith

/-- So a feasible sequence of length `N` breaks the protocol. Eve asks at most `N` heavy queries, and `reads` bounds
what she asks in all. -/
theorem broken {s : Stage} {N : ℕ} {γ queries : ℝ} (begins : s.Begins (O.β * S.pairs) V N)
    (small : s.W + (1 + V) * ∑ e, (upper e - lower e) ≤ γ) (reads : ∀ X h, #X ≤ N → #(O.read X h) ≤ queries) :
    S.Broken γ queries := by
  obtain ⟨later, feasible, rfl⟩ := begins
  refine ⟨_, fun m h => ?_, (sandwich.potential feasible).trans small⟩
  obtain ⟨X, few, count⟩ := S.length_asked_attack (s.ε / O.β) (later.map (·.ε / O.β)) m h
  exact count ▸ reads X h (by simpa using few)

end MerkleOptimal.Stepwise.Sandwich
