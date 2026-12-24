import AverageThreeSum.Method.Residues
import AverageThreeSum.Sums.Forms
import AverageThreeSum.Sums.Tables

/-!
# The theorem for sums (Theorem 5.3 and Corollary 5.4)

We run the solver on lists of length `n = N ^ ι`. The tables are as long as the input or as the order of the solver's
group, whichever is larger, so the best choice is `ι = 1 / ρ`. Then:

1. Whatever its task is, the solver finds a triple with a given target (`IsListProblem.searches`).
2. A solver modulo `P` is as good as one for vectors (`Searches.of_residues`).
3. Run on many samples, it lists all the zeros of a uniform table (`Searches.listsTriples`).
4. These are subtracted from the total for all the copies of the input (`ListsZeros.clearsTable`).
5. Lists of integers or bit vectors reduce to tables (`SolvesTables.threeSum` and `SolvesTables.threeXor`).

Steps 3 and 4 are balanced in `Saves.solvesTables`. The copies use half of the solver's saving, and the short lists
divide the rest by `ρ`.
-/

noncomputable section
namespace AverageThreeSum
open MerklePuzzles Filter

section
variable {Γ : ℕ → Type} [∀ n, AddCommGroup (Γ n)] [∀ n, Finite (Γ n)] [∀ n, Written (Γ n)] {Q : ℕ → Problem} {ρ : ℝ}

/-- **Corollary 5.4 and Remark 6.10** follow from Theorem 5.3, by taking `x` small. -/
theorem ReducesToLists.of_reduces (pos : 0 < ρ) (large : Shared.ExponentAtLeast (fun n => Nat.card (Γ n)) 3)
    (reduces : ∀ (cost : Cost) (R : ℕ → Problem) (ϑ x τ : ℝ) (ι : ℚ), IsListProblem Γ R → 1 ≤ ϑ → 0 ≤ x →
      0 < ι → 2 * max 1 (ι * ρ) - ι * (2 - ϑ - 2 * x) / 2 < τ → Reduces cost Q τ R ϑ x ι) :
    ReducesToLists Γ Q ρ := by
  refine ⟨reduces, fun cost R ϑ τ problem linear solver lt => ?_⟩
  obtain ⟨δ, small, room⟩ := exists_pos_mul_lt (sub_pos.2 lt) (7 / (2 * ρ))
  have slack : 2 - τ < (2 - (ϑ + δ) - 2 * (3 * δ)) / 2 / ρ :=
    calc 2 - τ < (2 - ϑ) / (2 * ρ) - 7 / (2 * ρ) * δ := by linarith
      _ = _ := by field_simp; ring
  obtain ⟨ι, nonzero, short, long⟩ := exists_ratio pos slack
  have nonzero' : (0 : ℝ) < ι := by exact_mod_cast nonzero
  have shorter := max_eq_left short.le
  rcases problem with problem | rfl
  · exact (reduces cost R _ δ τ ι problem (by linarith) small.le nonzero
      (by linarith [mul_pos nonzero' small])).solvable nonzero' (solver δ small)
  · exact (reduces cost _ (ϑ + δ) (3 * δ) τ ι .plantedRecovery (by linarith) (by linarith) nonzero
      (by linarith)).solvable nonzero'
      ((solver δ small).recovery_of_plantedSearch (fun n => freeSums_tripleSum _ n) card_triple_le
        (by exact_mod_cast large) (by linarith))

/-- What the two parts of the theorem have in common: the number of copies, and step 1. The other steps are the
hypothesis `reduction`. -/
theorem reducesToLists [∀ n, Stored (Γ n)] [∀ n, Numbered (Γ n)] {P : ℕ → ℕ} (three : 3 ≤ ρ)
    (order : OrderBetween 3 ρ P) (card : ∀ n, count (Γ n) = P n)
    (group : ∀ [Scale] [Model] (n : ℕ → ℕ), (Param fun N => P (n N)) → Arithmetic fun N => Γ (n N))
    (textbook : ∀ cost τ, 2 < τ → Reliably .univ cost Q τ)
    (reduction : ∀ [Scale] [Model] (cost : Cost) [Implements cost] {good : Set ℕ} {n : ℕ → ℕ} {g k a τ : ℝ},
      (Param fun N => P (n N)) → Grows (fun N => P (n N)) g → Saves good (fun N => Γ (n N)) g k →
      1 ≤ g → 0 < k → 2 * g - k < a → g ≤ a → a < τ → Reliably good cost Q τ) : ReducesToLists Γ Q ρ := by
  have large : Shared.ExponentAtLeast (fun n => Nat.card (Γ n)) 3 := by
    simpa only [natCard_eq_count, card] using order.lower
  have pos : 0 < ρ := by linarith
  refine .of_reduces pos large fun cost R ϑ x τ ι problem linear nonneg nonzero lt => ?_
  rcases lt_or_ge 2 τ with slow | fast
  · exact (textbook cost τ slow).reduces
  -- The tables have length `N ^ g`. Choose the number `N ^ k` of copies.
  have one := le_max_left 1 (ι * ρ)
  have short := le_max_right 1 (ι * ρ)
  generalize max 1 (ι * ρ) = g at lt one short
  obtain ⟨a, above, below⟩ := exists_between lt
  obtain ⟨k, enough, afforded⟩ := exists_between (sub_lt_comm.1 above)
  have copies : 0 < k := by linarith
  replace nonzero : (0 : ℝ) < ι := by exact_mod_cast nonzero
  have third : (ι : ℝ) ≤ g / 3 := by linarith [mul_le_mul_of_nonneg_left three nonzero.le]
  have gains : 0 < 2 - ϑ - 2 * x := (mul_pos_iff_of_pos_left nonzero).1 (by linarith)
  have saving : 2 * k < ι := by linarith [mul_le_mul_of_nonneg_left (show 2 - ϑ - 2 * x ≤ 1 by linarith) nonzero.le]
  refine order.reduces ι ⟨nonzero, by linarith⟩ ⟨pos.le, by linarith, nonneg⟩
    fun good n _ _ known size elements solver => ?_
  have searches : SearchesLists good n (fun N => Γ (n N)) (2 * (ι - k)) :=
    problem.searches solver linear ⟨nonneg, by linarith⟩ large size nonzero (group n known) (by linarith)
  exact reduction cost known (elements.mono short) ⟨n, ι, ‹_›, size, third, searches⟩
    one copies (by linarith) (by linarith) below

end

/-- **Remark 6.10** holds because a uniform list has at most 8/3 solutions on average. -/
theorem planted_search : PlantedSearch := fun Γ _ _ _ n p large pos A finds => by
  have triples : 6 * Fintype.card (Triple n) ≤ n ^ 3 :=
    (six_mul_card_triple n).trans_le (by rw [pow_three']; gcongr <;> omega)
  have sparse : density (Triple n) Γ ≤ 8 / 3 :=
    (div_le_div_iff₀ (Nat.cast_pos.2 Nat.card_pos) three_pos).2 (by norm_cast; omega)
  exact le_of_eq_of_le (by ring) ((freeSums_tripleSum Γ n).recovery_of_plantedSearch sparse pos finds)

theorem Saves.of_residues [Scale] [Model] {good : Set ℕ} {P : ℕ → ℕ} [Param P] [∀ N, NeZero (P N)] {g k : ℝ}
    (h : Saves good (fun N => ZMod (P N)) g k) (m : ℕ → ℕ) [Param m] [Small m]
    (poly : Poly fun N => fieldSize 3 N ^ m N) (enough : ∀ N, P N ≤ fieldSize 3 N ^ m N) :
    Saves good (fun N => Fin (m N) → ZMod (fieldSize 3 N)) g k :=
  let ⟨n, ι, param, size, third, solvers⟩ := h
  have : Sized (fun N => Triple (n N)) 0 := .infer
  ⟨n, ι, param, size, third, solvers.imp fun _ ⟨s, x, saving, solver⟩ =>
    ⟨s, x, saving, solver.of_residues (fun _ => Triple.injective) three_pos m poly (.of_forall enough)⟩⟩

/-- **Theorem 5.3(b) and Corollary 5.4.** The field has about `3 log N` elements. -/
theorem sums : Sums := fun _ P _ three order Q problem c =>
  reducesToLists three order (fun _ => rfl) (group := fun _ _ => .residues _)
    (textbook := fun cost _ slow => threeSum_quadratic cost slow Q problem c)
    (reduction := fun cost _ _ _ _ _ _ _ _ elements solver one pos enough linear lt => by
      obtain ⟨m, _, _, vectors, more⟩ := exists_pow_ge (fieldSize 3) _ elements
      have tables := (solver.of_residues m vectors.poly more).solvesTables vectors one pos enough linear
      exact tables.threeSum cost (one.trans linear) lt Q problem c)

theorem param_of_two_pow [Scale] [Model] {m : ℕ → ℕ} (h : Param fun N => 2 ^ m N) : Param m ∧ Small m :=
  let ⟨_, _⟩ := h.poly
  have := Param.log (h := h) (k := fun _ => 2) fun _ => le_rfl
  ⟨.of_eq (fun N => Nat.log 2 (2 ^ m N)) fun _ => Nat.log_pow one_lt_two _,
    .of_le (fun N => Nat.log 2 (2 ^ m N)) fun _ => (Nat.log_pow one_lt_two _).ge⟩

/-- **Theorem 5.3(a) and Corollary 5.4.** The field has two elements, and step 2 is not needed. -/
theorem xors : Xors := fun _ m three order Q problem c =>
  reducesToLists three order (fun _ => rfl)
    (group := fun _ known => let ⟨_, _⟩ := param_of_two_pow known; .bits _ known.poly)
    (textbook := fun cost _ slow => threeXor_quadratic cost slow Q problem c)
    (reduction := fun cost _ _ _ _ _ _ _ known elements solver one pos enough linear lt => by
      obtain ⟨_, _⟩ := param_of_two_pow known
      have tables := solver.solvesTables (q := fun _ => 2) elements one pos enough linear
      exact tables.threeXor cost (one.trans linear) lt Q problem c)

end AverageThreeSum
