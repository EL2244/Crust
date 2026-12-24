import AverageThreeSum.Method.Solvers
import AverageThreeSum.Sums.Sample
import MerklePuzzles.Method.FunctionCost

/-! # The cost of listing with the solver (Lemma 6.7) -/

noncomputable section
namespace AverageThreeSum
open MerklePuzzles Filter
set_option synthInstance.maxSize 2000

variable [Scale] [Model] {n q ν d : ℕ → ℕ} [Param n] [∀ N, Fact (q N).Prime] [Param q] [Small q] [Param ν] [Small ν]
  [Param d] [Small d] {good : Set ℕ} {ι σ s x : ℝ}

-- The places and the entries of a table.
set_option quotPrecheck false
local notation "G" => fun N => Fin (ν N) → ZMod (q N)
local notation "V" => fun N => Fin (d N) → ZMod (q N)

/-- Preparing the solver's list takes a sort, to find the positions that were drawn before. -/
theorem prints_askSolver [Grows n ι] [Grows (fun N => q N ^ ν N) σ]
    {A : ∀ N, (Fin (n N) → G N × V N) × G N × V N → Law (Set (Triple (n N)))} (cost : Prints s A) (reads : ι ≤ s) :
    Prints s fun N (p : Sample (n N) (G N) × (Fin (n N) → V N)) => askSolver (A N) p.1 p.2 := by
  have := cost.nonneg
  have positions : Fast s fun N
    (p : (Sample (n N) (G N) × (Fin (n N) → V N)) × (Fin 3 → G N × V N) × (Fin (n N) → V N)) => p.1.1 := Fast.of_local
  have list := (Fast.first positions positions).step fun N p earliest =>
    (fun u => ((p.1.1 u).2, if earliest u = some u then p.1.2 u else p.2.2 u) + p.2.1 (p.1.1 u).1, ∑ t, p.2.1 t)
  refine Prints.draw (cost.comp (list.of_eq fun N p => Prod.ext (funext fun u => ?_) rfl))
  simp only [shifted, refresh, first_eq_some, true_and, ne_eq]

/-- **Lemma 6.7.** With arrays of length `r ≥ n / p`, about `(r / n)³ / p` calls to the solver list all the zeros of a
uniform table. -/
theorem Searches.listsTriples (h : Searches good (fun N (I : Triple (n N)) => I.val) (fun N => G N × V N) s x)
    (size : About n ι) (pos : 0 < ι) (length : About (fun N => q N ^ ν N) σ) (long : ι + x < σ) :
    ListsZeros good (fun N => triples (G N)) V (x + 3 * (σ - ι) + s) := by
  obtain ⟨reads, A, T, cost, _, chance, succeeds⟩ := h
  replace reads : ι ≤ s := size.le_of_grows reads.grows
  have := size.grows
  have := length.grows
  have := chance.nonneg
  obtain ⟨t, _, _, trials⟩ : ∃ t, Param t ∧ Grows t (x + 3 * (σ - ι)) ∧
      ∀ N, t N = (repetitions N + 1) * T N * (9 * (q N ^ ν N / n N + 1)) ^ 3 :=
    have := Param.pow length.grows.poly
    have := size.grows_div length.grows (by linarith)
    ⟨_, inferInstance, .infer, fun _ => rfl⟩
  refine ⟨.infer, fun N W => collect fun _ : Fin (t N) => sampleTrial (A N) W, _, ?cost, negligible_exp, ?misses⟩
  case cost =>
    -- The entries for all the samples are looked up together, since a circuit cannot read the table once for each.
    have samples : Fast (x + 3 * (σ - ι) + s)
        fun N (p : Table (Fin 3) (G N) (V N) × (Fin (t N) → Sample (n N) (G N))) i => (p.2 i, fun u => p.1 (p.2 i u)) :=
      Fast.of_local
    have one := (prints_askSolver cost reads).image fun N p I => ((p.1 (I.val 0)).2, (p.1 (I.val 1)).2)
    simp only [sampleTrial, collect_bind]
    exact Prints.draw (Prints.each samples one)
  case misses =>
    have needed : Grows (fun N => (repetitions N + 1) * T N * n N) (ι + x) := .infer
    filter_upwards [succeeds, size.exceeds (.const 3) pos, length.exceeds needed long] with N succeeds three long mem
    have places : Fintype.card (G N) = q N ^ ν N := card_eq_count _
    refine samples_miss (A N) (long.trans places.ge) three ?_ ?_
    · push_cast
      rw [mul_assoc]
      exact le_mul_of_one_le_right (by positivity) (succeeds mem)
    · rw [places, trials, mul_assoc (_ * T N)]
      refine Nat.mul_le_mul_left _ ?_
      generalize q N ^ ν N = r
      calc (3 * r) ^ 3 ≤ (3 * (n N * (r / n N + 1))) ^ 3 := by gcongr; exact (Nat.lt_mul_div_succ _ (by omega)).le
        _ = (3 * (r / n N + 1)) ^ 3 * n N ^ 3 := by ring
        _ ≤ (3 * (r / n N + 1)) ^ 3 * (27 * Fintype.card (Triple (n N))) :=
          Nat.mul_le_mul_left _ (cube_le_card_triple three)
        _ = _ := by ring

end AverageThreeSum
