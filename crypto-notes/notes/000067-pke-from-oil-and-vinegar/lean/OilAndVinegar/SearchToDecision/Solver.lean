import OilAndVinegar.SearchToDecision.FixedKey
import OilAndVinegar.SearchToDecision.Guess

/-!
# The solver (Section 6.2, "The circuit")

The solver makes `m` attempts, each with its own `π`. An attempt finds the entries of `U` one by one, and the solver
outputs the first attempt that is a solution. It can fail only if no `π` is invertible on the oil space, or if the
attempt with an invertible `π` gets an entry wrong.

Only union bounds connect the different attempts, entries and guesses. So they all share their coins here, apart from
`π`.
-/

noncomputable section
namespace OilAndVinegar.Search
open Complexity Matrix Submodule

-- Samples and coins are long tuples of matrices, so their instances are large.
set_option synthInstance.maxSize 2000

variable {F : Type} [Field F] {n o K v t k m : ℕ}

/-! ## Choosing among the attempts -/

open Classical in
/-- The first of the attempts that is a solution, or 0 if none is. -/
def firstSolution (M : Fin K → Matrix (Fin n) (Fin n) F) (attempts : Fin m → Fin o → Fin n → F) : Fin o → Fin n → F :=
  ((List.ofFn attempts).find? fun B => IsSolution M B).getD 0

theorem isSolution_firstSolution {M : Fin K → Matrix (Fin n) (Fin n) F} {attempts : Fin m → Fin o → Fin n → F}
    (j : Fin m) (solves : IsSolution M (attempts j)) : IsSolution M (firstSolution M attempts) := by
  classical
  obtain ⟨B, found⟩ : ∃ B, ((List.ofFn attempts).find? fun B => IsSolution M B) = some B :=
    Option.isSome_iff_exists.1 (List.find?_isSome.2 ⟨attempts j, by simp, by simpa⟩)
  rw [firstSolution, found]
  simpa using List.find?_some found

variable [Fintype F]

/-! ## A random `π` is often invertible on the oil space -/

/-- `π` is invertible on `O`: the columns of some `U` with `π U = I` span `O`. -/
def InvertibleOn (π : Matrix (Fin o) (Fin n) F) (O : Submodule F (Fin n → F)) : Prop :=
  ∃ U : Matrix (Fin n) (Fin o) F, π * U = 1 ∧ span F (Set.range U.col) = O

/-- If the columns of `B` are a basis of `O`, then `π B` is a uniform square matrix, and so it is often invertible. -/
theorem quarter_le_pr_invertibleOn {O : Submodule F (Fin n → F)} (dimension : Module.finrank F O = o) :
    1 / 4 ≤ (unif (Matrix (Fin o) (Fin n) F)).pr (InvertibleOn · O) := by
  obtain ⟨B, independent, rfl⟩ :
      ∃ B : Matrix (Fin n) (Fin o) F, LinearIndependent F B.col ∧ span F (Set.range B.col) = O :=
    let ⟨basis, is_basis⟩ := O.exists_linearIndependent_span_eq dimension
    ⟨(of basis)ᵀ, is_basis⟩
  obtain ⟨G, inverse⟩ :=
    rank_eq_card_width_iff_exists_left_inverse.1 (rank_eq_card_width_iff_linearIndependent.2 independent)
  have uniform : (law fun π : Matrix (Fin o) (Fin n) F => π * B) = unif (Matrix (Fin o) (Fin o) F) :=
    law_eq_unif_of_additive (fun _ _ => Matrix.add_mul ..) fun X =>
      ⟨X * G, by rw [Matrix.mul_assoc, inverse, Matrix.mul_one]⟩
  have invertible (π : Matrix (Fin o) (Fin n) F) (unit : IsUnit (π * B)) :
      InvertibleOn π (span F (Set.range B.col)) := by
    obtain ⟨X, product⟩ := unit
    refine ⟨B * X⁻¹.val, by rw [← Matrix.mul_assoc, ← product, X.mul_inv], ?_⟩
    rw [← range_mulVecLin, ← range_mulVecLin]
    exact le_antisymm (range_mulVecLin_mul_le ..)
      (range_mulVecLin_le_iff.2 ⟨X.val, by rw [Matrix.mul_assoc, X.inv_mul, Matrix.mul_one]⟩)
  calc 1 / 4 ≤ (unif (Matrix (Fin o) (Fin o) F)).pr IsUnit := quarter_lt_pr_isUnit.le
    _ = (unif (Matrix (Fin o) (Fin n) F)).pr fun π => IsUnit (π * B) := (pr_unif_comp uniform IsUnit).symm
    _ ≤ _ := Law.pr_mono _ invertible

theorem pr_none_invertibleOn_le {O : Submodule F (Fin n → F)} (dimension : Module.finrank F O = o) :
    ((unif (Fin m → Matrix (Fin o) (Fin n) F)).pr fun π => ∀ j, ¬InvertibleOn (π j) O) ≤ (3 / 4) ^ m := by
  rw [pr_unif_forall (¬InvertibleOn · O), Fintype.card_fin]
  refine pow_le_pow_left₀ (Law.pr_nonneg ..) ?_ m
  linarith [quarter_le_pr_invertibleOn dimension, Law.pr_not (unif (Matrix (Fin o) (Fin n) F)) (InvertibleOn · O)]

/-! ## The algorithm -/

/-- The coins of an attempt, for lifting the forms and for `m` calls. -/
abbrev AttemptCoins (F : Type) (n o K v t k m : ℕ) : Type := (Fin K → Lifted F n o) × (Fin m → CallCoins F n v t k)

/-- The coins of the solver: `m` matrices `π`, and the coins that the attempts share. -/
abbrev SolverCoins (F : Type) (n o K v t k m : ℕ) : Type :=
  (Fin m → Matrix (Fin o) (Fin n) F) × AttemptCoins F n o K v t k m

variable (type : FormType) (layout : Layout o K t k) (D : Samples F (n + v) t k → F2)

/-- One attempt. For entry `a` of column `z` of `U` it takes the guess that the distinguisher `D` accepts most often. -/
def attempt (π : Matrix (Fin o) (Fin n) F) (M : Fin K → Matrix (Fin n) (Fin n) F) :
    AttemptCoins F n o K v t k m → Fin o → Fin n → F
  | (lifts, calls) => fun z a => winner (votes type.sign layout.row a D (samplesOfForms type π layout z M lifts) calls)

/-- **The solver.** -/
def solver : SolverCoins F n o K v t k m → (Fin K → Matrix (Fin n) (Fin n) F) → Fin o → Fin n → F
  | (π, coins) => fun M => firstSolution M fun j => attempt type layout D (π j) M coins

/-! ## How often it fails -/

variable {type} {π : Matrix (Fin o) (Fin n) F} {U : Matrix (Fin n) (Fin o) F}

omit [Fintype F] in
/-- The columns of `U` are a solution. -/
theorem isSolution_col (inverse : π * U = 1) {M : Fin K → Matrix (Fin n) (Fin n) F}
    (vanish : M ∈ vanishingForms type K (span F (Set.range U.col))) : IsSolution M U.col :=
  ⟨rank_eq_card_width_iff_linearIndependent.1 (rank_eq_card_width_iff_exists_left_inverse.2 ⟨π, inverse⟩),
    fun u => (vanish u).2⟩

variable {η : ℝ} (allowed : type.AllowedOver F) (positive : 0 < η)
  (gap : 4 * η ≤ (hybrid type.sign (n + v) t k (layout.row + 1)).pr (D · = 1) -
    (hybrid type.sign (n + v) t k layout.row).pr (D · = 1))
include allowed positive gap

/-- If `π` is invertible on the oil space, then the attempt almost always finds `U`. -/
theorem pr_attempt_ne_le (inverse : π * U = 1) :
    (((unifIn (vanishingForms type K (span F (Set.range U.col)))).prod (unif (AttemptCoins F n o K v t k m))).pr
      fun (M, coins) => attempt type layout D π M coins ≠ U.col) ≤ o * n * (Fintype.card F * voteError F n v m η) := by
  have one_entry (z : Fin o) (a : Fin n) :
      (((unifIn (vanishingForms type K (span F (Set.range U.col)))).prod (unif (AttemptCoins F n o K v t k m))).pr
        fun (M, coins) => attempt type layout D π M coins z a ≠ U a z) ≤ Fintype.card F * voteError F n v m η := by
    -- The samples for column `z` are uniform under a key that has this entry alone in column `a` of `A₁`.
    have isolates : Isolates layout.row a (keyOf layout.row (layout.place z) U) (U a z) := fun row => by
      by_cases same : row = layout.row <;> simp [keyOf, same, layout.place_row]
    have fixed_key := congrArg
      (Law.ex · fun samples => (unif (Fin m → CallCoins F n v t k)).pr fun calls =>
        winner (votes type.sign layout.row a D samples calls) ≠ U a z) (law_samplesOfForms layout z allowed inverse)
    refine le_trans (le_of_eq ?_) (pr_winner_ne_le type.sign D isolates positive gap)
    simpa only [Law.pr_prod, pr_unif_prod, attempt, Law.ex_bind, ex_law] using fixed_key
  -- The union bound over the entries.
  refine (Law.pr_mono _ fun _ wrong => ?_).trans
    ((Law.pr_exists_le_card_mul_const _ fun entry : Fin o × Fin n => one_entry entry.1 entry.2).trans (by simp))
  simpa [funext_iff] using wrong

/-- **For some value of its coins, the solver rarely fails.** -/
theorem exists_coins_failureRate_le (dimension : o ≤ n) (m : ℕ) : ∃ coins : SolverCoins F n o K v t k m,
    failureRate F type (solver type layout D coins) ≤ o * n * (Fintype.card F * voteError F n v m η) + (3 / 4) ^ m := by
  -- The best coins are at least as good as the average, which we bound for each oil space.
  obtain ⟨coins, best⟩ := (unif (SolverCoins F n o K v t k m)).exists_le_ex fun coins =>
    failureRate F type (solver type layout D coins)
  refine ⟨coins, best.trans ?_⟩
  simp only [failureRate, randomForms_eq, Law.pr_bind]
  rw [Law.ex_comm]
  refine Law.ex_le_const_support _ fun O possible => ?_
  -- Almost always some `π` is invertible on it.
  rw [ex_unif_pair]
  refine (Law.ex_le_add_pr _ (by unfold voteError; positivity) (fun _ => Law.ex_le_const _ fun _ => Law.pr_le_one ..)
    fun π some_invertible => ?_).trans
    (add_le_add le_rfl (pr_none_invertibleOn_le ((mem_support_randomSubspace dimension).1 possible)))
  obtain ⟨j, U, inverse, rfl⟩ := not_forall_not.1 some_invertible
  -- Then the solver succeeds if that attempt finds `U`.
  refine le_trans ?_ (pr_attempt_ne_le layout D allowed positive gap inverse)
  rw [Law.pr_prod']
  refine Law.ex_mono _ fun coins => Law.pr_mono_support _ fun M vanish fails finds => fails ?_
  refine isSolution_firstSolution j ?_
  simpa only [finds] using isSolution_col inverse (mem_support_unifIn.1 vanish)

end OilAndVinegar.Search
