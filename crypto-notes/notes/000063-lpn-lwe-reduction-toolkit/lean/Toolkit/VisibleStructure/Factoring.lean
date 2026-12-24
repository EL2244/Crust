import Toolkit.VisibleStructure.Indicators
/-!
# Factoring the matrix gives a reduction

Suppose that `A = M X` and `Y X = 1`. For a uniform vector `r`, equation (8.1) says that

    A s + e + M r = M (X s + r) + e.

So `(M, b + M r)` is an instance with the same error and the uniform secret `X s + r`, from which `Y` recovers `s`. If a
program finds such factors with probability `p`, and `M` then has the distribution of the target, the advantage is
multiplied by `p`.
-/
namespace Toolkit.Factoring
noncomputable section
open Classical Law Matrix
open Fintype (card)

/-- A triple `(M, X, Y)`, for a given matrix with `d` columns and a new one with `n`. -/
abbrev Factors (R m d n : Type) := Matrix m n R × Matrix n d R × Matrix d n R

variable {B : Operations} {R m d n : Type} [CommRing R] [Finite R] [Fintype m] [Fintype d] [Fintype n] [DecidableEq d]

/-- The triple `y = (M, X, Y)` satisfies `Y X = 1` and `M X = A`. -/
def IsFactoring (A : Matrix m d R) (y : Factors R m d n) : Prop := y.2.2 * y.2.1 = 1 ∧ y.1 * y.2.1 = A

/-- Given a matrix from `𝒜`, the map `factor` succeeds with probability `p`, and then `M` has the distribution `ℳ`.
No test `F` with values in `[-1, 1]` tells the difference by more than `δ`. -/
def FactorsInto (factor : Matrix m d R → Law (Factors R m d n)) (𝒜 : Law (Matrix m d R)) (ℳ : Law (Matrix m n R))
    (p δ : ℝ) : Prop :=
  ∀ F : Matrix m n R → ℝ, (∀ M, |F M| ≤ 1) →
    |(𝒜.ex fun A => (factor A).ex fun y => ind (IsFactoring A y) * F y.1) - p * ℳ.ex F| ≤ δ

variable (B) in
/-- Some program of `steps` steps does that. -/
def FindsFactors (𝒜 : Law (Matrix m d R)) (ℳ : Law (Matrix m n R)) (steps : ℕ) (p δ : ℝ) : Prop :=
  ∃ factor : Matrix m d R → Law (Factors R m d n), Program B factor steps ∧ FactorsInto factor 𝒜 ℳ p δ

/-! ## The two reductions -/

section
variable (factor : Matrix m d R → Law (Factors R m d n)) (check : Matrix m d R × Factors R m d n → Bool)
  (χ : Law (m → R))

/-- For decision: call the solver on `(M, b + M r)`, and reject if the factors are wrong. -/
def test (D : Samples R m n → Law Bool) (x : Samples R m d) : Law Bool := do
  let y ← factor x.1
  let r ← unif (n → R)
  let answer ← D (y.1, x.2 + y.1 *ᵥ r)
  pure (if check (x.1, y) = true then answer else false)

/-- For search: the solver returns `X s + r`, and `Y` recovers `s`. -/
def solve (D : Samples R m n → Law (n → R)) (x : Samples R m d) : Law (d → R) := do
  let y ← factor x.1
  let r ← unif (n → R)
  let answer ← D (y.1, x.2 + y.1 *ᵥ r)
  pure (y.2.2 *ᵥ (answer - r))

omit [Finite R] [Fintype m] in
/-- Equation (8.1). -/
theorem IsFactoring.labels {A : Matrix m d R} {y : Factors R m d n} (h : IsFactoring A y) (s : d → R) (e : m → R)
    (r : n → R) : A *ᵥ s + e + y.1 *ᵥ r = y.1 *ᵥ (y.2.1 *ᵥ s + r) + e := by
  rw [mulVec_add, mulVec_mulVec, h.2]; abel

/-- When the factors are right, the solver sees a real or a random instance with the matrix `M`. -/
theorem matrixGap_test {A : Matrix m d R} (checks : ∀ y ∈ (factor A).support, check (A, y) ↔ IsFactoring A y)
    (D : Samples R m n → Law Bool) :
    matrixGap (unif _) χ (test factor check D) A
      = (factor A).ex fun y => ind (IsFactoring A y) * matrixGap (unif _) χ D y.1 := by
  have run (b : m → R) : acc (test factor check D) (A, b)
      = (factor A).ex fun y => ind (IsFactoring A y) * (unif _).ex fun r => acc D (y.1, b + y.1 *ᵥ r) := by
    rw [acc, test, pr_bind']
    refine ex_congr_support _ fun y drawn => ?_
    rw [← ind_congr (checks y drawn)]
    cases check (A, y) <;> simp [ind, acc]
  simp only [matrixGap, run, ex_comm _ (factor A), ex_const_mul]
  rw [← ex_sub]
  refine ex_congr _ fun y => ?_
  rw [← mul_sub]
  refine ind_mul_congr fun right => congrArg₂ _ ?real ?random
  case real =>
    refine (ex_congr _ fun s => ?_).trans (ex_const _ _)
    simp only [right.labels]
    rw [ex_comm, ex_unif_add_left (y.2.1 *ᵥ s) fun r => χ.ex fun e => acc D (y.1, y.1 *ᵥ r + e)]
  case random =>
    rw [ex_comm]
    simp only [ex_unif_add_right _ fun b => acc D (y.1, b), ex_const]

omit [Fintype m] in
/-- When the factors are right and the solver succeeds, so does the reduction. -/
theorem success_solve (D : Samples R m n → Law (n → R)) (A : Matrix m d R) (s : d → R) :
    ((factor A).ex fun y => ind (IsFactoring A y) *
        (unif (n → R)).ex fun r => χ.ex fun e => (D (y.1, y.1 *ᵥ r + e)).pr (· = r))
      ≤ χ.ex fun e => (solve factor D (A, A *ᵥ s + e)).pr (· = s) := by
  simp only [solve, bind_pure_comp, map_eq, pr_bind', pr_map, ex_comm _ (factor A)]
  refine ex_mono _ fun y => ind_mul_le (ex_nonneg _ _ fun _ => ex_nonneg _ _ fun _ => pr_nonneg _ _) fun right => ?_
  rw [← ex_unif_add_left (y.2.1 *ᵥ s), ex_comm]
  refine ex_mono _ fun e => ex_mono _ fun r => ?_
  rw [right.labels]
  exact pr_mono _ fun answer found => by rw [found, add_sub_cancel_right, mulVec_mulVec, right.1, one_mulVec]

end

variable {𝒜 : Law (Matrix m d R)} {ℳ : Law (Matrix m n R)} {c c' : ℕ} {p δ : ℝ} [Arith B R]

/-- A program that factors the matrix, and one that tells whether it has succeeded, give a reduction. -/
theorem FactorsInto.reduces {factor : Matrix m d R → Law (Factors R m d n)} (into : FactorsInto factor 𝒜 ℳ p δ)
    (pos : 0 < p) {check : Matrix m d R × Factors R m d n → Bool}
    (checks : ∀ A, ∀ y ∈ (factor A).support, check (A, y) ↔ IsFactoring A y)
    (factorSteps : Program B factor c) (checkSteps : Computes B check c') (χ : Law (m → R)) :
    ReducesBoth B ⟨𝒜, unif _, χ⟩ ⟨ℳ, unif _, χ⟩ (c + c' + (card m + card d) * (2 * card n + 4) + 5 * (card n + 1))
      fun ε => (ε + δ) / p where
  decision := .one (W := test factor check) (by unfold test; calls! [factorSteps, checkSteps]; cost) fun D ε small => by
    replace small := (noisy_adv 𝒜 _ χ _).ge.trans small
    rw [ex_congr _ fun A => matrixGap_test factor check χ (checks A) D] at small
    have close := (abs_sub_abs_le_abs_sub _ _).trans
      ((abs_sub_comm _ _).trans_le (into _ (abs_matrixGap_le (unif _) χ D)))
    rw [abs_mul, abs_of_pos pos] at close
    exact (noisy_adv ℳ _ χ D).trans_le ((le_div_iff₀' pos).2 (by linarith))
  search := .one (W := solve factor) (by unfold solve; calls! [factorSteps]; cost) fun D ε small => by
    replace small := (noisySearch_adv 𝒜 _ χ _).ge.trans small
    replace small := (ex_mono _ fun A => (ex_const _ _).ge.trans (ex_mono _ (success_solve factor χ D A))).trans small
    have close := into (fun M => (unif (n → R)).ex fun r => χ.ex fun e => (D (M, M *ᵥ r + e)).pr (· = r)) fun _ =>
      abs_ex_le_const _ fun _ => abs_ex_le_const _ fun _ => (abs_of_nonneg (pr_nonneg _ _)).trans_le (pr_le_one _ _)
    exact (noisySearch_adv ℳ _ χ D).trans_le ((le_div_iff₀' pos).2 (by linarith [(abs_le.1 close).1]))

omit [DecidableEq d] in
/-- Two matrices are compared entry by entry. -/
theorem compare_program [∀ x : Matrix m d R × Matrix m d R, Decidable (x.1 = x.2)] :
    Computes B (fun x : Matrix m d R × Matrix m d R => decide (x.1 = x.2)) (6 * card m * card d + 1) := by
  have entries := Computes.forall_mem (B := B)
    (P := fun (x : Matrix m d R × Matrix m d R) (i : m × d) => x.1 i.1 i.2 = x.2 i.1 i.2) Finset.univ
    fun _ => Computes.eq Computes.id.fst.entry Computes.id.snd.entry
  exact Computes.congr (entries.le (by cost)) fun _ => decide_eq_decide.2 (by simp [← Matrix.ext_iff])

/-- The reduction can always check the factors by multiplying them. -/
theorem FindsFactors.reduces (h : FindsFactors B 𝒜 ℳ c p δ) (pos : 0 < p) (χ : Law (m → R)) :
    ReducesBoth B ⟨𝒜, unif _, χ⟩ ⟨ℳ, unif _, χ⟩ (c + (card m + card d + 3) * (card d + 1) * (2 * card n + 9))
      fun ε => (ε + δ) / p := by
  obtain ⟨factor, program, into⟩ := h
  have y := (Computes.id (B := B) (X := Matrix m d R × Factors R m d n)).snd
  have inverse := Program.call₂ compare_program (y.snd.snd.mulMat y.snd.fst) (Computes.const (y := 1))
  have product := Program.call₂ compare_program (y.fst.mulMat y.snd.fst) Computes.id.fst
  exact (into.reduces pos (fun A y _ => by simp [IsFactoring]) program (Computes.boolAnd inverse product) χ).cost (by cost)

end
end Toolkit.Factoring
