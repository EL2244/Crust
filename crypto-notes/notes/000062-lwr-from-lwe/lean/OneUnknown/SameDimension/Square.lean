import OneUnknown.Background.Samples

/-!
# Measuring a square (Lemma 8.2)

A distinguisher's advantage is the mean of its gap over secrets and errors, in which gaps of opposite signs can cancel.
To measure the mean of the squared gap instead, ask the distinguisher two test questions on the same samples, and check
only whether it does equally well on both.
-/

noncomputable section
namespace OneUnknown
open Matrix

variable {q : ℕ} [NeZero q] {ι κ : Type} [Fintype ι] [Fintype κ] (D : Solver (Samples ι κ q) Bool)

/-- Equation (8.1): the gap of `D` at a fixed secret and error. -/
def gap (s : κ → ZMod q) (e : ι → ZMod q) : ℝ := 𝔼 A : _, accepts D (A, A *ᵥ s + e) - 𝔼 x : _, accepts D x

/-- Add uniform multiples of the sample `y` to the samples `x`, with its label either as it is or off by one. The result
is whether `D` tells which. -/
def question (x : Samples ι κ q) (y : Sample κ q) : Law Bool := do
  let spoil ← unif Bool
  let u ← unif (ι → ZMod q)
  let answer ← D (x.1 + vecMulVec u y.1, x.2 + (y.2 + if spoil then 1 else 0) • u)
  pure (answer != spoil)

/-- The program `W` of Lemma 8.2. -/
def twoQuestions (x : Samples ι κ q × Samples (Fin 2) κ q) : Law Bool := do
  let first ← question D x.1 (row x.2 0)
  let second ← question D x.1 (row x.2 1)
  pure (first == second)

/-- The mean of the paper's `Xᵢ`, which is 1 for a right answer and -1 for a wrong one. -/
def score (x : Samples ι κ q) (y : Sample κ q) : ℝ :=
  𝔼 u : ι → ZMod q, accepts D (x.1 + vecMulVec u y.1, x.2 + y.2 • u) -
    𝔼 u : ι → ZMod q, accepts D (x.1 + vecMulVec u y.1, x.2 + (y.2 + 1) • u)

theorem ex_bool (μ : Law Bool) (F : Bool → ℝ) : μ.ex F = μ.mass true * F true + (1 - μ.mass true) * F false :=
  (μ.ex_congr fun b => by cases b <;> rfl).trans (μ.ex_ite (· = true) (F true) (F false))

theorem mass_question (x : Samples ι κ q) (y : Sample κ q) : (question D x y).mass true = (1 + score D x y) / 2 := by
  simp [question, Law.mass_bind, ex_unif_bool, ex_bool (D _), Law.mass_pure, score, accepts, Law.ex_sub]
  ring

/-- Given the first block, the two questions are independent and alike. So the probability that they agree is one half
plus a square, whatever the errors `φ` of the last two samples. -/
theorem ex_twoQuestions (x : Samples ι κ q) (φ : Law (ZMod q)) (s : κ → ZMod q) :
    𝔼 y ← samples (φ.iid (Fin 2)) s, accepts (twoQuestions D) (x, y) = (1 + (sample φ s).ex (score D x) ^ 2) / 2 := by
  have agree (rows : Fin 2 → Sample κ q) : accepts (twoQuestions D) (x, stack rows) =
      (1 + ∏ i, score D x (rows i)) / 2 := by
    show 𝔼 a ← question D x (rows 0), 𝔼 b ← question D x (rows 1), (Law.pure (a == b)).mass true = _
    simp [ex_bool (question D x _), mass_question, Law.mass_pure]
    ring
  simp only [samples_pi, Law.ex_map, agree, Law.ex_div_const, Law.ex_add, Law.ex_const]
  rw [Law.ex_pi_prod _ fun _ => score D x]
  simp

/-- If the label of `y` is uniform, then nobody can tell whether it was spoiled. -/
theorem score_random (x : Samples ι κ q) : (unif _).ex (score D x) = 0 := by
  rw [ex_unif_pair]
  refine (Law.ex_congr _ fun z => ?_).trans (Law.ex_const _ 0)
  exact (Law.ex_sub ..).trans (sub_eq_zero.2
    (ex_add_right (1 : ZMod q) fun h => 𝔼 u : ι → ZMod q, accepts D (x.1 + vecMulVec u z, x.2 + h • u)).symm)

omit [NeZero q] [Fintype ι] in
/-- Equation (5.1): adding multiples of a row to the matrix slides the inner products. -/
theorem add_vecMulVec_mulVec (A : Matrix ι κ (ZMod q)) (u : ι → ZMod q) (z s : κ → ZMod q) :
    (A + vecMulVec u z) *ᵥ s = A *ᵥ s + (z ⬝ᵥ s) • u := by
  rw [add_mulVec, vecMulVec_mulVec, op_smul_eq_smul]

/-- If `y` has no error, then the question is whether the instance is real or random. -/
theorem score_exact (s : κ → ZMod q) (e : ι → ZMod q) :
    𝔼 A : _, (sample (.pure 0) s).ex (score D (A, A *ᵥ s + e)) = gap D s e := by
  show 𝔼 A : _, 𝔼 z : _, score D (A, A *ᵥ s + e) (z, z ⬝ᵥ s + 0) = _
  fix z
  have asked (t : ZMod q) : 𝔼 A : _, 𝔼 u : ι → ZMod q, accepts D (A + vecMulVec u z, A *ᵥ s + e + (z ⬝ᵥ s + t) • u) =
      𝔼 A : _, 𝔼 u : ι → ZMod q, accepts D (A, A *ᵥ s + e + t • u) := by
    fix u
    rw [← ex_add_right (vecMulVec u z) fun A => accepts D (A, A *ᵥ s + e + t • u)]
    simp only [add_vecMulVec_mulVec, add_smul, add_assoc, add_left_comm]
  simp only [score, Law.ex_sub, add_assoc (z ⬝ᵥ s), asked, zero_add, zero_smul, one_smul]
  simp only [add_zero, Law.ex_const, gap, ex_unif_pair, fun A => ex_add_left (A *ᵥ s + e) fun b => accepts D (A, b)]

/-! ## Lemma 8.2 -/

/-- A random instance is accepted with probability one half. -/
theorem twoQuestions_random : (unif _).ex (accepts (twoQuestions D)) = 1 / 2 := by
  have half (x : Samples ι κ q) := ex_twoQuestions D x (unif _) 0
  simp only [← unif_fun, samples_unif, sample_unif, score_random] at half
  rw [ex_unif_pair]
  simp [half]

/-- A real instance is accepted at least as often, if its last two errors are independent and alike. -/
theorem twoQuestions_real (x : Samples ι κ q) (φ : Law (ZMod q)) (s : κ → ZMod q) :
    1 / 2 ≤ 𝔼 y ← samples (φ.iid (Fin 2)) s, accepts (twoQuestions D) (x, y) := by
  rw [ex_twoQuestions]
  linarith [sq_nonneg ((sample φ s).ex (score D x))]

/-- If those errors are zero, then the excess is at least half of the squared gap. -/
theorem twoQuestions_exact (s : κ → ZMod q) (e : ι → ZMod q) :
    (1 + gap D s e ^ 2) / 2 ≤ 𝔼 A : _, 𝔼 y ← samples (.pure 0) s, accepts (twoQuestions D) ((A, A *ᵥ s + e), y) := by
  rw [← iid_zero (Fin 2), ← score_exact]
  simp only [ex_twoQuestions, Law.ex_div_const, Law.ex_add, Law.ex_const]
  gcongr
  exact Law.ex_sq_le _ _

end OneUnknown
