import Toolkit.ErrorDistributions.ErrorFreeSamples.FurtherSamples
/-!
# Two questions whose answers the program knows

Adding random multiples of a true equation leaves a real instance real, and adding multiples of a false one makes it random.
So an error-free sample lets the program ask the solver a question and mark the answer. It asks two such questions about the
same secret and error. A solver with a nonzero gap tends to be right both times or wrong both times.
-/
namespace Toolkit.MeanSquareGap
noncomputable section
open Classical Law Matrix ErrorFreeSamples
variable {R : Type} [CommRing R] [Finite R] {n m : ℕ} (D : Samples R (Fin m) (Fin n) → Law Bool)

/-- Add `u i` times the equation `(z, h)` to sample `i`. -/
def addMultiples (x : Samples R (Fin m) (Fin n)) (z : Fin n → R) (h : R) (u : Fin m → R) : Samples R (Fin m) (Fin n) :=
  (x.1 + vecMulVec u z, x.2 + h • u)

/-- Add multiples of `(z, h)` or, at random, of `(z, h + 1)`. Report whether the solver tells which. -/
def question (x : Samples R (Fin m) (Fin n)) (z : Fin n → R) (h : R) : Law Bool := do
  let falsified ← unif Bool
  let u ← unif (Fin m → R)
  let accepts ← D (addMultiples x z (h + if falsified then 1 else 0) u)
  pure (xor accepts falsified)

/-- The question that uses the `i`th of two further samples. -/
def questionWith (i : Fin 2) (y : Samples R (Fin (m + 2)) (Fin n)) : Law Bool :=
  question D (y.1.submatrix (Fin.castAdd 2) id, y.2 ∘ Fin.castAdd 2) (y.1 (Fin.natAdd m i)) (y.2 (Fin.natAdd m i))

/-- Accept if the solver is right both times or wrong both times. -/
def twoQuestions (y : Samples R (Fin (m + 2)) (Fin n)) : Law Bool := do
  let first ← questionWith D 0 y
  let second ← questionWith D 1 y
  pure (!xor first second)

/-- The probability of a right answer minus that of a wrong one: the mean of the paper's `Xᵢ`. -/
def score (x : Samples R (Fin m) (Fin n)) (z : Fin n → R) (h : R) : ℝ :=
  ((unif _).ex fun u => acc D (addMultiples x z h u)) - (unif _).ex fun u => acc D (addMultiples x z (h + 1) u)

theorem ex_bool (μ : Law Bool) (f : Bool → ℝ) : μ.ex f = f false + μ.pr (· = true) * (f true - f false) := by
  rw [μ.ex_congr (ψ := fun b => if b = true then f true else f false) (by simp), ex_ite]; ring

theorem pr_question (x : Samples R (Fin m) (Fin n)) (z : Fin n → R) (h : R) :
    (question D x z h).pr (· = true) = (1 + score D x z h) / 2 := by
  simp only [question, pr_bind', ex_bool (D _), ex_unif Bool, score, acc]
  simp [ex_add, ex_neg]; ring

/-- The program accepts with probability `1/2 + 1/2 E[X₁ X₂]`. -/
theorem acc_twoQuestions (A : Matrix (Fin m) (Fin n) R) (Z : Matrix (Fin 2) (Fin n) R) (b : Fin m → R) (h : Fin 2 → R) :
    acc (twoQuestions D) (above A Z, Fin.append b h) = 2⁻¹ + 2⁻¹ * ∏ i, score D (A, b) (Z i) (h i) := by
  have parts (i) : questionWith D i (above A Z, Fin.append b h) = question D (A, b) (Z i) (h i) := by
    unfold questionWith
    congr 1
    · exact Prod.ext (funext fun i => Fin.append_left A Z i) (funext fun i => Fin.append_left b h i)
    · exact Fin.append_right A Z i
    · exact Fin.append_right b h i
  simp only [acc, twoQuestions, parts, pr_bind', ex_bool (question ..), pr_question, Fin.prod_univ_two]
  simp; ring

/-- In a random instance the labels `hᵢ` are uniform, so the scores have mean zero. -/
theorem acc_random (Z : Matrix (Fin 2) (Fin n) R) : randomGiven (acc (twoQuestions D)) Z = 2⁻¹ := by
  have zero (x z) : (unif R).ex (score D x z) = 0 := by
    unfold score
    rw [ex_sub, ex_unif_add_right 1 fun h => (unif _).ex fun u => acc D (addMultiples x z h u), sub_self]
  have product (x) : ((unif (Fin 2 → R)).ex fun h => ∏ i, score D x (Z i) (h i)) = 0 := by
    rw [unif_fun, ex_pi_prod _ fun i => score D x (Z i), Fin.prod_univ_two, zero, zero_mul]
  simp only [randomGiven, acc_twoQuestions, ex_add, ex_const_mul, ex_comm (unif (Fin 2 → R)), product, ex_const, mul_zero,
    add_zero]

/-- In a real instance the two answers are independent and identically distributed, given `(A, s, e)`. -/
theorem acc_real (σ : Law (Fin n → R)) (χ : Law (Fin m → R)) :
    (unif _).ex (realGiven σ χ fun _ => acc (twoQuestions D)) = 2⁻¹ + 2⁻¹ * σ.ex fun s => χ.ex fun e =>
      (unif _).ex fun A => ((unif _).ex fun z => score D (A, A *ᵥ s + e) z (z ⬝ᵥ s)) ^ 2 := by
  unfold realGiven
  simp only [acc_twoQuestions, ex_add, ex_const, ex_const_mul, ex_comm (unif (Matrix (Fin 2) (Fin n) R))]
  congr 2
  refine ex_congr _ fun s => ex_congr _ fun e => ex_congr _ fun A => ?_
  have independent := ex_pi_prod (fun _ : Fin 2 => unif (Fin n → R)) fun _ z => score D (A, A *ᵥ s + e) z (z ⬝ᵥ s)
  rw [← unif_pi] at independent
  exact independent.trans (by rw [Fin.prod_univ_two, sq])

/-- The matrix `A + u zᵀ` is uniform and independent of `u`. If the equation is off by `w`, the labels are off by `w u`. -/
theorem ex_addMultiples (s z : Fin n → R) (e : Fin m → R) (w : R) (F : Samples R (Fin m) (Fin n) → ℝ) :
    ((unif _).ex fun A => (unif _).ex fun u => F (addMultiples (A, A *ᵥ s + e) z (z ⬝ᵥ s + w) u))
      = (unif _).ex fun A => (unif (Fin m → R)).ex fun u => F (A, A *ᵥ s + e + w • u) := by
  refine (ex_comm _ _ _).trans (Eq.trans (ex_congr _ fun u => ?_) (ex_comm _ _ _))
  rw [← ex_unif_add_right (vecMulVec u z) fun A => F (A, A *ᵥ s + e + w • u)]
  refine ex_congr _ fun A => congrArg F (Prod.ext rfl (funext fun i => ?_))
  simp only [addMultiples, add_mulVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul, vecMulVec_mulVec, op_smul_eq_mul]; ring

/-- So with a true equation, the mean of the score over the matrix is the gap. -/
theorem ex_score (s : Fin n → R) (e : Fin m → R) :
    ((unif _).ex fun A => (unif _).ex fun z => score D (A, A *ᵥ s + e) z (z ⬝ᵥ s)) = gap D s e := by
  refine (ex_comm _ _ _).trans ((ex_congr _ fun z => ?_).trans (ex_const _ _))
  have real := ex_addMultiples s z e 0 (acc D)
  have random := ex_addMultiples s z e 1 (acc D)
  simp only [zero_smul, one_smul, add_zero, ex_const] at real random
  simp only [score, ex_sub, real, random, gap, pr_bind', ex_unif_pair]
  exact congrArg _ (ex_congr _ fun A => ex_unif_add_left _ fun b => acc D (A, b))

/-! ## Steps -/

variable {B : Operations} [Arith B R] {c : ℕ}

theorem questionWith_calls (coin : Draws B (unif Bool) c) (i : Fin 2) :
    Calls B (fun D => questionWith (R := R) (m := m) (n := n) D i) 1 (c + 5 * m * (n + 3) + 19) := by
  have add : Computes B (fun p : Samples R (Fin m) (Fin n) × (Fin n → R) × R × (Fin m → R) =>
      addMultiples p.1 p.2.1 p.2.2.1 p.2.2.2) (m * (4 * n + 6)) := by unfold addMultiples vecMulVec; wire; cost
  have query : Computes B (fun p : (Samples R (Fin (m + 2)) (Fin n) × Bool) × (Fin m → R) =>
      addMultiples (p.1.1.1.submatrix (Fin.castAdd 2) id, p.1.1.2 ∘ Fin.castAdd 2) (p.1.1.1 (Fin.natAdd m i))
        (p.1.1.2 (Fin.natAdd m i) + if p.1.2 then 1 else 0) p.2) (m * (5 * n + 8) + 7) := by wire [add]; cost
  exact ((Calls.of_program coin.draw).bind <| (Calls.of_program Program.uniform.uniformArray).bind <|
    (Calls.ask query).bind <| .of_program (Program.call₂ Computes.xorPair Computes.id.snd Computes.id.fst.fst.snd)).le
    le_rfl (by cost)

theorem twoQuestions_calls (coin : Draws B (unif Bool) c) :
    Calls B (twoQuestions (R := R) (m := m) (n := n)) 2 (2 * c + 12 * (m + 4) * (n + 3)) :=
  have agree := Program.call (Computes.tableCell (B := B) Bool.not) Computes.xorPair
  ((questionWith_calls coin 0).bind <| ((questionWith_calls coin 1).on Computes.id.fst).bind <|
    .of_program (Program.call₂ agree Computes.id.fst.snd Computes.id.snd)).le le_rfl (by cost)

end
end Toolkit.MeanSquareGap
