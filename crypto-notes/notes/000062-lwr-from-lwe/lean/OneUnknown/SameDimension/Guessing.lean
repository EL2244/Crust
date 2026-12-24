import OneUnknown.Background.Elimination
import OneUnknown.SameDimension.Square

/-!
# Guessing two errors (Lemma 8.3)

The two test questions need error-free samples, and the reduction only guesses that two errors equal `x₀`. Let `δ` be
the error of this guess. Adding random multiples of the two samples to all the others makes a wrong guess harmless,
because the instance could then equally have come from two errors that are independent and alike.

The paper describes those errors as uniform multiples of `gcd(q, δ₁, δ₂)`. Here they are the entries of `N δ` for a
uniform `2 × 2` matrix `N`, which is the same thing.
-/

noncomputable section
namespace OneUnknown
open Matrix

variable {n q : ℕ} [NeZero q] {ι : Type} [Fintype ι]

/-- Subtract the guess `x₀` from the last two labels, and add random multiples of these samples to the others. -/
def scramble (x₀ : ZMod q) (x : Samples ι (Fin n) q × Samples (Fin 2) (Fin n) q) :
    Law (Samples ι (Fin n) q × Samples (Fin 2) (Fin n) q) := do
  let M ← unif (Matrix ι (Fin 2) (ZMod q))
  let h := x.2.2 - fun _ => x₀
  pure ((x.1.1 + M * x.2.1, x.1.2 + M *ᵥ h), (x.2.1, h))

theorem scramble_random (x₀ : ZMod q) : (unif _).bind (scramble (ι := ι) (n := n) x₀) = unif _ :=
  (Law.bind_comm _ (unif _) _).trans <| Eq.trans (Law.bind_congr _ fun M => law_bijective <|
    Finite.injective_iff_bijective.1 fun ⟨⟨A, b⟩, Z, h⟩ ⟨⟨A', b'⟩, Z', h'⟩ same => by
      simp only [Prod.mk.injEq, sub_left_inj] at same
      obtain ⟨same, rfl, rfl⟩ := same
      simpa using same) (Law.bind_const _ _)

variable (χ : Law (ι → ZMod q))

/-- An instance whose first block has the errors `e + M δ`, and whose last two samples have the rows `Z` and the errors
`δ'`. -/
def scrambled (Z : Matrix (Fin 2) (Fin n) (ZMod q)) (δ δ' : Fin 2 → ZMod q) :
    Law (Samples ι (Fin n) q × Samples (Fin 2) (Fin n) q) := do
  let s ← unif (Fin n → ZMod q)
  let M ← unif (Matrix ι (Fin 2) (ZMod q))
  let A ← unif (Matrix ι (Fin n) (ZMod q))
  let e ← χ
  pure ((A, A *ᵥ s + e + M *ᵥ δ), (Z, Z *ᵥ s + δ'))

theorem scramble_real (x₀ : ZMod q) (φ : Law (Fin 2 → ZMod q)) (F : _ → ℝ) :
    (((unif (Fin n → ZMod q)).bind (twoBlocks χ φ)).bind (scramble x₀)).ex F =
      𝔼 δ ← φ.map (· - fun _ => x₀), 𝔼 Z : _, (scrambled χ Z δ δ).ex F := by
  let guess : Fin 2 → ZMod q := fun _ => x₀
  show 𝔼 s : _, 𝔼 A : _, 𝔼 e ← χ, 𝔼 Z : Matrix (Fin 2) (Fin n) (ZMod q), 𝔼 e' ← φ, 𝔼 M : Matrix ι (Fin 2) (ZMod q),
      F ((A + M * Z, A *ᵥ s + e + M *ᵥ (Z *ᵥ s + e' - guess)), Z, Z *ᵥ s + e' - guess) =
    𝔼 e' ← φ, 𝔼 Z : _, 𝔼 s : _, 𝔼 M : Matrix ι (Fin 2) (ZMod q), 𝔼 A : _, 𝔼 e ← χ,
      F ((A, A *ᵥ s + e + M *ᵥ (e' - guess)), Z, Z *ᵥ s + (e' - guess))
  fix s e Z e' M
  refine Eq.trans (Law.ex_congr _ fun A => ?_) (ex_add_right (M * Z) _)
  rw [add_sub_assoc, mulVec_add, add_mulVec, mulVec_mulVec, ← add_assoc, add_right_comm _ e]

/-- If `Z` has a right inverse, then the errors `δ` can be exchanged for any `N δ`. A shift of the secret accounts for
the difference, and a shift of `M` absorbs what that does to the first block. -/
theorem scrambled_eq {Z : Matrix (Fin 2) (Fin n) (ZMod q)} {Z' : Matrix (Fin n) (Fin 2) (ZMod q)} (inverse : Z * Z' = 1)
    (δ : Fin 2 → ZMod q) (N : Matrix (Fin 2) (Fin 2) (ZMod q)) : scrambled χ Z δ (N *ᵥ δ) = scrambled χ Z δ δ := by
  refine Law.ext' fun F => ?_
  let U := Z' * (N - 1)
  have moves : Z *ᵥ (U *ᵥ δ) + δ = N *ᵥ δ := by simp [U, ← Matrix.mul_assoc, inverse, sub_mulVec]
  refine Eq.trans (Law.ex_congr (unif _) fun s => ?_) (ex_add_right (U *ᵥ δ) _)
  show 𝔼 M : Matrix ι (Fin 2) (ZMod q), 𝔼 A : _, 𝔼 e ← χ, F ((A, A *ᵥ s + e + M *ᵥ δ), Z, Z *ᵥ s + N *ᵥ δ) =
    𝔼 M : Matrix ι (Fin 2) (ZMod q), 𝔼 A : _, 𝔼 e ← χ, F ((A, A *ᵥ (s + U *ᵥ δ) + e + M *ᵥ δ), Z, Z *ᵥ (s + U *ᵥ δ) + δ)
  fix A e
  rw [← ex_add_left (A * U)]
  refine Law.ex_congr _ fun M => ?_
  rw [mulVec_add, mulVec_add, add_assoc (Z *ᵥ s), moves, add_mulVec, mulVec_mulVec, ← add_assoc, add_right_comm _ e]

variable (D : Solver (Samples ι (Fin n) q) Bool)

/-- No guess does much harm. -/
theorem any_guess (two : 2 ≤ n) (δ : Fin 2 → ZMod q) :
    1 / 2 - 2 * ν q ^ (n - 1) ≤ 𝔼 Z : _, (scrambled χ Z δ δ).ex (accepts (twoQuestions D)) := by
  let alike (Z : Matrix (Fin 2) (Fin n) (ZMod q)) :=
    (unif (Matrix (Fin 2) (Fin 2) (ZMod q))).bind fun N => scrambled χ Z δ (N *ᵥ δ)
  have near : Close (2 * ν q ^ (n - 1)) ((unif _).bind alike) ((unif _).bind (scrambled χ · δ δ)) := by
    refine (Close.of_bad _ fun Z inverse => ?_).mono
      ((pr_no_rightInverse two).trans_eq (by rw [show n - 2 + 1 = n - 1 by omega]; rfl))
    obtain ⟨Z', inverse⟩ := not_not.1 inverse
    simp only [alike, scrambled_eq χ inverse, Law.bind_const]
  have independent : (law fun N : Matrix (Fin 2) (Fin 2) (ZMod q) => N *ᵥ δ) = (law (· ⬝ᵥ δ)).iid (Fin 2) :=
    law_pi_eq_pi fun _ (r : Fin 2 → ZMod q) => r ⬝ᵥ δ
  have half : 1 / 2 ≤ 𝔼 Z : _, 𝔼 N : Matrix (Fin 2) (Fin 2) (ZMod q), 𝔼 s : _, 𝔼 M : Matrix ι (Fin 2) (ZMod q),
      𝔼 A : _, 𝔼 e ← χ, accepts (twoQuestions D) ((A, A *ᵥ s + e + M *ᵥ δ), Z, Z *ᵥ s + N *ᵥ δ) := by
    fix s M A e
    have := twoQuestions_real D (A, A *ᵥ s + e + M *ᵥ δ) (law (· ⬝ᵥ δ)) s
    rwa [← independent] at this
  exact (sub_le_sub_right half _).trans
    (sub_le_comm.1 (abs_le.1 (near.abs_ex_sub_le (accepts_nonneg (twoQuestions D)) (accepts_le_one _))).2)

/-- The right guess measures the mean square of the gap. -/
theorem right_guess :
    (1 + 𝔼 s : _, 𝔼 e ← χ, gap D s e ^ 2) / 2 ≤ 𝔼 Z : _, (scrambled χ Z 0 0).ex (accepts (twoQuestions D)) :=
  calc _ = 𝔼 s : _, 𝔼 e ← χ, (1 + gap D s e ^ 2) / 2 := by simp only [Law.ex_div_const, Law.ex_add, Law.ex_const]
    _ ≤ 𝔼 Z : _, 𝔼 s : _, 𝔼 M : Matrix ι (Fin 2) (ZMod q), 𝔼 A : _, 𝔼 e ← χ,
        accepts (twoQuestions D) ((A, A *ᵥ s + e + M *ᵥ 0), Z, Z *ᵥ s + 0) := by
      fix s e M
      rw [Law.ex_comm, mulVec_zero]
      simp only [add_zero (_ + e)]
      exact twoQuestions_exact D s e

/-- The program of Lemma 8.3. -/
def guessAndAsk (x₀ : ZMod q) (x : Samples ι (Fin n) q × Samples (Fin 2) (Fin n) q) : Law Bool :=
  (scramble x₀ x).bind (twoQuestions D)

/-- **Lemma 8.3**, for a random instance. -/
theorem guessAndAsk_random (x₀ : ZMod q) : (unif _).ex (accepts (guessAndAsk D x₀)) = 1 / 2 := by
  rw [← twoQuestions_random D]
  exact congrArg (·.ex (accepts (twoQuestions D))) (scramble_random x₀)

/-- **Lemma 8.3**, for a real instance. -/
theorem guessAndAsk_real (two : 2 ≤ n) (φ : Law (ZMod q)) (x₀ : ZMod q) :
    1 / 2 + φ.mass x₀ ^ 2 / 2 * (𝔼 s : _, 𝔼 e ← χ, gap D s e ^ 2) - 2 * ν q ^ (n - 1) ≤
      ((unif _).bind (twoBlocks χ (φ.iid (Fin 2)))).ex (accepts (guessAndAsk D x₀)) := by
  let wrongBy := (φ.iid (Fin 2)).map (· - fun _ => x₀)
  have right : wrongBy.mass 0 = φ.mass x₀ ^ 2 :=
    (Law.pr_congr (φ.iid _) fun _ => sub_eq_zero).trans ((Law.mass_pi _ _).trans (by simp))
  have real := wrongBy.mass_mul_le_ex (fun δ => sub_nonneg.2 (any_guess χ D two δ)) 0
  rw [Law.ex_sub, Law.ex_const, ← scramble_real, right] at real
  show _ ≤ (((unif _).bind (twoBlocks χ _)).bind (scramble x₀)).ex (accepts (twoQuestions D))
  linarith [mul_le_mul_of_nonneg_left (right_guess χ D) (sq_nonneg (φ.mass x₀)),
    mul_nonneg (sq_nonneg (φ.mass x₀)) (pow_nonneg (ν_nonneg (q := q)) (n - 1))]

end OneUnknown
