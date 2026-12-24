import DecodingToLWE.SmallErrors.DrawingTheLines
import DecodingToLWE.Tools.UniformMatrix.LinearEquations

/-! # Hiding the lines (Section 3, and Step 2 of Proposition 11.1)

The lines can be seen in the matrix. But its noisy codewords look uniform, so a matrix with such codewords as columns looks
uniform too. A sum of a few columns is another noisy codeword, and by the hardness of sparse subset sum it is as good as a fresh
one. This is Corollary 7.9. The new secret picks one column from each of `z` lists, and every column brings its own copy of the
errors. -/

noncomputable section
namespace DecodingToLWE.Lines
open Classical Matrix
local prefix:max "#" => Fintype.card

section
variable {Z M : Type} [Fintype Z] [Fintype M] {d Q : ℕ} [NeZero d]

/-- Equations with a uniform matrix and a regular secret, which picks one of the entries `V` in each of the lists `I`. The
equations `M` have errors from `ζ`, and the equations `l` have none. -/
def regularEquations [NeZero Q] (I V l : Type) [Fintype I] [Fintype V] [Nonempty V] [Fintype l] (ζ : Law (M → ZMod Q)) :=
  noisyKnapsack (G := M ⊕ l → ZMod Q) do
    let x ← oneFromEach I V
    let e ← ζ
    pure (x, Sum.elim e 0)

variable {I : Type} [Fintype I]

theorem ex_regularEquations [NeZero Q] {V l : Type} [Fintype V] [Nonempty V] [Fintype l] (ζ : Law (M → ZMod Q)) (F : _ → ℝ) :
    (regularEquations I V l ζ).real.ex F = ζ.ex fun e => (oneFromEach I V).ex fun x =>
      (unif (I × V → M ⊕ l → ZMod Q)).ex fun h => F (h, ∑ j, x j • h j + Sum.elim e 0) := by
  simp only [regularEquations, noisyKnapsack, vsUniform, planted, ex_map, ex_bind, ex_pure]
  exact (ex_comm _ _ _).trans ((ex_congr fun x => ex_comm _ _ _).trans (ex_comm _ _ _))

/-- The small errors of several copies, added up over the integers. Copy `i` has the large error `ν (i, P)` at the point `P`. -/
def summed (ν : I × Point Z d → ZMod Q) (X : Point Z d) : ℤ := (∑ a, smallErrors a.2 (ν a) X : ℕ)

theorem total_spread (ψ : Law (ZMod Q)) :
    (total fun _ : I => spread <$> iid ψ (Point Z d)) = modulo Q (summed <$> iid ψ (I × Point Z d)) := ext_ex fun F => by
  rw [total, pi_map (fun _ : I => iid ψ (Point Z d)) fun _ => spread]
  simp only [modulo, ex_map]
  rw [ex_pi_curry]
  refine ex_congr fun ν => congrArg F (funext fun X => ?_)
  rw [summed, Fintype.sum_prod_type, Finset.sum_apply, Int.cast_natCast]
  simp only [spread, Nat.cast_sum]

end

/-- Our regular secret has `z` lists. There are `k` equations without errors, which will serve to check a secret. -/
abbrev Sizes.withErrors (s : Sizes) {M : Type} [Fintype M] (ζ : Law (M → ZMod s.Q)) :=
  regularEquations (Fin s.z) (Fin s.listLength) (Fin s.k) ζ

/-- The sum of `z` copies of the small errors. -/
def Sizes.summedErrors (s : Sizes) : Law (s.Equation → ℤ) := summed <$> iid s.largeError (Fin s.z × s.Equation)

/-- Equations with a uniform matrix, whose errors still lie on lines. -/
abbrev withUniformMatrix (s : Sizes) := s.withErrors (modulo s.Q s.summedErrors)

/-- **Step 2.** The subset sum has a row for each old unknown, each line and each equation without errors. -/
theorem hide_lines [Subroutines] (h : IsHard withLines) (sums : SubsetSumIsHard) : IsHard withUniformMatrix :=
  (Asymptotically.and h sums).step 31 fun s K below ⟨hard, sums⟩ => by
    have rows : #((Fin s.k ⊕ Line (Fin s.planes) s.d s.Q) ⊕ Fin s.k) = s.k + s.Q * (s.planes * s.d) + s.k := by
      simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, ZMod.card]
    have lists := sums ((Fin s.k ⊕ Line (Fin s.planes) s.d s.Q) ⊕ Fin s.k) (Fin s.listLength) (by have := s.z_le_k; omega)
      (by rw [Fintype.card_fin]; exact Nat.mul_le_mul_right _ (by have := s.few_lines; omega))
      ((Fintype.card_fin _).trans_le s.listLength_le)
    cases id below
    have hidden := ProgramHard.uniform_matrix (a := 1) hard lists below.two below.Q below.equations
      (by rw [Fintype.card_sum] at rows; linarith [s.few_lines, s.room 0, s.k_pos, Fintype.card_fin s.k])
      (by rwa [Fintype.card_fin]) (by rwa [Fintype.card_fin]) (by rwa [Fintype.card_fin])
    rwa [total_spread, pow_one] at hidden

end DecodingToLWE.Lines
