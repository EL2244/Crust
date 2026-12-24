import Toolkit.Background
/-!
# Computing the dual of a code

To find parity checks for the rows of `G`, append uniform rows until the result `T` is invertible. The last rows of the
transposed inverse of `T` are then orthogonal to those of `G`, and its first rows decode a codeword.

The equivalence `ι : n ⊕ r ≃ m` says which rows of a square matrix come first (`top`) and which come last (`bot`).
-/
namespace Toolkit.SyndromeForm
noncomputable section
open Classical Law Matrix Completion
open Fintype (card)
variable {R m n r : Type} [CommRing R] [Finite R] [Fintype m] [Fintype n] [Fintype r] [DecidableEq m] [DecidableEq n]
  [DecidableEq r]

/-- Try `t + 1` times to complete `G` to an invertible `T`. Return whether that worked, and the two blocks of `T⁻¹ᵀ`. -/
def dual (ι : n ⊕ r ≃ m) (t : ℕ) (G : Matrix n m R) : Law (Bool × Matrix n m R × Matrix r m R) := do
  let T ← complete ι t G
  let v ← pure (invert T)
  pure (v.1, top ι v.2ᵀ, bot ι v.2ᵀ)

section
variable {B : Operations} [Arith B R] {c : ℕ} (inverts : Computes B (invert : Matrix m m R → _) c)
include inverts

/-- Each try takes one elimination. -/
theorem complete_program (ι : n ⊕ r ≃ m) (t : ℕ) :
    Program B (complete (R := R) ι t) ((t + 1) * (c + 6 * (card m + 1) ^ 2)) := by
  have size : card m = card n + card r := by simpa using (Fintype.card_congr ι).symm
  have stacked : Computes B (fun p : Matrix n m R × Matrix r m R => stack ι p.1 p.2) _ :=
    Computes.matrix (c := 0) fun i j => by
      simp only [stack, of_apply]
      cases ι.symm i
      exacts [Computes.id.fst.entry, Computes.id.snd.entry]
  have once : Program B (fun G : Matrix n m R => (unif (Matrix r m R)).map (stack ι G)) _ := Program.uniformMat.map stacked
  induction t with
  | zero => exact once.le (by rw [size]; cost)
  | succ t others =>
    refine (once.bind <| (others.call Computes.id.fst).bind <|
      Computes.iteWide (e := 0 + c) ?_ Computes.id.fst.snd Computes.id.snd).le (by rw [size]; cost)
    exact Program.call inverts.fst Computes.id.fst.snd

theorem dual_program (ι : n ⊕ r ≃ m) (t : ℕ) : Program B (dual (R := R) ι t) ((t + 2) * (c + 6 * (card m + 1) ^ 2)) := by
  have size : card m = card n + card r := by simpa using (Fintype.card_congr ι).symm
  have completes := complete_program inverts ι t
  unfold dual top bot; prog [inverts, completes]; rw [size]; cost

end

variable (R m n r) in
/-- The bound of a reduction that completes `n` rows by `r` more, in `t + 1` tries. It divides by the probability of success,
and adds the probability that `r` uniform rows do not have full rank. -/
def bound (t : ℕ) (ε : ℝ) : ℝ := ε / keep R r m t + (1 - invertibleFraction R m / invertibleFraction R n)

theorem bound_mono (t : ℕ) {ε ε' : ℝ} (h : ε ≤ ε') : bound R m n r t ε ≤ bound R m n r t ε' :=
  add_le_add (div_le_div_of_nonneg_right h (keep_pos t).le) le_rfl

/-- With 23 tries and `r ≥ 11`, the completion succeeds with probability at least `1 / 1.001`. -/
theorem bound_le {ρ : ℕ} (res : LocalWithResidue R ρ) (size : card n + card r = card m) (large : 11 ≤ card r) {ε : ℝ}
    (nonneg : 0 ≤ ε) : bound R m n r 22 ε ≤ 1.001 * ε + (ρ : ℝ)⁻¹ ^ card n / (ρ - 1) := by
  have deficient : (ρ : ℝ)⁻¹ ^ card r / (ρ - 1) ≤ 2⁻¹ ^ 11 :=
    calc _ ≤ (ρ : ℝ)⁻¹ ^ card r := rankDeficit_le res _
      _ ≤ 2⁻¹ ^ card r := pow_le_pow_left₀ (by positivity) (inv_anti₀ (by norm_num) res.two_le) _
      _ ≤ 2⁻¹ ^ 11 := pow_le_pow_of_le_one (by norm_num) (by norm_num) large
  have succeeds : (1.001 : ℝ)⁻¹ ≤ keep R r m 22 :=
    calc (1.001 : ℝ)⁻¹ ≤ 1 - (5 / 7) ^ (22 + 1) - 2⁻¹ ^ 11 := by norm_num
      _ ≤ _ := (sub_le_sub_left deficient _).trans (le_keep res size 22)
  exact add_le_add (div_le_mul (by norm_num) succeeds ε nonneg) (miss_le res ((add_comm _ _).trans size))

/-- The steps of 23 tries at a matrix of side `m`, one more elimination, and the products around the call. -/
def steps (m c : ℕ) : ℕ := 26 * (gaussCost m m c + 6 * (m + 1) ^ 2)

/-! ## Two facts about uniform values, for both directions -/

omit [DecidableEq m] [DecidableEq n] in
theorem ex_transpose (F : Matrix n m R → ℝ) : ((unif (Matrix m n R)).ex fun A => F Aᵀ) = (unif _).ex F :=
  ex_unif_comp transpose_uniform F

omit [DecidableEq m] in
/-- Under a matrix with a right inverse, a uniform word has a uniform syndrome. -/
theorem syndrome_uniform {H : Matrix r m R} {W : Matrix m r R} (h : H * W = 1) (F : (r → R) → ℝ) :
    ((unif (m → R)).ex fun b => F (H *ᵥ b)) = (unif _).ex F :=
  ex_unif_onto (H *ᵥ ·) (mulVec_add H) (fun y => ⟨W *ᵥ y, by simp [h]⟩) F

end
end Toolkit.SyndromeForm
