import Toolkit.StandardForms.SyndromeForm.DualCode
import Toolkit.VisibleStructure.FastReduction.RowsSpan
import Toolkit.VisibleStructure.SymmetricBlocks.DrawFactors
/-!
# Drawing a solution `X` in cubic time

It suffices to find, for any `Y₁` and `Y₂`, one `X` for which both `Xᵀ Aᵢ - Yᵢ` are symmetric, since such an `X` corrects a
uniform matrix to a uniform solution. We take `X = Wᵀ + V`, where `W Aᵢ - Yᵢ = Aᵢᵀ V`.

Completing `A₁` to an invertible matrix gives `L` and `P` with `L A₁ = 1` and `P A₁ = 0`. Write `W = S L + U P`. The first
block is then satisfied by `V = Lᵀ (S - Y₁)`. With `F = L A₂` and `G = P A₂`, the second becomes the Sylvester equation

    S F - Fᵀ S + U G = Y₂ - Fᵀ Y₁.

The matrices `F` and `G` are uniform, so the rows of the `G Fⁱ` usually span, and the equation can be solved quickly.
-/
namespace Toolkit.SymmetricBlocks
noncomputable section
open Classical Law Matrix Factoring
open Completion (complete top bot)
variable {R : Type} [CommRing R] {n d g ℓ ρ : ℕ}
  (inverse : Matrix (Fin ℓ × Fin g) (Fin d) R → Matrix (Fin d) (Fin ℓ × Fin g) R)

/-- A matrix `X` for which both `Xᵀ Aᵢ - Yᵢ` are symmetric. -/
def particular (A : Blocks R n d) (L : Mat R d n) (P : Mat R g n) (Y : Bool → Mat R d d) : Mat R n d :=
  let F := L * block A true
  let SU := sylvester inverse F Fᵀ (P * block A true) (Y true - Fᵀ * Y false)
  (SU.1 * L + SU.2 * P)ᵀ + Lᵀ * (SU.1 - Y false)

/-- If `W Aᵢ - Yᵢ = Aᵢᵀ V`, then `X = Wᵀ + V` gives `Xᵀ Aᵢ - Yᵢ = Aᵢᵀ V + Vᵀ Aᵢ`, which is symmetric. -/
theorem equations_transpose_add {A : Blocks R n d} {W : Mat R d n} {V : Mat R n d} {Y : Bool → Mat R d d}
    (h : ∀ i, W * block A i - Y i = (block A i)ᵀ * V) : equations A (Wᵀ + V) = asymmetry Y := by
  have product (i : Bool) : (Wᵀ + V)ᵀ * block A i = Y i + ((block A i)ᵀ * V + Vᵀ * block A i) := by
    rw [transpose_add, transpose_transpose, Matrix.add_mul, ← h]; abel
  simp only [equations, product]
  rw [asymmetry_add, add_eq_left]
  exact asymmetry_eq_zero.2 fun i => by simp only [transpose_add, transpose_mul, transpose_transpose, add_comm]

variable {inverse} in
theorem particular_spec {A : Blocks R n d} {L : Mat R d n} {P : Mat R g n} (hL : L * block A false = 1)
    (hP : P * block A false = 0) (finds : FindsLeftInverses inverse)
    (spans : LeftInvertible (krylov ℓ (L * block A true) (P * block A true))) (Y : Bool → Mat R d d) :
    equations A (particular inverse A L P Y) = asymmetry Y := by
  refine equations_transpose_add fun i => ?_
  rw [← Matrix.mul_assoc (block A i)ᵀ, ← transpose_mul, Matrix.add_mul, Matrix.mul_assoc, Matrix.mul_assoc]
  cases i
  · simp [hL, hP]
  · have solves := sylvester_spec ((finds _).2 spans) (L * block A true)ᵀ (Y true - (L * block A true)ᵀ * Y false)
    generalize sylvester inverse (L * block A true) _ (P * block A true) _ = SU at solves
    rw [← eq_sub_iff_add_eq.1 solves, Matrix.mul_sub]; abel

variable [Finite R] (split : Fin d ⊕ Fin g ≃ Fin n) (τ : ℕ)

/-- Try `τ + 1` times to complete `A₁`, which gives `L` and `P`. Then correct a uniform `X` to a solution. -/
def drawFast (A : Blocks R n d) : Law (Mat R n d) := do
  let LP ← SyndromeForm.dual split τ (block A false)ᵀ
  let X ← unif (Mat R n d)
  pure (X - particular inverse A LP.2.1 LP.2.2 (upper (equations A X)))

variable (ℓ) in
/-- All goes well: the completion `T` of `A₁` is invertible, and the rows of the `G Fⁱ` span. -/
def GoesWell (A₂ : Mat R n d) (T : Mat R n n) : Prop :=
  IsUnit T.det ∧ LeftInvertible (krylov ℓ (top split T⁻¹ᵀ * A₂) (bot split T⁻¹ᵀ * A₂))

variable (R ℓ) in
/-- The probability that it does not, for a uniform `A`. -/
def failure : ℝ :=
  (unif (Blocks R n d)).ex fun A => (complete split τ (block A false)ᵀ).pr (¬ GoesWell ℓ split (block A true) ·)

variable {inverse} in
/-- When all goes well the solution is uniform, so the fast program is nearly as good as the slow one. -/
theorem drawFast_close (finds : FindsLeftInverses inverse) :
    DrawsSolutions (drawFast inverse split τ) (2 * failure R ℓ split τ + dependence R n d) := by
  intro f bounded
  rw [dependence, ideal_eq_weight, ideal_eq, failure, ← ex_const_mul, ← ex_add]
  refine abs_ex_sub_le _ fun A => ?_
  simp only [drawFast, SyndromeForm.dual, invert, ex_bind', ex_pure']
  rw [← ex_const (complete split τ (block A false)ᵀ) (overSolutions _ _),
    ← ex_const (complete split τ (block A false)ᵀ) (weight A * _), ← ex_ind, ← ex_const_mul, ← ex_add, ← ex_sub]
  refine (abs_ex_le _ _).trans (Completion.ex_complete_mono split τ fun T completes => ?_)
  by_cases well : GoesWell ℓ split (block A true) T
  · obtain ⟨hL, hP, -⟩ := Completion.blocks split well.1
    rw [completes, transpose_transpose] at hL hP
    have solves (y : Equation d → R) := (particular_spec hL hP finds well.2 (upper y)).trans (asymmetry_upper y)
    rw [ex_corrected (equations_add_right A) _ solves fun X => ind (LeftInvertible X) * f A X, sub_self, abs_zero]
    exact add_nonneg (mul_nonneg zero_le_two (ind_nonneg _)) (mul_nonneg (weight_nonneg A) (ind_nonneg _))
  · refine (abs_sub _ _).trans
      ((add_le_add (abs_ex_le_const _ fun _ => abs_ind_mul_le_one (bounded _ _)) (abs_le_weight A (bounded A))).trans ?_)
    rw [ind_pos well]
    linarith [weight_le A]

/-- Given an invertible completion of `A₁`, the matrices `F` and `G` are uniform. -/
theorem ex_top_bot {T : Mat R n n} (invertible : IsUnit T.det) (f : Mat R d d × Mat R g d → ℝ) :
    ((unif (Mat R n d)).ex fun A₂ => f (top split T⁻¹ᵀ * A₂, bot split T⁻¹ᵀ * A₂)) = (unif _).ex f := by
  refine ex_unif_onto (fun A₂ : Mat R n d => (top split T⁻¹ᵀ * A₂, bot split T⁻¹ᵀ * A₂))
    (fun _ _ => by simp [Matrix.mul_add]) (fun ⟨F, G⟩ => ?_) f
  let both : Mat R n d := of fun x y => Sum.elim (F · y) (G · y) (split.symm x)
  have entry (x : Fin d ⊕ Fin g) (y : Fin d) : (T⁻¹ᵀ * (Tᵀ * both)) (split x) y = Sum.elim (F · y) (G · y) x := by
    rw [← Matrix.mul_assoc, ← transpose_mul, mul_nonsing_inv T invertible]
    simp [both]
  exact ⟨Tᵀ * both, Prod.ext (Matrix.ext fun x => entry (.inl x)) (Matrix.ext fun x => entry (.inr x))⟩

/-- All the tries at completing `A₁` may fail, or `A₁` may have no completion, or the rows may not span. -/
theorem failure_le (res : LocalWithResidue R ρ) (two_le : 2 ≤ g) (long : d + g ≤ g * ℓ) :
    failure R ℓ split τ ≤ rankDeficit ρ 0 ^ (τ + 1) + rankDeficit ρ g + 3 * (ρ : ℝ)⁻¹ ^ (g - 1) := by
  have twoBlocks : failure R ℓ split τ = (unif (Mat R d n × Mat R n d)).ex fun x =>
      (complete split τ x.1).ex fun T => ind (¬ GoesWell ℓ split x.2 T) :=
    ex_unif_onto (fun A : Blocks R n d => ((block A false)ᵀ, block A true)) (fun _ _ => rfl)
      (fun x => ⟨ofBlocks fun i => bif i then x.2 else x.1ᵀ, rfl⟩)
      fun x => (complete split τ x.1).ex fun T => ind (¬ GoesWell ℓ split x.2 T)
  have givenT (T : Mat R n n) : (unif (Mat R n d)).pr (¬ GoesWell ℓ split · T)
      ≤ 1 - (if IsUnit T.det then 1 else 0) + 3 * (ρ : ℝ)⁻¹ ^ (g - 1) := by
    split_ifs with invertible
    · simp only [GoesWell, invertible, true_and, sub_self, zero_add]
      exact (ex_top_bot split invertible fun x => ind (¬ LeftInvertible (krylov ℓ x.1 x.2))).trans_le
        (pr_not_spanning res two_le long)
    · exact (pr_le_one _ _).trans (by rw [sub_zero]; exact le_add_of_nonneg_right (by positivity))
  have notCompleted : 1 - Completion.keep R (Fin g) (Fin n) τ ≤ rankDeficit ρ 0 ^ (τ + 1) + rankDeficit ρ g := by
    have sizes := (Fintype.card_sum.symm).trans (Fintype.card_congr split)
    have nonneg := sub_nonneg.2 (invertibleFraction_le_one (R := R) (n := Fin g))
    have oneTry : 1 - invertibleFraction R (Fin g) ≤ rankDeficit ρ 0 := by
      rw [invertibleFraction_eq res, sub_le_comm]; exact le_fullRank res.two_le _ 0
    have completable : 1 - rankDeficit ρ g ≤ fullRank ρ d g := le_fullRank res.two_le d g
    have atMostOne : fullRank ρ d g ≤ 1 := (pr_leftInvertible res rfl).ge.trans (pr_le_one _ _)
    rw [Completion.keep, Completion.invertibleFraction_div res sizes, Fintype.card_fin, Fintype.card_fin]
    linarith [pow_le_pow_left₀ nonneg oneTry (τ + 1), mul_nonneg (pow_nonneg nonneg (τ + 1)) (sub_nonneg.2 atMostOne)]
  rw [twoBlocks, ex_unif_pair]
  refine (ex_mono _ fun A₁ => (ex_comm _ (complete split τ A₁) _).trans_le (ex_mono _ givenT)).trans ?_
  simp only [ex_add, ex_sub, ex_const]
  rw [Completion.ex_complete, ex_const, mul_one]
  linarith

/-! ## The steps -/

/-- The steps of `drawFast`: the tries at a completion, one elimination, Horner's rule and a few products. -/
def fastSteps (n d g ℓ τ c : ℕ) : ℕ :=
  (τ + 2) * (gaussCost n n c + 6 * (n + 1) ^ 2) + (inverseSteps (ℓ * g) d c + sylvesterSteps d g ℓ)
    + 20 * (n + d + g + 1) ^ 3

variable {inverse} in
theorem drawFast_program [NeZero n] {B : Operations} [Arith B R] {c : ℕ} (res : LocalWithResidue R ρ)
    (inverts : Inverts B R c) (inverseProgram : Computes B inverse (inverseSteps (ℓ * g) d c)) :
    Program B (drawFast inverse split τ) (fastSteps n d g ℓ τ c) := by
  have upperProgram : Computes B (upper : (Equation d → R) → _) _ :=
    Computes.array fun i => Computes.matrix (c := 1) fun a b => by
      by_cases above : a < b <;> simp only [upper, of_apply, above, dite_true, dite_false]
      exacts [Program.le Computes.id.get (Nat.zero_le _), Computes.const]
  have particularProgram : Computes B
      (fun x : (Blocks R n d × Mat R d n) × Mat R g n × (Bool → Mat R d d) => particular inverse x.1.1 x.1.2 x.2.1 x.2.2)
      (inverseSteps (ℓ * g) d c + sylvesterSteps d g ℓ + 10 * (n + d + g + 1) ^ 3) := by
    refine Program.congr (f := fun x => do
      let F ← pure (x.1.2 * block x.1.1 true)
      let SU ← pure (sylvester inverse F Fᵀ (x.2.1 * block x.1.1 true) (x.2.2 true - Fᵀ * x.2.2 false))
      pure ((SU.1 * x.1.2 + SU.2 * x.2.1)ᵀ + x.1.2ᵀ * (SU.1 - x.2.2 false))) ?_
      fun _ => by simp only [pure_bind, particular]
    wire [sylvester_program inverseProgram, block_program R n d B]; cost
  unfold drawFast fastSteps
  wire [particularProgram, upperProgram, SyndromeForm.dual_program (invert_program inverts res) split τ,
    equations_program B R n d, block_program R n d B]
  cost

end
end Toolkit.SymmetricBlocks
