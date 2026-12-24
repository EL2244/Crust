import SearchToDecision.Uniformity.Correlogram
import SearchToDecision.Uniformity.GoldreichLevin

/-!
# Frequencies label the columns

A frequency `b = (u, w)` at `Y` labels the column `i` by the entries `(uY)ᵢ` and `wᵢ`. Rescaling the column multiplies the first
and divides the second. Two columns *agree*, with the scalar `c`, if their labels are related in this way. The weight of the
frequencies at which they agree is an invariant, with these two columns marked. The paper writes `V_{ijλ}` for it, and says that
`b` satisfies the triple.
-/

noncomputable section
namespace SearchToDecision
open Complexity Matrix
open Fintype (card)
open Cancellation (Step)

variable {F ρ ι : Type} [Field F] [Fintype ρ]

/-- The label that the frequency `b` gives to the column `i`. -/
def columnLabel (Y : Matrix ρ ι F) (b : Step F ρ ι) (i : ι) : F × F := ((b.1 ᵥ* Y) i, b.2 i)

/-- How a label changes when its column is multiplied by `c`. -/
def rescaleLabel (c : Fˣ) (x : F × F) : F × F := (c * x.1, (c⁻¹ : Fˣ) * x.2)

@[simp] theorem rescaleLabel_one (x : F × F) : rescaleLabel 1 x = x := by simp [rescaleLabel]

theorem rescaleLabel_mul (c c' : Fˣ) (x : F × F) : rescaleLabel (c * c') x = rescaleLabel c (rescaleLabel c' x) := by
  simp only [rescaleLabel, mul_inv, Units.val_mul, mul_assoc]

theorem rescaleLabel_eq_iff (c : Fˣ) (x x' : F × F) : rescaleLabel c x = x' ↔ x = rescaleLabel c⁻¹ x' := by
  constructor <;> rintro rfl <;> simp [← rescaleLabel_mul]

/-- At the frequency `b`, the column `j` has the label of `c` times the column `i`, where `x = ((i, j), c)`. -/
def Agree (Y : Matrix ρ ι F) (b : Step F ρ ι) (x : (ι × ι) × Fˣ) : Prop :=
  columnLabel Y b x.1.2 = rescaleLabel x.2 (columnLabel Y b x.1.1)

variable [Fintype ι] [DecidableEq ι]

/-- The frequency at `Y` that corresponds to the frequency `b` at `S Y g`. -/
def pullBack (S : Matrix ρ ρ F) (g : MonomialMap F ι) (b : Step F ρ ι) : Step F ρ ι := (b.1 ᵥ* S, g.matrix *ᵥ b.2)

theorem pullBack_zero (S : Matrix ρ ρ F) (g : MonomialMap F ι) : pullBack S g 0 = 0 := by simp [pullBack]

/-- A monomial map carries the labels along with the columns. -/
theorem columnLabel_monomial (S : Matrix ρ ρ F) (g : MonomialMap F ι) (Y : Matrix ρ ι F) (b : Step F ρ ι) (j : ι) :
    columnLabel (S * Y * g.matrix) b j = rescaleLabel (g.scalar j) (columnLabel Y (pullBack S g b) (g.perm j)) := by
  have entry : (g.matrix *ᵥ b.2) (g.perm j) = g.scalar j * b.2 j :=
    (Fintype.sum_eq_single j fun i ne => by simp [MonomialMap.matrix, ne.symm]).trans (by simp [MonomialMap.matrix])
  simp only [columnLabel, rescaleLabel, pullBack, entry, Units.inv_mul_cancel_left, ← vecMul_vecMul, g.vecMul_matrix_apply]
  rw [mul_comm]

variable [Fintype F] [DecidableEq ρ] {S : Matrix ρ ρ F}

theorem pullBack_bijective (unit : IsUnit S) (g : MonomialMap F ι) : (pullBack S g).Bijective :=
  ((vecMul_injective_of_isUnit unit).prodMap (mulVec_injective_of_isUnit g.isUnit_matrix)).bijective_of_finite

theorem pullBack_eq_zero (unit : IsUnit S) (g : MonomialMap F ι) (b : Step F ρ ι) : pullBack S g b = 0 ↔ b = 0 :=
  (pullBack_bijective unit g).1.eq_iff' (pullBack_zero S g)

/-- The weight of the nonzero frequencies at which the triple `x` agrees. -/
def agreeWeight (Φ : Matrix ρ ι F → Step F ρ ι → ℝ) (x : (ι × ι) × Fˣ) (Y : Matrix ρ ι F) : ℝ :=
  weightWhere (Φ Y) fun b => Agree Y b x ∧ b ≠ 0

variable {Φ : Matrix ρ ι F → Step F ρ ι → ℝ}

theorem variance_eq_weightWhere (f : Step F ρ ι → ℝ) : Var f = weightWhere f (· ≠ 0) := by
  classical
  rw [variance_eq_sum_fourierWeight, weightWhere_eq, ← Finset.sum_filter, Finset.filter_ne']

/-- Every column agrees with itself, so the variance of `Φ Y` is one of these weights. -/
theorem agreeWeight_self (i : ι) (Y : Matrix ρ ι F) : agreeWeight Φ ((i, i), 1) Y = Var (Φ Y) :=
  (weightWhere_congr _ fun b => by simp [Agree]).trans (variance_eq_weightWhere _).symm

namespace Machine.Correlogram
variable [Bits F] {M : Machine F} {s : ℝ}

theorem weight_monomial (hΦ : M.Correlogram Φ s) (unit : IsUnit S) (g : MonomialMap F ι) (Y : Matrix ρ ι F) (b : Step F ρ ι) :
    fourierWeight (Φ (S * Y * g.matrix)) b = fourierWeight (Φ Y) (pullBack S g b) := by
  have bijective : Function.Bijective fun x : Step F ρ ι => (S *ᵥ x.1, x.2 ᵥ* g.matrix) :=
    ((mulVec_injective_of_isUnit unit).prodMap (vecMul_injective_of_isUnit g.isUnit_matrix)).bijective_of_finite
  have moves (x : Step F ρ ι) : Φ (S * Y * g.matrix) (S *ᵥ x.1, x.2 ᵥ* g.matrix) = Φ Y x :=
    (hΦ.columns g (S * Y) (S *ᵥ x.1, x.2)).trans (hΦ.rows S Y x unit)
  rw [fourierWeight, ← fourier_comp _ b bijective (b' := pullBack S g b), funext moves, fourierWeight]
  intro x
  simp only [pair_prod, pair_vector, pullBack]
  rw [dotProduct_mulVec, dotProduct_comm b.2, dotProduct_comm (_ *ᵥ _), dotProduct_mulVec]

theorem agreeWeight_monomial (hΦ : M.Correlogram Φ s) (unit : IsUnit S) (g : MonomialMap F ι) (Y : Matrix ρ ι F) (i j : ι)
    (c : Fˣ) : agreeWeight Φ ((i, j), c) (S * Y * g.matrix) =
      agreeWeight Φ ((g.perm i, g.perm j), (g.scalar j)⁻¹ * (c * g.scalar i)) Y := by
  classical
  simp only [agreeWeight, weightWhere_eq]
  refine Fintype.sum_bijective _ (pullBack_bijective unit g) _ _ fun b => if_congr ?_ (hΦ.weight_monomial unit g Y b) rfl
  simp only [Agree, columnLabel_monomial, rescaleLabel_eq_iff (g.scalar j), rescaleLabel_mul, ne_eq, pullBack_eq_zero unit]

/-- Agreement is orthogonality to two vectors, so a circuit can estimate its weight. -/
theorem estimates_agreeWeight (hΦ : M.Correlogram Φ s) (i j : ι) (c : Fˣ) :
    M.Estimates (fun Y => agreeWeight Φ ((i, j), c) Y / 2) (s + s + 1 + 1) := by
  let test (a : F) : ι → F := Pi.single j 1 - Pi.single i a
  let H (Y : Matrix ρ ι F) (l : Bool) : Step F ρ ι := cond l (Y *ᵥ test c, 0) (0, test (c⁻¹ : Fˣ))
  have tests (v : ι → F) (a : F) : v ⬝ᵥ test a = 0 ↔ v j = a * v i := by
    simp only [test, dotProduct_sub, dotProduct_single, mul_one, sub_eq_zero, mul_comm a]
  have orthogonal (Y b) : Orthogonal (H Y) b ↔ Agree Y b ((i, j), c) := by
    simp only [Orthogonal, Bool.forall_bool, H, Bool.cond_true, Bool.cond_false, pair_prod, pair_vector, dotProduct_zero, add_zero,
      zero_add, dotProduct_mulVec, tests, Agree, columnLabel, rescaleLabel, Prod.mk.injEq, and_comm]
  have whole : M.Estimates (fun Y => weightWhere (Φ Y) (Orthogonal (H Y))) (s + s + 1) := .orthogonalWeight fun x a =>
    (hΦ.estimates (x + (0, a false • test (c⁻¹ : Fˣ))) (a true • test c)).congr fun Y => by
      simp [H, mulVec_smul, add_assoc]
  have mean : M.Estimates (fun Y => 𝔼 x, Φ Y x) s := .ex _ fun x => (hΦ.estimates x 0).congr fun Y => by
    rw [mulVec_zero, Prod.mk_zero_zero, add_zero]
  refine (whole.half_sub (mean.mul mean)).congr fun Y => ?_
  have at_zero (b) : Orthogonal (H Y) b ∧ b = 0 ↔ b = 0 := and_iff_right_of_imp fun zero l => by simp [zero]
  rw [weightWhere_split (Φ Y) (Orthogonal (H Y)) (· = 0), weightWhere_congr _ at_zero, weightWhere_eq_self, fourierWeight_zero,
    sq, add_sub_cancel_left]
  simp only [agreeWeight, orthogonal]

theorem invariant (hΦ : M.Correlogram Φ s) (i j : ι) (c : Fˣ) :
    M.Invariant (fun Y => agreeWeight Φ ((i, j), c) Y / 2) {i, j} (s + s + 1 + 1) where
  estimates := hΦ.estimates_agreeWeight i j c
  rows S Y unit := by simpa using hΦ.agreeWeight_monomial unit 1 Y i j c
  marked g fixes Y := by simpa [fixes i (by simp), fixes j (by simp)] using hΦ.agreeWeight_monomial isUnit_one g Y i j c

end Machine.Correlogram

end SearchToDecision
