import Forrelation.Background.Multiplication
import Forrelation.Definitions
import Forrelation.Pairs.Minors
import Shared.Algebra.MvPolynomial.Cube
import Shared.Probability.Measure.Series

/-!
# The Hilbert functions of the restrictions are ranks of submatrices

Take the columns of degree at most `r` in the matrix of multiplication by `P`. Its submatrix on a subcube of monomials is
multiplication by the restriction of `P` to the same subcube of points: deletion sets a variable to 0, and contraction sets it
to 1 and uses up one degree. To use another base point `b`, we translate `P` by `b`, which changes no Hilbert function.
-/

noncomputable section
namespace Forrelation
open Finset Function Matrix
open Complexity (Restriction)

variable {K ι : Type} [Field K]

/-- The restriction `ρ ⊕ b`. -/
def translateRestriction (b : ι → Bool) (ρ : Restriction ι) : Restriction ι := fun i => (ρ i).map (· ^^ b i)

/-- The series `∑ qʳ w(r)` for the restriction of `P` to a subcube. -/
def hilbertSeries (q : ℝ) (P : (ι → Bool) → K) (ρ : Restriction ι) : ℝ := ∑' r, q ^ r * hilbert ((subcube ρ).indicator P) r

variable [Fintype ι] [DecidableEq ι] {P : (ι → Bool) → K} {S : Set (ι → Bool)} {q : ℝ}

theorem summable_hilbert (q_pos : 0 < q) (q_lt : q < 1) (P : (ι → Bool) → K) : Summable fun r => q ^ r * hilbert P r :=
  (summable_geometric_of_lt_one q_pos.le q_lt).mul_of_abs_le fun _ =>
    (abs_of_nonneg (Nat.cast_nonneg _)).trans_le (Nat.cast_le.2 (Submodule.finrank_le _))

/-- The Hilbert function is eventually constant, so `1 - q` times its series is a polynomial in `q`. -/
theorem exists_continuous_hilbertSeries (P : (ι → Bool) → K) (ρ : Restriction ι) :
    ∃ f : ℝ → ℝ, Continuous f ∧ ∀ q, 0 < q → q < 1 → f q = (1 - q) * hilbertSeries q P ρ := by
  let w := hilbert ((subcube ρ).indicator P)
  let n := Fintype.card ι
  have constant (r : ℕ) : w (r + n) = w n := by
    have : lowDegreeIn (cubePoint (σ := ι) (R := K)) (r + n) = lowDegreeIn cubePoint n := by
      simp only [lowDegreeIn_eq_span_prod rangesOverCube_cubePoint.quadratic, n, card_le_univ,
        Nat.le_add_left_of_le (card_le_univ _)]
    simp only [w, hilbert]
    rw [this]
  refine ⟨fun q => (1 - q) * ∑ r ∈ range n, q ^ r * w r + q ^ n * w n, by fun_prop, fun q q_pos q_lt => ?_⟩
  have series := HasSum.sum_range_add (f := fun r => q ^ r * w r) (k := n)
    (((hasSum_geometric_of_lt_one q_pos.le q_lt).mul_right (q ^ n * w n)).congr_fun fun r => by rw [constant]; ring)
  rw [hilbertSeries, series.tsum_eq, mul_add, mul_inv_cancel_left₀ (sub_pos.2 q_lt).ne']

/-! ## Translation -/

theorem hilbert_translate (b : ι → Bool) (P : (ι → Bool) → K) (r : ℕ) : hilbert (translate b P) r = hilbert P r := by
  have le (b : ι → Bool) (P : (ι → Bool) → K) : hilbert (translate b P) r ≤ hilbert P r := by
    refine (Submodule.finrank_mono ?_).trans (Submodule.finrank_map_le (LinearMap.funLeft K K (· - b)) _)
    rintro _ ⟨v, low, rfl⟩
    exact ⟨_, ⟨translate (-b) v, degree_translate low _, rfl⟩, funext fun x => by simp⟩
  exact (le b P).antisymm (by simpa [translate_translate] using le (-b) (translate b P))

theorem hilbertSeries_translate (b : ι → Bool) (ρ : Restriction ι) :
    hilbertSeries q (translate b P) (translateRestriction b ρ) = hilbertSeries q P ρ := by
  have preimage : subcube (translateRestriction b ρ) = (· - b) ⁻¹' subcube ρ :=
    Set.ext fun x => forall_congr' fun i =>
      (by decide : ∀ (s : Option Bool) a c, s.map (· ^^ c) ≠ some (!a) ↔ s ≠ some (!(a ^^ c))) _ _ _
  have : (subcube (translateRestriction b ρ)).indicator (translate b P) = translate b ((subcube ρ).indicator P) := by
    rw [preimage]
    rfl
  simp only [hilbertSeries, this, hilbert_translate]

/-! ## From coefficients to values -/

/-- The columns of degree at most `r` in the matrix of multiplication by `P`. -/
def columnsUpTo (P : (ι → Bool) → K) (r : ℕ) : MonomialMatrix ι Unit K :=
  (block Set.univ {T | size T ≤ r} (multiplication P)).submatrix Prod.fst Prod.fst

/-- The values on `S` of the products of `P` with the monomials in `S` of degree at most `r`. -/
def valuesOn (P : (ι → Bool) → K) (S : Set (ι → Bool)) (r : ℕ) : Matrix (ι → Bool) (ι → Bool) K :=
  block S ({T | size T ≤ r} ∩ S) (diagonal P * zeta K ι)

theorem rankOn_columnsUpTo (P : (ι → Bool) → K) (r : ℕ) (S : Set (ι → Bool)) :
    rankOn (columnsUpTo P r) S = (block S ({T | size T ≤ r} ∩ S) (multiplication P)).rank := by
  have := rank_submatrix (block S S (block Set.univ {T | size T ≤ r} (multiplication P))) (Equiv.prodPUnit.{0, 0} _)
    (Equiv.prodPUnit.{0, 0} _)
  exact congrArg Nat.cast (this.trans (by rw [block_block, Set.univ_inter]))

theorem diagonal_mul_zeta_ne_zero {x T : ι → Bool} (ne : (diagonal P * zeta K ι) x T ≠ 0) : P x ≠ 0 ∧ T ≤ x := by
  rw [diagonal_mul] at ne
  exact ⟨left_ne_zero_of_mul ne, le_of_zeta_ne_zero (right_ne_zero_of_mul ne)⟩

/-- The change from coefficients to values is triangular, so it can be made inside an interval. -/
theorem rankOn_eq_rank_valuesOn (hS : S.OrdConnected) (r : ℕ) : rankOn (columnsUpTo P r) S = (valuesOn P S r).rank := by
  rw [rankOn_columnsUpTo, Nat.cast_inj]
  apply le_antisymm
  · rw [multiplication, block_mul S fun T' x T row column ne ne' =>
      hS.out column.2 row ⟨(diagonal_mul_zeta_ne_zero ne').2, le_of_moebius_ne_zero ne⟩]
    exact rank_mul_le_right _ _
  · rw [valuesOn, ← zeta_mul_multiplication, block_mul S fun x T' T row column ne ne' => ?_]
    · exact rank_mul_le_right _ _
    · obtain ⟨y, -, ne'⟩ := exists_ne_zero_of_sum_ne_zero ne'
      exact hS.out column.2 row ⟨(diagonal_mul_zeta_ne_zero (right_ne_zero_of_mul ne')).2.trans
        (le_of_moebius_ne_zero (left_ne_zero_of_mul ne')), le_of_zeta_ne_zero ne⟩

/-! ## The monomials of a subcube -/

/-- The monomial `a^U` times the contracted variables. -/
private def extend (ρ : Restriction ι) (U : Finset ι) : ι → Bool := fun i => i ∈ U || contracted ρ i

private theorem col_valuesOn {ρ : Restriction ι} {U : Finset ι} {r : ℕ} (mem : extend ρ U ∈ {T | size T ≤ r} ∩ subcube ρ) :
    (valuesOn P (subcube ρ) r).col (extend ρ U) = (subcube ρ).indicator P * fun x => ∏ i ∈ U, cubePoint x i := by
  ext x
  by_cases inside : x ∈ subcube ρ
  · rw [col_apply, valuesOn, block, of_apply, ite_eq_left ⟨inside, mem⟩, diagonal_mul, Pi.mul_apply, Set.indicator_of_mem inside,
      ← Fintype.prod_ite_mem]
    refine congrArg _ (prod_congr rfl fun i _ => ?_)
    have : contracted ρ i = true → x i = true := contracted_le inside i
    simp only [extend, cubePoint]
    grind
  · simp [valuesOn, block, inside]

/-- On a subcube, the monomials of the subcube span the same functions as all monomials do. -/
theorem rank_valuesOn (P : (ι → Bool) → K) (ρ : Restriction ι) (r : ℕ) :
    (valuesOn P (subcube ρ) (r + size (contracted ρ))).rank = hilbert ((subcube ρ).indicator P) r := by
  rw [rank_eq_finrank_span_cols]
  refine le_antisymm (Submodule.finrank_mono (Submodule.span_le.2 ?_)) (Submodule.finrank_mono ?_)
  · rintro _ ⟨T, rfl⟩
    by_cases mem : T ∈ {T | size T ≤ r + size (contracted ρ)} ∩ subcube ρ
    · have le : ∀ i, contracted ρ i = true → T i = true := contracted_le mem.2
      let U : Finset ι := ({i | T i = true} : Finset ι) \ ({i | contracted ρ i = true} : Finset ι)
      have whole : extend ρ U = T := funext fun i => by
        by_cases fixed : contracted ρ i = true <;> simp [extend, U, fixed, le i]
      have few : #U + size (contracted ρ) = size T := card_sdiff_add_card_eq_card (monotone_filter_right _ fun i _ => le i)
      refine ⟨_, (HasDegreeLEIn.prod_coord U).mono (Nat.le_of_add_le_add_right (few.trans_le mem.1)), ?_⟩
      rw [← whole] at mem ⊢
      exact (col_valuesOn mem).symm
    · exact ⟨0, zero_mem _, funext fun x => (mul_zero _).trans (ite_eq_right fun both => mem both.2).symm⟩
  · rw [lowDegreeIn_eq_span_prod rangesOverCube_cubePoint.quadratic, Submodule.map_le_iff_le_comap, Submodule.span_le]
    rintro _ ⟨U, few : #U ≤ r, rfl⟩
    change (subcube ρ).indicator P * (fun x => ∏ i ∈ U, cubePoint x i) ∈ Submodule.span K _
    by_cases deleted : ∃ i ∈ U, ρ i = some false
    · obtain ⟨i, mem, zero⟩ := deleted
      convert Submodule.zero_mem _
      refine funext fun x => mul_eq_zero.2 (or_iff_not_imp_left.2 fun ne => prod_eq_zero mem ?_)
      simpa [zero, cubePoint] using (by_contra fun outside => ne (Set.indicator_of_notMem outside _) : x ∈ subcube ρ) i
    · refine Submodule.subset_span ⟨_, col_valuesOn ⟨?_, fun i => ?_⟩⟩
      · exact (card_le_card fun i => by simp [extend]).trans ((card_union_le U _).trans (Nat.add_le_add_right few _))
      · rcases state : ρ i with _ | _ | _ <;> simp [extend, contracted, state]
        exact fun mem => deleted ⟨i, mem, state⟩

/-- The generating function of the ranks on a subcube is the Hilbert series of the restriction. -/
theorem hasSum_rankOn (q_pos : 0 < q) (q_lt : q < 1) (P : (ι → Bool) → K) (ρ : Restriction ι) :
    HasSum (fun r => q ^ r * rankOn (columnsUpTo P r) (subcube ρ)) (q ^ size (contracted ρ) * hilbertSeries q P ρ) := by
  simp only [rankOn_eq_rank_valuesOn (ordConnected_subcube ρ)]
  rw [← hasSum_nat_add_iff' (size (contracted ρ)), sum_eq_zero fun r low => ?_, sub_zero]
  · refine ((summable_hilbert q_pos q_lt _).hasSum.mul_left _).congr_fun fun r => ?_
    rw [rank_valuesOn]
    ring
  · have : valuesOn P (subcube ρ) r = 0 := Matrix.ext fun x T => ite_eq_right fun ⟨_, le, mem⟩ =>
      (mem_range.1 low).not_ge ((size_mono (contracted_le mem)).trans le)
    simp [this]

end Forrelation
