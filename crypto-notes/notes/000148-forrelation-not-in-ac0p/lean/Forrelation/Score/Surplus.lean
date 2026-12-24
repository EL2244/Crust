import Forrelation.Score.HilbertFunction
import Forrelation.Statements

/-!
# The surplus is small (Lemma 3.2)

The Hilbert function `w(r)` is at least the number of accepted inputs in any Hamming ball of radius `r`, and at most the number
in any ball of radius `r + d`. We sum this against `qʳ` and choose the centre at random.
-/

noncomputable section
namespace Forrelation
open Finset Function Matrix
open Complexity (Restriction)

variable {K ι : Type} [Field K] [Fintype ι] [DecidableEq ι] {P : (ι → Bool) → K} {S : Set (ι → Bool)} {d : ℕ} {q : ℝ}

/-! ## Balls around the origin -/

/-- The number of accepted inputs in `S` that have at most `r` ones. -/
def acceptedWithin (P : (ι → Bool) → K) (r : ℕ) : Quantity ι := fun S =>
  ∑ x, accepts P x * countOne x S * if size x ≤ r then 1 else 0

open Classical in
theorem acceptedWithin_eq_card (r : ℕ) : acceptedWithin P r S = #{x | size x ≤ r ∧ x ∈ S ∧ P x ≠ 0} := by
  rw [← sum_boole]
  exact sum_congr rfl fun x _ => by simp only [accepts, countOne]; grind

/-- The accepted inputs in the ball give a triangular submatrix. -/
theorem acceptedWithin_le_rankOn (hS : S.OrdConnected) (r : ℕ) : acceptedWithin P r S ≤ rankOn (columnsUpTo P r) S := by
  classical
  rw [acceptedWithin_eq_card, rankOn_eq_rank_valuesOn hS, Nat.cast_le, ← Fintype.card_subtype]
  refine card_le_rank_of_triangular Subtype.val Subtype.val (fun x => -(size x.1 : ℤ)) (fun ⟨x, low, mem, accepted⟩ => ?_)
    fun x T distinct ne => ?_
  · exact block_ne_zero.2 ⟨mem, ⟨low, mem⟩, by rwa [diagonal_mul, zeta_of_le le_rfl, mul_one]⟩
  · simpa using size_lt (diagonal_mul_zeta_ne_zero (block_ne_zero.1 ne).2.2).2 fun e => distinct (Subtype.ext e.symm)

/-- The coefficients of a product of degree `r + d` are determined by its values in the ball of that radius. -/
theorem rankOn_le_acceptedWithin (hP : HasCubeDegreeLE P d) (hS : S.OrdConnected) (r : ℕ) :
    rankOn (columnsUpTo P r) S ≤ acceptedWithin P (r + d) S := by
  have rows : block S ({T | size T ≤ r} ∩ S) (multiplication P) =
      block ({T | size T ≤ r + d} ∩ S) ({T | size T ≤ r} ∩ S) (multiplication P) := block_congr fun T' T ne =>
    and_congr_left fun column =>
      ⟨fun row => ⟨(multiplication_band hP ne).2.trans (Nat.add_le_add_right column.1 d), row⟩, And.right⟩
  rw [acceptedWithin_eq_card, rankOn_columnsUpTo, Nat.cast_le, rows, multiplication,
    block_mul {x | size x ≤ r + d ∧ x ∈ S ∧ P x ≠ 0} fun T' x T row column ne ne' => ?_]
  · exact (rank_mul_le_right _ _).trans (rank_le_card_of_row_eq_zero _ fun x outside =>
      funext fun T => ite_eq_right fun mem => outside (by simpa using mem.1))
  · obtain ⟨accepted, lower⟩ := diagonal_mul_zeta_ne_zero ne'
    have upper := le_of_moebius_ne_zero ne
    exact ⟨(size_mono upper).trans row.1, hS.out column.2 row.2 ⟨lower, upper⟩, accepted⟩

/-- From degree `n` on, the Hilbert function counts the accepted inputs, so nothing is lost by fixing a bit. -/
theorem loss_eq_zero (hP : HasCubeDegreeLE P d) (hS : S.OrdConnected) {r : ℕ} (high : Fintype.card ι ≤ r) (i : ι) :
    opZ i (rankOn (columnsUpTo P r)) S = 0 := by
  have all (x : ι → Bool) : size x ≤ r := (card_le_univ _).trans high
  have counts {S} (hS : S.OrdConnected) : rankOn (columnsUpTo P r) S = ∑ x, accepts P x * countOne x S :=
    le_antisymm (by simpa [acceptedWithin, Nat.le_add_right_of_le (all _)] using rankOn_le_acceptedWithin hP hS r)
      (by simpa [acceptedWithin, all] using acceptedWithin_le_rankOn (P := P) hS r)
  simp only [opZ_apply, counts hS, counts (hS.inter (ordConnected_half i _)), ← sum_sub_distrib]
  exact sum_eq_zero fun x _ => by by_cases mem : x ∈ S <;> cases e : x i <;> simp [countOne, e, mem]

theorem hasSum_acceptedWithin (q_pos : 0 < q) (q_lt : q < 1) (P : (ι → Bool) → K) (S : Set (ι → Bool)) :
    HasSum (fun r => q ^ r * acceptedWithin P r S) ((∑ x, accepts P x * (countOne x S * q ^ size x)) / (1 - q)) := by
  have tail (k : ℕ) : HasSum (fun r => q ^ r * if k ≤ r then 1 else 0) (q ^ k * (1 - q)⁻¹) := by
    rw [← hasSum_nat_add_iff' k, sum_eq_zero fun r low => by simp [(mem_range.1 low).not_ge], sub_zero]
    exact ((hasSum_geometric_of_lt_one q_pos.le q_lt).mul_left _).congr_fun fun r => by simp [pow_add, mul_comm]
  simp only [acceptedWithin, mul_sum, sum_div]
  exact hasSum_sum fun x _ =>
    (((tail (size x)).mul_left (accepts P x * countOne x S)).congr_fun fun r => by ring).congr_value (by ring)

/-! ## Balls around any point -/

/-- The sum of `F` over a subcube, in which a free variable `i` with the value `a` contributes the factor `e i a`. -/
def weightedSum (e : ι → Bool → ℝ) (F : (ι → Bool) → ℝ) (ρ : Restriction ι) : ℝ :=
  ∑ x, F x * ∏ i, (ρ i).elim (e i (x i)) fun a => if x i = a then 1 else 0

theorem meanOn_eq_weightedSum (F : (ι → Bool) → ℝ) (ρ : Restriction ι) : meanOn F ρ = weightedSum (fun _ _ => 1 / 2) F ρ := by
  have expand (y : ι → Bool) : F (ρ.fill y) = ∑ x, F x * ∏ i, if x i = (ρ i).getD (y i) then 1 else 0 := by
    simp [prod_boole, ← funext_iff (g := fun i => (ρ i).getD (y i))]
    rfl
  simp only [meanOn, expand, Law.ex_sum, Law.ex_const_mul]
  refine sum_congr rfl fun x _ => congrArg _ ?_
  rw [ex_unif_prod fun i a => if x i = (ρ i).getD a then 1 else 0]
  exact prod_congr rfl fun i _ => by cases ρ i <;> cases x i <;> simp [ex_unif_bool]

/-- The Hilbert series is close to the sum of `q ^ dist(x, b)` over the accepted inputs `x`, for any centre `b`. -/
theorem hilbertSeries_bounds (hP : HasCubeDegreeLE P d) (q_pos : 0 < q) (q_lt : q < 1) (ρ : Restriction ι) (b : ι → Bool) :
    weightedSum (fun i a => if a = b i then 1 else q) (accepts P) ρ ∈
      Set.Icc (q ^ d * ((1 - q) * hilbertSeries q P ρ)) ((1 - q) * hilbertSeries q P ρ) := by
  have ranks := hasSum_rankOn q_pos q_lt (translate b P) (translateRestriction b ρ)
  have balls := hasSum_acceptedWithin q_pos q_lt (translate b P) (subcube (translateRestriction b ρ))
  -- Move the centre to the origin, and sum the two bounds for balls against `qʳ`.
  have centred : ∑ x, accepts (translate b P) x * (countOne x (subcube (translateRestriction b ρ)) * q ^ size x) =
      q ^ size (contracted (translateRestriction b ρ)) * weightedSum (fun i a => if a = b i then 1 else q) (accepts P) ρ := by
    rw [weightedSum, mul_sum]
    refine Fintype.sum_equiv (.subRight b) _ _ fun x => ?_
    rw [mul_left_comm (q ^ _), countOne_subcube, pow_size, pow_size, ← prod_mul_distrib, ← prod_mul_distrib]
    refine congrArg _ (prod_congr rfl fun i _ => ?_)
    rcases state : ρ i with _ | _ | _ <;> cases bit : x i <;> cases base : b i <;>
      simp [contracted, translateRestriction, Bool.sub_eq_xor, state, bit, base]
  rw [hilbertSeries_translate] at ranks
  rw [centred, mul_div_assoc] at balls
  have interval := ordConnected_subcube (translateRestriction b ρ)
  have lower := hasSum_le (fun r => mul_le_mul_of_nonneg_left (acceptedWithin_le_rankOn interval r) (by positivity)) balls ranks
  have upper := hasSum_le (fun r => by
    rw [← mul_assoc, ← pow_add, add_comm d]
    exact mul_le_mul_of_nonneg_left (rankOn_le_acceptedWithin (degree_translate hP b) interval r) (by positivity))
    (ranks.mul_left (q ^ d)) ((hasSum_nat_add_iff' d).2 balls)
  replace upper := upper.trans (sub_le_self _ (sum_nonneg fun r _ =>
    mul_nonneg (by positivity) ((Nat.cast_nonneg _).trans_eq (acceptedWithin_eq_card r).symm)))
  rw [mul_left_comm, mul_le_mul_iff_right₀ (by positivity), le_div_iff₀ (sub_pos.2 q_lt)] at upper
  rw [mul_le_mul_iff_right₀ (by positivity), div_le_iff₀ (sub_pos.2 q_lt)] at lower
  constructor <;> linarith

/-! ## A random centre -/

/-- `(1 + q) ^ m` times the mean of `F` on a subcube with `m` free variables. -/
def scaledMean (q : ℝ) : ((ι → Bool) → ℝ) → Restriction ι → ℝ := weightedSum fun _ _ => (1 + q) / 2

theorem scaledMean_mem (hP : HasCubeDegreeLE P d) (q_pos : 0 < q) (q_lt : q < 1) (ρ : Restriction ι) :
    scaledMean q (accepts P) ρ ∈ Set.Icc (q ^ d * ((1 - q) * hilbertSeries q P ρ)) ((1 - q) * hilbertSeries q P ρ) := by
  have mean : scaledMean q (accepts P) ρ =
      (unif (ι → Bool)).ex fun b => weightedSum (fun i a => if a = b i then 1 else q) (accepts P) ρ := by
    simp only [scaledMean, weightedSum, Law.ex_sum, Law.ex_const_mul]
    refine sum_congr rfl fun x _ => congrArg _ ?_
    rw [ex_unif_prod fun i c => (ρ i).elim (if x i = c then 1 else q) fun a => if x i = a then 1 else 0]
    exact prod_congr rfl fun i _ => by cases ρ i <;> cases x i <;> simp [ex_unif_bool, add_comm]
  rw [mean]
  exact ⟨Law.const_le_ex _ fun b => (hilbertSeries_bounds hP q_pos q_lt ρ b).1,
    Law.ex_le_const _ fun b => (hilbertSeries_bounds hP q_pos q_lt ρ b).2⟩

/-- **Lemma 3.2** for a restriction with `m` free variables, multiplied by `(1 + q) ^ m`. -/
theorem surplus_mem (hP : HasCubeDegreeLE P d) (q_pos : 0 < q) (q_lt : q < 1) (ρ : Restriction ι) :
    (1 - q) * hilbertSeries q P ρ - scaledMean q (accepts P) ρ ∈ Set.Icc 0 (d * (1 - q) * scaledMean q 1 ρ) := by
  obtain ⟨upper, lower⟩ := scaledMean_mem hP q_pos q_lt ρ
  have gap : 0 < 1 - q := sub_pos.2 q_lt
  have at_most_one : (1 - q) * hilbertSeries q P ρ ≤ scaledMean q 1 ρ := by
    have one := (scaledMean_mem (d := 0) (.const (1 : K)) q_pos q_lt ρ).1
    rw [pow_zero, one_mul, show accepts (fun _ : ι → Bool => (1 : K)) = 1 from funext fun _ => ite_eq_left one_ne_zero] at one
    refine le_trans (mul_le_mul_of_nonneg_left (Summable.tsum_le_tsum (fun r => ?_) (summable_hilbert q_pos q_lt _)
      (summable_hilbert q_pos q_lt _)) gap.le) one
    gcongr
    refine (Submodule.finrank_mono ?_).trans (Submodule.finrank_map_le (LinearMap.mulLeft K P) _)
    rintro _ ⟨v, low, rfl⟩
    exact ⟨_, ⟨v, low, rfl⟩, funext fun x => by by_cases mem : x ∈ subcube ρ <;> simp [mem]⟩
  have nonneg : 0 ≤ (1 - q) * hilbertSeries q P ρ := mul_nonneg gap.le (tsum_nonneg fun r => by positivity)
  have bernoulli : 1 - q ^ d ≤ d * (1 - q) := by linarith [one_add_mul_sub_le_pow (a := q) (by linarith) d]
  exact ⟨sub_nonneg.2 lower, by linarith [mul_le_mul bernoulli at_most_one nonneg (by positivity)]⟩

theorem pr_ne_zero {α : Type} (μ : Law α) (P : α → K) : μ.pr (P · ≠ 0) = μ.ex (accepts P) :=
  μ.ex_congr fun x => by simp [accepts]

/-- **Lemma 3.2.** -/
theorem surplus_is_small : SurplusIsSmall := by
  intro K _ n d P q q_pos q_lt hP
  have whole (F : (Fin n → Bool) → ℝ) : scaledMean q F (fun _ => none) = (unif _).ex F * (1 + q) ^ n := by
    simp [scaledMean, weightedSum, ex_unif, ← sum_mul, div_pow]
    ring
  have scale : 0 < (1 + q) ^ n := by positivity
  have series : (1 - q) * hilbertSeries q P (fun _ => none) = score q P * (1 + q) ^ n := by
    rw [hilbertSeries, score, show subcube (fun _ : Fin n => none) = Set.univ by simp [subcube], Set.indicator_univ]
    field_simp
  have surplus := surplus_mem hP q_pos q_lt fun _ => none
  rw [whole, whole, series, ← sub_mul, show (unif (Fin n → Bool)).ex 1 = 1 from Law.ex_const _ _, one_mul] at surplus
  rw [pr_ne_zero]
  exact ⟨nonneg_of_mul_nonneg_left surplus.1 scale, le_of_mul_le_mul_right surplus.2 scale⟩

end Forrelation
