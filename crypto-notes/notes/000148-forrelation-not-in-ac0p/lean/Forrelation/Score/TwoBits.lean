import Forrelation.Pairs.GeneratingFunction
import Forrelation.Score.Surplus

/-!
# The loss for a pair controls its effect on the score (Section 4.1)

The *smoothed score* is the expected score after a random restriction, which leaves each variable free with probability
`α (1 + q)`. We show that its second difference in `i` and `j` is the alternating mean, over the base points, of the generating
function of the loss `Zᵢ Zⱼ w`, divided by `α² (1 - q)²`.

Both sides are sums of the Hilbert series over all restrictions, so it is enough to compare the factors of each variable. For
`i` and `j`, the state in which the variable stays free does not depend on the base point and cancels. The two fixed states
exchange their factors 1 and `q`, which leaves `1 - q` times their difference.
-/

noncomputable section
namespace Forrelation
open Finset Function
open Complexity (Restriction)

/-- The parameter `α` of a variable of weight 1. -/
def Params.α (t : Params) : ℝ := Real.exp (t 2 - t 1)

variable {K ι : Type} [Field K] [Fintype ι] [DecidableEq ι] {P : (ι → Bool) → K} {d : ℕ} {α q : ℝ}

/-! ## The smoothed score -/

/-- The factor of a variable that goes from one state to another. A fixed variable stays as it is. -/
def transition (α q : ℝ) : Option Bool → Option Bool → ℝ
  | none, none => α
  | none, some _ => (1 - α * (1 + q)) / 2
  | some a, s => if s = some a then 1 else 0

/-- The expected score after a further random restriction, which the paper writes `(1 - q) ⟨w⟩`. -/
def smoothedScore (α q : ℝ) (P : (ι → Bool) → K) : Restriction ι → ℝ := fun ρ =>
  restrictionSum (fun i => transition α q (ρ i)) fun ρ' => (1 - q) * hilbertSeries q P ρ'

/-- A random restriction preserves the mean on average. -/
theorem restrictionSum_scaledMean (α q : ℝ) (F : (ι → Bool) → ℝ) (ρ : Restriction ι) :
    restrictionSum (fun i => transition α q (ρ i)) (scaledMean q F) = meanOn F ρ := by
  rw [meanOn_eq_weightedSum]
  unfold scaledMean weightedSum
  simp only [restrictionSum_sum, restrictionSum_const_mul]
  refine sum_congr rfl fun x _ => congrArg _ ?_
  rw [restrictionSum_prod fun i s => s.elim ((1 + q) / 2) fun a => if x i = a then 1 else 0]
  exact prod_congr rfl fun i _ => by rcases ρ i with _ | _ | _ <;> cases x i <;> simp [transition] <;> ring

/-- So the smoothed score has a small surplus too. -/
theorem smoothedScore_surplus (hP : HasCubeDegreeLE P d) (q_pos : 0 < q) (q_lt : q < 1) (α_pos : 0 ≤ α) (α_le : α ≤ 1 / 2)
    (ρ : Restriction ι) : smoothedScore α q P ρ - meanOn (accepts P) ρ ∈ Set.Icc 0 (d * (1 - q)) := by
  have nonneg : ∀ s s', 0 ≤ transition α q s s'
    | none, none => α_pos
    | none, some _ => div_nonneg (by linarith [mul_le_of_le_one_right α_pos q_lt.le]) zero_le_two
    | some a, s => by simp only [transition]; positivity
  rw [← restrictionSum_scaledMean α q, smoothedScore, ← restrictionSum_sub]
  refine ⟨restrictionSum_nonneg (fun _ => nonneg _) fun ρ' => (surplus_mem hP q_pos q_lt ρ').1,
    (restrictionSum_mono (fun _ => nonneg _) fun ρ' => (surplus_mem hP q_pos q_lt ρ').2).trans_eq ?_⟩
  rw [restrictionSum_const_mul, restrictionSum_scaledMean]
  simp [meanOn]

/-! ## Three ways of changing the factors -/

/-- Taking the effect of a variable. -/
private theorem difference_restrictionSum (e : ι → Option Bool → Option Bool → ℝ) (H : Restriction ι → ℝ) (i : ι) :
    difference i (fun ρ => restrictionSum (fun k => e k (ρ k)) H) = fun ρ => restrictionSum (fun k =>
      update e i (fun s s' => if s = none then (e i (some false) s' - e i (some true) s') / 2 else 0) k (ρ k)) H := by
  ext ρ
  simp only [difference, apply_update e, apply_update fun k (e : Option Bool → Option Bool → ℝ) => e (ρ k), restrictionSum,
    prod_update_factor]
  split_ifs
  · rw [← sum_sub_distrib, sum_div]
    exact sum_congr rfl fun _ _ => by ring
  · simp

/-- Averaging over the base point. -/
private theorem ex_restrictionSum (f : ι → Bool → ℝ) (e : ι → Bool → Option Bool → ℝ) (H : Restriction ι → ℝ) :
    (unif (ι → Bool)).ex (fun b => (∏ k, f k (b k)) * restrictionSum (fun k => e k (b k)) H) =
      restrictionSum (fun k s => (unif Bool).ex fun a => f k a * e k a s) H := by
  simp only [restrictionSum, mul_sum, ← mul_assoc, ← prod_mul_distrib, Law.ex_sum, Law.ex_mul_const]
  exact sum_congr rfl fun ρ _ => congrArg (· * _) (ex_unif_prod fun k a => f k a * e k a (ρ k))

/-- With the base bit `a`, deletion fixes a variable to `a`, and contraction fixes it to the other value and costs a factor
`q`. -/
private def rebase (q : ℝ) (a : Bool) (e : Option Bool → ℝ) (s : Option Bool) : ℝ :=
  e (s.map (· ^^ a)) * if s.map (· ^^ a) = some true then q else 1

/-- Passing from monomials to points. -/
private theorem hasSum_restrictionSum (q_pos : 0 < q) (q_lt : q < 1) (P : (ι → Bool) → K) (b : ι → Bool)
    (c : ι → Option Bool → ℝ) :
    HasSum (fun r => q ^ r * restrictionSum c fun ρ => rankOn (columnsUpTo (translate b P) r) (subcube ρ))
      (restrictionSum (fun k => rebase q (b k) (c k)) (hilbertSeries q P)) := by
  have involutive : Involutive (translateRestriction b) := fun ρ => funext fun i => by
    cases e : ρ i <;> simp [translateRestriction, e]
  simp only [restrictionSum, mul_sum, mul_left_comm (q ^ _)]
  refine (hasSum_sum fun ρ _ => (hasSum_rankOn q_pos q_lt _ ρ).mul_left _).congr_value
    (Fintype.sum_bijective _ involutive.bijective _ _ fun ρ => ?_).symm
  rw [hilbertSeries_translate, ← mul_assoc, pow_size, ← prod_mul_distrib]
  simp only [contracted, decide_eq_true_eq]
  rfl

/-! ## The second difference -/

/-- The generating function for the restriction `ρ` of `P`, seen from the base point `b`. -/
def scoreProfile (ρ : Restriction ι) (b : ι → Bool) : Profile ι where
  weight _ := 1
  bias i := (ρ i).elim (1 / 2) fun a => if a = b i then 0 else 1
  rate i := (ρ i).elim 1 fun _ => 0

/-- The generating function of the loss for a pair. The terms from `r = n` on would be zero. -/
def lossSeries (P : (ι → Bool) → K) (ρ : Restriction ι) (b : ι → Bool) (i j : ι) (t : Params) : ℝ :=
  ∑ r ∈ range (Fintype.card ι), (scoreProfile ρ b).gen r (opZ i (opZ j (rankOn (columnsUpTo (translate b P) r)))) t

/-- Identity (4.2), summed against `qʳ` and over the random restriction. -/
theorem second_difference_eq (hP : HasCubeDegreeLE P d) {t : Params} (q_lt : t.q < 1) (ρ : Restriction ι) {i j : ι}
    (ne : i ≠ j) : difference i (difference j (smoothedScore t.α t.q P)) ρ =
      (unif (ι → Bool)).ex (fun b => bitSign (b i) * bitSign (b j) * lossSeries P ρ b i j t) / (t.α ^ 2 * (1 - t.q)) := by
  have α_ne : t.α ≠ 0 := (Real.exp_pos _).ne'
  have gap : 1 - t.q ≠ 0 := (sub_pos.2 q_lt).ne'
  let factor (k : ι) (a : Bool) := (scoreProfile ρ fun _ => a).factor t k
  let loss (k : ι) (a : Bool) (s : Option Bool) :=
    if k ∈ ({i, j} : Finset ι) then factor k a none * lossFactor s else factor k a s
  let sign (k : ι) (a : Bool) := if k ∈ ({i, j} : Finset ι) then -bitSign a / (t.α * (1 - t.q)) else 1
  -- For each base point, the loss is a sum of Hilbert series over all restrictions.
  have series (b : ι → Bool) :
      lossSeries P ρ b i j t = restrictionSum (fun k => rebase t.q (b k) (loss k (b k))) (hilbertSeries t.q P) := by
    refine (hasSum_sum_of_ne_finset_zero fun r high => ?_).unique
      ((hasSum_restrictionSum t.q_pos q_lt P b fun k => loss k (b k)).congr_fun fun r => ?_)
    · have zero {S} (hS : Set.OrdConnected S) := loss_eq_zero (degree_translate hP b) hS (not_lt.1 (mem_range.not.1 high)) j
      simp [Profile.gen, restrictionSum, opZ_apply i, zero (ordConnected_subcube _),
        zero ((ordConnected_subcube _).inter (ordConnected_half i _))]
    · rw [Profile.gen, restrictionSum_opZ _ (by simp [opZ_apply]), restrictionSum_opZ _ (rankOn_empty _)]
      congr 2 with k s
      rw [show (scoreProfile ρ b).factor t = fun k => factor k (b k) from rfl]
      by_cases hj : k = j <;> by_cases hi : k = i <;> simp [loss, hi, hj, ne, ne.symm]
  -- Average with signs over the base point, and compare the factors of each variable.
  calc _ = (1 - t.q) * (unif (ι → Bool)).ex fun b => (∏ k, sign k (b k)) * lossSeries P ρ b i j t := by
        simp only [series]
        unfold smoothedScore
        rw [ex_restrictionSum sign fun k a => rebase t.q a (loss k a), ← restrictionSum_const_mul,
          difference_restrictionSum fun _ => transition t.α t.q, difference_restrictionSum]
        refine congrArg (restrictionSum · _) (funext fun k => funext fun s => ?_)
        have free : Real.exp (t 2 - t 1) = t.α := rfl
        by_cases mem : k ∈ ({i, j} : Finset ι)
        · have both {β : Type} (f : ι → β) (v : β) : update (update f j v) i v k = v := by
            rcases (by simpa using mem : k = i ∨ k = j) with rfl | rfl <;> simp [ne.symm]
          simp only [update_of_ne ne, both, ex_unif_bool, sign, loss, rebase, ite_eq_left mem, factor, Profile.factor, Profile.α,
            scoreProfile, Nat.cast_one, one_mul, free]
          cases ρ k <;> rcases s with _ | _ | _ <;> simp [transition, lossFactor] <;> field_simp <;> ring
        · obtain ⟨hi, hj⟩ : k ≠ i ∧ k ≠ j := by simpa using mem
          have := t.q_pos.ne'
          simp only [update_of_ne hi, update_of_ne hj, ex_unif_bool, sign, loss, rebase, ite_eq_right mem, factor]
          rcases state : ρ k with _ | _ | _ <;> rcases s with _ | _ | _ <;>
            simp [transition, Profile.factor, Profile.α, scoreProfile, state, free] <;> field_simp <;> ring
    _ = _ := by
        rw [← Law.ex_const_mul, ← Law.ex_div_const]
        refine Law.ex_congr _ fun b => ?_
        simp only [sign, Fintype.prod_ite_mem, prod_pair ne]
        field_simp

/-- The effect of a pair on the smoothed score is at most its mean absolute loss, divided by `α² (1 - q)`. -/
theorem abs_second_difference_le (hP : HasCubeDegreeLE P d) {t : Params} (q_lt : t.q < 1) (ρ : Restriction ι) (i j : ι) :
    |difference i (difference j (smoothedScore t.α t.q P)) ρ| ≤
      (unif (ι → Bool)).ex (fun b => |lossSeries P ρ b i j t|) / (t.α ^ 2 * (1 - t.q)) := by
  have pos : 0 < t.α ^ 2 * (1 - t.q) := mul_pos (pow_pos (Real.exp_pos _) 2) (sub_pos.2 q_lt)
  rcases eq_or_ne i j with rfl | ne
  · rw [difference_difference_self, abs_zero]
    exact div_nonneg (Law.ex_nonneg _ _ fun _ => abs_nonneg _) pos.le
  · rw [second_difference_eq hP q_lt ρ ne, abs_div, abs_of_pos pos]
    gcongr
    exact (Law.abs_ex_le _ _).trans_eq (Law.ex_congr _ fun b => by simp [abs_mul])

end Forrelation
