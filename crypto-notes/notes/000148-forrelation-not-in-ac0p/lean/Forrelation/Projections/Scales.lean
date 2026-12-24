import Forrelation.Projections.Cutting
import Forrelation.Projections.Effects

/-!
# Comparing q with q² (Lemma 11.7)

Let `ψ` be the expected score after a random restriction. Squaring `q` is the same as giving every variable weight 2. So we
give each variable the weight 1 or 2 at random. Fixing the variables of weight 2 leads to `ψ(q)`, and fixing those of weight
1 leads to `ψ(q²)`. Either way we fix them by cutting the matrix, which changes the score by `1 - q` times a signed sum of
`O(d log d)` generating functions of graded pieces.

For the effect of a pair, we let the pair have the weight that is not being fixed. So we sum over the sets `F` of surviving
variables that contain the pair, and do not divide by their number.
-/

noncomputable section
namespace Forrelation.Projections
open Finset Function
open Complexity (Restriction)

variable {K ι κ : Type} [Field K] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  {g g' : ι → ℕ} {α α' : ι → ℝ} {q : ℝ} {s F : Finset ι}

/-- If nothing is lost by fixing a variable, then it does not matter how often it is free. -/
theorem effect_congr_of_no_loss {h : (ι → Bool) → Quantity ι} (no_loss : ∀ i, α i ≠ α' i → ∀ b S, opZ i (h b) S = 0) :
    effect g α q h s = effect g α' q h s := by
  suffices ∀ C : Finset ι, effect g α q h s = effect g (fun i => if i ∈ C then α' i else α i) q h s by simpa using this univ
  intro C
  induction C using Finset.induction_on with
  | empty => rfl
  | insert i C new ih =>
    rw [ih]
    by_cases same : α i = α' i
    · exact congrArg (effect g · q h s) (funext fun l => by by_cases e : l = i <;> simp [e, same])
    -- Both sides can be summed over the states in which `i` is free.
    let c := update (factors g (fun i => if i ∈ C then α' i else α i) q s) i 1
    have freed (β : ι → ℝ) (agree : ∀ l ≠ i, β l = if l ∈ C then α' l else α l) :
        effect g β q h s = restrictionSum c fun ρ =>
        if ρ i = none then ∑ state, factors g β q s i state * Cube.coeff (h · (subcube (update ρ i state))) s else 0 := by
      rw [restrictionSum_of_free c i _ fun ρ => Cube.coeff (h · (subcube ρ)) s, show update c i _ = factors g β q s from
        update_eq_iff.2 ⟨rfl, fun l ne => funext fun state => by simp [c, ne, factors, agree l ne]⟩]
      simp [c, effect]
    rw [freed _ fun _ _ => rfl, freed _ (by simp +contextual)]
    refine congrArg _ (funext fun ρ => ite_congr rfl (fun free => ?_) fun _ => rfl)
    have additive (b : ι → Bool) : h b (subcube (update ρ i none)) =
        h b (subcube (update ρ i (some false))) + h b (subcube (update ρ i (some true))) := by
      rw [← subcube_inter_half_of_free free, ← subcube_inter_half_of_free free, ← free, update_eq_self]
      linarith [(opZ_apply ..).symm.trans (no_loss i same b (subcube ρ))]
    simp only [sum_states, additive, Cube.coeff_add, factors]
    split_ifs <;> ring

/-- A state has weight 0 if one of its free variables is in `s` or has `α = 0`. -/
theorem prod_factors_eq_zero {ρ : Restriction ι} (h : ¬ ∀ i, ρ i = none → i ∉ s ∧ α i ≠ 0) :
    ∏ i, factors g α q s i (ρ i) = 0 := by
  push Not at h
  obtain ⟨i, free, zero⟩ := h
  exact prod_eq_zero (mem_univ i) (by simpa [free, factors] using zero)

variable (P : (ι → Bool) → Matrix κ κ K) (d : ℕ)

/-- The effect of `s` on the expected score of `P`. -/
def scoreEffect (g : ι → ℕ) (α : ι → ℝ) (q : ℝ) : Finset ι → ℝ := effect g α q fun b => pieceSeries g 0 q (multiplier P b)

/-- The same, if all weights are 1 and only the variables in `F` can be free. -/
def scoreEffectWithin (F : Finset ι) (a q : ℝ) : Finset ι → ℝ :=
  scoreEffect P (fun _ => 1) (fun i => if i ∈ F then alpha a else 0) q

/-- The effect of `s` on the signed sum of graded pieces that arises from fixing the variables outside `F`. -/
def cutEffect (g : ι → ℕ) (F : Finset ι) (t : Params) (s : Finset ι) : ℝ :=
  ∑ k ∈ range (steps d), ∑ m ∈ range (4 * d),
    (effect g (alphas g t) t.q (fun b => pieceSeries g (m + 1) t.q (stage P F d k b)) s -
      effect g (alphas g t) t.q (fun b => pieceSeries g (m + 1) t.q (stage P F d (k + 1) b * stage P F d k b)) s)

/-- The weight `γ` on `F`, and the other weight elsewhere. -/
def weights (γ : ℕ) (F : Finset ι) (i : ι) : ℕ := if i ∈ F then γ else 3 - γ

/-- The effect of `s` on the paper's `ψ(α, q)` for `α = alpha a / 2`, times the number of sets `F` in the sum. -/
def ψ (a q : ℝ) (s : Finset ι) : ℝ := ∑ F with s ⊆ F, scoreEffectWithin P F a q s

/-- The effect of `s` on the paper's `J`, on the same scale. -/
def J (t : Params) (s : Finset ι) : ℝ :=
  ∑ F with s ⊆ F, cutEffect P d (weights 2 F) F t s - ∑ F with s ⊆ F, cutEffect P d (weights 1 F) F t s

theorem continuous_ψ (a : ℝ) (s : Finset ι) : Continuous fun v => ψ P a (Real.exp v) s := by
  refine continuous_finsetSum _ fun F _ => continuous_restrictionSum (fun i state => ?_) fun ρ => ?_
  · rcases state with _ | _ | _ <;> simp only [factors, pow_one, div_eq_mul_inv, ← Real.exp_neg] <;> split_ifs <;> fun_prop
  · simp only [pieceSeries, Cube.coeff_sum, Cube.coeff_const_mul]
    fun_prop

theorem weights_eq {γ : ℕ} (hγ : γ = 1 ∨ γ = 2) (F : Finset ι) (i : ι) : weights γ F i = 1 ∨ weights γ F i = 2 := by
  unfold weights
  split_ifs <;> omega

theorem weights_le {γ : ℕ} (hγ : γ = 1 ∨ γ = 2) (F : Finset ι) (i : ι) : weights γ F i ≤ 2 := by
  have := weights_eq hγ F i
  omega

theorem LevelTwoLE.supersets [NeZero d] {e : Finset ι → Params → Finset ι → ℝ} {B : ℝ} (h : ∀ F, LevelTwoLE d F (e F) B) :
    LevelTwoLE d univ (fun t s => ∑ F with s ⊆ F, e F t s) (2 ^ Fintype.card ι * B) :=
  (AverageLE.sum univ fun F _ => h F).mono
    (fun _ _ => (sum_le_sum fun _ _ => abs_sum_le_sum_abs _ _).trans_eq (sum_comm' (by simp [and_comm]))) (by simp)

namespace LowDegreeProjection
variable {P d} (hP : LowDegreeProjection P d) {γ : ℕ}
include hP

theorem triangular (b : ι → Bool) : Triangular (multiplier P b) := fun _ _ ne => (multiplier_band hP.low ne).1

/-! ## The score at `q = 1`, and under a change of the weights -/

/-- At `q = 1` the expected score is the mean rank of `P`, so its effects are the Fourier coefficients of the rank. -/
theorem scoreEffect_one (hg : ∀ i, g i ≤ 2) : scoreEffect P g α 1 s = Cube.coeff (fun x => ((P x).rank : ℝ)) s := by
  have translated (f : (ι → Bool) → ℝ) (x : ι → Bool) :
      Cube.coeff (fun b => f (x - b)) s = Cube.coeff f s * Cube.chi s x := by
    rw [Cube.coeff, ← ex_unif_comp (law_bijective (Equiv.subLeft x).bijective), Cube.coeff, ← Law.ex_mul_const]
    refine Law.ex_congr _ fun b => ?_
    simp only [Equiv.subLeft_apply, sub_sub_cancel, Cube.chi, Pi.sub_apply, Bool.sub_eq_xor, bitSign_xor, prod_mul_distrib]
    ring
  have signed (ρ : Restriction ι) : ∑ x, countOne x (subcube ρ) * Cube.chi s x =
      ∏ i, ∑ a : Bool, (if ρ i ≠ some (!a) then 1 else 0) * if i ∈ s then bitSign a else 1 := by
    rw [prod_univ_sum, Fintype.piFinset_univ]
    exact sum_congr rfl fun x _ => by rw [prod_mul_distrib, prod_boole]; simp [countOne, mem_subcube, Cube.chi]
  simp only [scoreEffect, effect,
    score_one (ordConnected_subcube _) (hP.triangular _) (multiplier_idempotent hP.idempotent _) hg,
    rankOn_multiplier (ordConnected_subcube _), Cube.coeff_sum, Cube.coeff_const_mul, translated fun x => ((P x).rank : ℝ),
    mul_left_comm (countOne _ _), ← mul_sum, signed]
  rw [restrictionSum_const_mul,
    restrictionSum_prod fun i state => ∑ a : Bool, (if state ≠ some (!a) then 1 else 0) * if i ∈ s then bitSign a else 1,
    prod_eq_one fun i _ => ?_, mul_one]
  by_cases mem : i ∈ s <;> simp [factors, mem, -sum_boole]
  ring

/-- Multiplying the weights by `γ` raises `q` to the power `γ`. A variable that is never free may have any weight. -/
theorem scoreEffect_dilate (hg : ∀ i, g i ≤ 2) (hg' : ∀ i, g' i ≤ 2) (pos : 0 < γ) (hq : q ≠ 0)
    (same : ∀ i ∉ s, α' i = α i) (dilated : ∀ i ∉ s, α i ≠ 0 → g' i = γ * g i) :
    scoreEffect P g' α' q s = scoreEffect P g α (q ^ γ) s := by
  refine sum_congr rfl fun ρ _ => ?_
  by_cases possible : ∀ i, ρ i = none → i ∉ s ∧ α i ≠ 0
  swap
  · rw [prod_factors_eq_zero possible, prod_factors_eq_zero (by grind), zero_mul, zero_mul]
  have idempotent := multiplier_idempotent hP.idempotent
  simp only [score_dilate (hP.triangular _) (idempotent _) hg' pos
      (fun i free => dilated i (possible i free).1 (possible i free).2) q,
    score_dilate (hP.triangular _) (idempotent _) hg one_pos (ρ := ρ) (fun i _ => (one_mul (g i)).symm) (q ^ γ)]
  simp only [Cube.coeff_const_mul, ← mul_assoc, pow_one, degree, ← prod_pow_eq_pow_sum, prod_filter, ← prod_mul_distrib]
  refine congrArg (· * _) (prod_congr rfl fun i _ => ?_)
  by_cases mem : i ∈ s <;> rcases state : ρ i with _ | _ | _ <;> simp [factors, contracted, state, mem, same i, sub_mul, hq]
  exact or_iff_not_imp_right.2 fun ne => by rw [dilated i mem ne, pow_mul]

/-! ## Fixing the variables outside `F` -/

theorem admissible_single (hg : ∀ i, g i ≤ 2) (k : ℕ) : Admissible g (4 * d) F (stage P F d k) :=
  (hP.admissible_stage hg).mono (by omega)

theorem admissible_product (hg : ∀ i, g i ≤ 2) (k : ℕ) :
    Admissible g (4 * d) F fun b => stage P F d (k + 1) b * stage P F d k b :=
  ((hP.admissible_stage hg).mul (hP.admissible_stage hg)).mono (by omega)

/-- Lemma 11.6, added up over the steps. -/
theorem scoreEffect_sub (hg : ∀ i, g i ≤ 2) (t : Params) :
    scoreEffect P g (alphas g t) t.q s - effect g (alphas g t) t.q (fun b => pieceSeries g 0 t.q (stage P F d 0 b)) s =
      (1 - t.q) * cutEffect P d g F t s := by
  simp only [scoreEffect, cutEffect, effect, ← restrictionSum_sub, ← restrictionSum_sum, ← restrictionSum_const_mul,
    ← Cube.coeff_sub, ← Cube.coeff_sum, ← Cube.coeff_const_mul]
  refine congrArg _ (funext fun ρ => congrArg (Cube.coeff · s) (funext fun b => ?_))
  rw [← stage_last (F := F) (d := d), ← sum_range_sub fun k => pieceSeries g 0 t.q (stage P F d k b) (subcube ρ), mul_sum]
  exact sum_congr rfl fun k mem => score_sub_score (ordConnected_subcube ρ) hg hP.triangular_stage hP.triangular_stage
    hP.stage_idempotent hP.stage_idempotent (hP.erased_square (mem_range.1 mem)) ((hP.admissible_single hg k).band b)
    ((hP.admissible_product hg k).band b) t.q

/-- **Lemma 11.7(b).** After all the cuts, the variables outside `F` are as good as fixed, and the others all have weight
`γ`. -/
theorem effect_stage_zero (hγ : γ = 1 ∨ γ = 2) (t : Params) :
    effect (weights γ F) (alphas (weights γ F) t) t.q (fun b => pieceSeries (weights γ F) 0 t.q (stage P F d 0 b)) s =
      scoreEffectWithin P F (t 2 - γ * t 1) (t.q ^ γ) s := by
  rw [effect_congr_of_no_loss (α' := fun i => if i ∈ F then alpha (t 2 - γ * t 1) else 0) fun i differ b S => ?_,
    scoreEffectWithin, ← hP.scoreEffect_dilate (fun _ => one_le_two) (weights_le hγ F) (by omega) t.q_pos.ne'
      (fun _ _ => rfl) (by simp +contextual [weights])]
  · refine sum_congr rfl fun ρ _ => ?_
    by_cases fixed : ∀ i ∉ F, ρ i ≠ none
    · simp only [pieceSeries, piece, rankOn, minor_part, minor_stage fixed]
    · rw [prod_factors_eq_zero (by grind), zero_mul, zero_mul]
  · have hi : i ∉ F := fun mem => differ (by simp [alphas, weights, mem])
    simp only [opZ_apply, pieceSeries, piece, ← sum_sub_distrib, hP.rankOn_stage_zero hi S]
    exact sum_eq_zero fun r _ => by ring

/-! ## The function `ψ` -/

/-- **Lemma 11.7(a).** -/
theorem ψ_one (a : ℝ) (two : #s = 2) : ψ P a 1 s = 2 ^ Fintype.card ι / 4 * Cube.coeff (fun x => ((P x).rank : ℝ)) s := by
  have supersets : #{F | s ⊆ F} = #sᶜ.powerset :=
    card_equiv (Involutive.toPerm compl compl_compl) fun F => by simp [Involutive.toPerm]
  simp only [ψ, scoreEffectWithin, hP.scoreEffect_one fun _ => one_le_two, sum_const, supersets, card_powerset,
    ← card_compl_add_card s, two, nsmul_eq_mul]
  push_cast
  ring

/-- **Lemma 11.7(c)**, which is (8.1). Before any variables are fixed, the two ways of drawing the weights give the same
score. -/
theorem ψ_sub_ψ (t : Params) (s : Finset ι) :
    ψ P (t 2 - t 1) t.q s - ψ P (t 2 - 2 * t 1) (t.q ^ 2) s = (1 - t.q) * J P d t s := by
  have fixing {γ : ℕ} (hγ : γ = 1 ∨ γ = 2) :
      ∑ F with s ⊆ F, scoreEffect P (weights γ F) (alphas (weights γ F) t) t.q s - ψ P (t 2 - γ * t 1) (t.q ^ γ) s =
        (1 - t.q) * ∑ F with s ⊆ F, cutEffect P d (weights γ F) F t s := by
    simp only [ψ, ← sum_sub_distrib, ← hP.effect_stage_zero hγ, hP.scoreEffect_sub (weights_le hγ _), mul_sum]
  have symmetric : ∑ F with s ⊆ F, scoreEffect P (weights 1 F) (alphas (weights 1 F) t) t.q s =
      ∑ F with s ⊆ F, scoreEffect P (weights 2 F) (alphas (weights 2 F) t) t.q s := by
    have involutive (F : Finset ι) (mem : F ∈ ({F | s ⊆ F} : Finset _)) : (Fᶜ ∪ s)ᶜ ∪ s = F :=
      Finset.ext fun i => by have := @(mem_filter.1 mem).2 i; simp only [mem_union, mem_compl]; tauto
    refine sum_nbij' (·ᶜ ∪ s) (·ᶜ ∪ s) (by simp) (by simp) involutive involutive fun F _ => ?_
    have same (i : ι) (hi : i ∉ s) : weights 1 F i = weights 2 (Fᶜ ∪ s) i := by
      by_cases mem : i ∈ F <;> simp [weights, hi, mem]
    simpa only [pow_one] using hP.scoreEffect_dilate (α := alphas (weights 2 (Fᶜ ∪ s)) t) (α' := alphas (weights 1 F) t)
      (weights_le (.inr rfl) (Fᶜ ∪ s)) (weights_le (.inl rfl) F) one_pos t.q_pos.ne'
      (fun i hi => by rw [alphas, alphas, same i hi]) fun i hi _ => by rw [same i hi, one_mul]
  have first := fixing (.inl rfl)
  have second := fixing (.inr rfl)
  simp only [Nat.cast_one, Nat.cast_ofNat, one_mul, pow_one] at first second
  rw [J]
  linarith

variable [NeZero d] [Infinite K]

/-- `ψ` is the generating function of one graded piece. -/
theorem levelTwoLE_ψ : LevelTwoLE d univ (fun t => ψ P (t 2 - t 1) t.q) (2 ^ Fintype.card ι * (Fintype.card κ * Ξ₀ d)) :=
  LevelTwoLE.supersets d fun F => by
    simpa only [LevelTwoLE, hP.effect_stage_zero (.inl rfl), Nat.cast_one, one_mul, pow_one] using
      (hP.admissible_single (F := F) (weights_le (.inl rfl) F) 0).levelTwoLE (weights_eq (.inl rfl) F) 0

/-- `J` is a signed sum of `O(d log d)` of them. -/
theorem levelTwoLE_J : LevelTwoLE d univ (J P d) (2 ^ Fintype.card ι * (16 * d * steps d * (Fintype.card κ * Ξ₀ d))) := by
  have cuts {γ : ℕ} (hγ : γ = 1 ∨ γ = 2) (F : Finset ι) : LevelTwoLE d F (cutEffect P d (weights γ F) F) _ :=
    LevelTwoLE.sum fun k => LevelTwoLE.sum fun m =>
      ((hP.admissible_single (weights_le hγ F) k).levelTwoLE (weights_eq hγ F) (m + 1)).sub
        ((hP.admissible_product (weights_le hγ F) k).levelTwoLE (weights_eq hγ F) (m + 1))
  exact AverageLE.mono ((LevelTwoLE.supersets d (cuts (.inr rfl))).sub (LevelTwoLE.supersets d (cuts (.inl rfl))))
    (fun _ _ => le_rfl) (le_of_eq (by push_cast; ring))

end LowDegreeProjection
end Forrelation.Projections
