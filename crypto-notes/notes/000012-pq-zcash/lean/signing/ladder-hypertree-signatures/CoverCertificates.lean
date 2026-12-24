import ForgeryReduction
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Tactic
open Finset Walk
set_option linter.deprecated false
namespace LadderHypertree

/-- q signatures, each with a walk in β and n digits -/
abbrev Runs (β : Type) (q n : ℕ) := (Fin q → β) × (Fin q → Fin n → Fin 4)
variable {β : Type} [Fintype β] [DecidableEq β]

open Classical in
/-- probability that the runs chosen by sel (any function of all patterns) cover target (b,y) -/
noncomputable def cov {q n : ℕ} (w : ℕ) (sel : Runs β q n → Set (Fin q)) (b : β) (y : Fin n → Fin 4) : ℝ :=
  ((univ.filter fun s : Runs β q n =>
      ∀ k ≤ n, ∃ i ∈ sel s, s.1 i = b ∧ Match y w k (s.2 i)).card : ℝ) / Fintype.card (Runs β q n)

/-- steering: releasing a chosen subset of the runs covers no more than releasing all -/
theorem steer {q n : ℕ} (w) (sel : Runs β q n → Set (Fin q)) (b y) :
    cov w sel b y ≤ cov w (fun _ : Runs β q n => Set.univ) b y := by
  classical
  unfold cov
  refine div_le_div_of_nonneg_right (Nat.cast_le.2 (card_le_card fun s hs => ?_)) (by positivity)
  simp only [mem_filter, mem_univ, true_and] at hs ⊢
  intro k hk; obtain ⟨i, _, h⟩ := hs k hk; exact ⟨i, trivial, h⟩

lemma binom_le (M q r : ℕ) (hM : 0 < M) (hr : r ≤ q) :
    (q.choose r : ℝ) * ((M - 1 : ℕ) : ℝ) ^ (q - r) / (M:ℝ) ^ q
      ≤ ((q:ℝ) / M) ^ r / r.factorial * Real.exp (-(((q:ℝ) - r) / M)) := by
  have hM' : (0:ℝ) < M := by exact_mod_cast hM
  have h1 : (q.choose r : ℝ) ≤ (q:ℝ) ^ r / r.factorial := Nat.choose_le_pow_div r q
  have h2 : (((M - 1 : ℕ) : ℝ) / M) ^ (q - r) ≤ Real.exp (-(((q:ℝ) - r) / M)) := by
    have : ((M - 1 : ℕ) : ℝ) / M ≤ Real.exp (-(1 / M)) := by
      have := Real.add_one_le_exp (-(1 / (M:ℝ)))
      rw [Nat.cast_sub hM, sub_div, div_self hM'.ne']; push_cast; linarith
    refine (pow_le_pow_left₀ (by positivity) this _).trans_eq ?_
    rw [← Real.exp_nat_mul, Nat.cast_sub hr]; congr 1; ring
  have e : (M:ℝ) ^ q = M ^ r * M ^ (q - r) := by rw [← pow_add]; congr 1; omega
  calc _ = (q.choose r : ℝ) / M ^ r * (((M - 1 : ℕ) : ℝ) / M) ^ (q - r) := by
        rw [e, div_pow]; field_simp
    _ ≤ ((q:ℝ) ^ r / r.factorial) / M ^ r * Real.exp (-(((q:ℝ) - r) / M)) := by gcongr
    _ = _ := by rw [div_pow]; field_simp

lemma tail_le (c : ℝ) (hc : 0 ≤ c) (R : ℕ) (hR : 2 * c ≤ R) (m : ℕ) :
    ∑ r ∈ Ico R (R + m), c ^ r / r.factorial + 2 * (c ^ (R+m) / (R+m).factorial)
      ≤ 2 * (c ^ R / R.factorial) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [← add_assoc, sum_Ico_succ_top (by omega)]
    have : 2 * (c ^ (R+m+1) / (R+m+1).factorial) ≤ c ^ (R+m) / (R+m).factorial := by
      rw [Nat.factorial_succ, pow_succ]; push_cast
      have h : 2 * c / ((R:ℝ) + m + 1) ≤ 1 := by
        rw [div_le_one (by positivity)]; have : (0:ℝ) ≤ m := by positivity
        linarith
      calc _ = c ^ (R+m) / (R+m).factorial * (2 * c / ((R:ℝ) + m + 1)) := by field_simp
        _ ≤ c ^ (R+m) / (R+m).factorial * 1 := by gcongr
        _ = _ := mul_one _
    linarith

def PQ (w n r : ℕ) : ℚ := r * ((4:ℚ)⁻¹ ^ w * (4⁻¹ + (1 - 4⁻¹) * (r - 1) * 4⁻¹ ^ w) ^ (n - w))
/-- c = q/M, e ≤ (q-R)/M; 1/exp e is bounded by 200 Taylor terms -/
def totQ (c e : ℚ) (w n R : ℕ) : ℚ :=
  (∑ r ∈ range R, c ^ r / r.factorial * min 1 (PQ w n r)) / (∑ i ∈ range 200, e ^ i / i.factorial)
    + 2 * (c ^ R / R.factorial)

/-- for every M ≥ 2^16 and q = c M -/
theorem certify (c : ℚ) (w n R lam : ℕ) (hw : 1 ≤ w) (hn : w ≤ n) (hR : 2 * c ≤ R)
    (he : (R:ℚ) / 2 ^ 16 ≤ c) (hc : totQ c (c - R / 2 ^ 16) w n R * 2 ^ lam ≤ 1)
    (M q : ℕ) (hβ : Fintype.card β = M) (hM : 2 ^ 16 ≤ M) (hq : (q:ℚ) = c * M) (sel : Runs β q n → Set (Fin q)) (b y) :
    cov w sel b y ≤ 1 / 2 ^ lam := by
  refine (steer w sel b y).trans ?_
  have h := cover_bound_instances (ι := Fin q) (n := n) w id rfl monotone_id n le_rfl b y
  have hM0 : 0 < M := by omega
  have hM' : (2:ℝ) ^ 16 ≤ M := by exact_mod_cast hM
  have hMp : (0:ℝ) < M := by exact_mod_cast hM0
  have hq' : (q:ℝ) = c * M := by exact_mod_cast hq
  have hcq : (q:ℝ) / M = c := by rw [hq']; field_simp
  have c0 : (0:ℝ) ≤ c := by rw [← hcq]; positivity
  have he' : (R:ℝ) / 2 ^ 16 ≤ c := by
    have := (Rat.cast_le (K := ℝ)).2 he
    push_cast at this; exact this
  have hR' : 2 * (c:ℝ) ≤ R := by exact_mod_cast hR
  have hRq : R ≤ q := by
    have : (R:ℝ) ≤ q := by
      rw [div_le_iff₀ (by positivity)] at he'
      rw [hq']; exact he'.trans (by gcongr)
    exact_mod_cast this
  have hc' : ((totQ c (c - R / 2 ^ 16) w n R : ℚ) : ℝ) * 2 ^ lam ≤ 1 := by exact_mod_cast hc
  unfold cov
  refine le_trans (by convert h using 5 <;> simp) ?_
  simp only [Fintype.card_fin, hβ]
  rw [le_div_iff₀ (by positivity)]
  refine le_trans (mul_le_mul_of_nonneg_right ?_ (by positivity)) hc'
  unfold totQ
  push_cast
  rw [← sum_range_add_sum_Ico _ (show R ≤ q + 1 by omega)]
  set e : ℝ := c - R / 2 ^ 16 with hedef
  have e0 : 0 ≤ e := sub_nonneg.2 he'
  have hS := Real.sum_le_exp_of_nonneg e0 200
  have hS0 : 0 < ∑ i ∈ range 200, e ^ i / (i.factorial : ℝ) := by
    rw [sum_range_succ']
    have : 0 ≤ ∑ i ∈ range 199, e ^ (i+1) / ((i+1).factorial : ℝ) :=
      sum_nonneg fun _ _ => by positivity
    simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one]; linarith
  refine add_le_add ?_ ?_
  · rw [sum_div]
    refine sum_le_sum fun r hr => ?_
    have hr := mem_range.1 hr
    have eP : bnd (4:ℝ)⁻¹ w id n r = (PQ w n r : ℝ) := by
      rw [bnd_all w _ r hw hn]; unfold PQ; push_cast; rfl
    have P0 : (0:ℝ) ≤ min 1 (PQ w n r : ℝ) := by
      refine le_min zero_le_one ?_
      unfold PQ; push_cast
      rcases Nat.eq_zero_or_pos r with rfl | h0
      · simp
      · have : (0:ℝ) ≤ (r:ℝ) - 1 := by rw [sub_nonneg]; exact_mod_cast h0
        have : (0:ℝ) ≤ 1 - 4⁻¹ := by norm_num
        positivity
    rw [eP, mul_div_right_comm _ (min _ _)]
    refine mul_le_mul_of_nonneg_right ((binom_le M q r hM0 (by omega)).trans ?_) P0
    rw [hcq, div_eq_mul_inv _ (Finset.sum _ _), Real.exp_neg]
    refine mul_le_mul_of_nonneg_left (inv_anti₀ hS0 (hS.trans (Real.exp_le_exp.2 ?_))) (by positivity)
    rw [sub_div, hcq]
    have : (r:ℝ) / M ≤ R / 2 ^ 16 := by gcongr
    linarith
  · have t := tail_le c c0 R hR' (q + 1 - R)
    rw [show R + (q + 1 - R) = q + 1 by omega] at t
    refine le_trans (le_trans (sum_le_sum fun r hr => ?_) (le_add_of_nonneg_right (by positivity))) t
    have hr := (mem_Ico.1 hr).2
    refine (mul_le_of_le_one_right (by positivity) (min_le_left _ _)).trans
      ((binom_le M q r hM0 (by omega)).trans ?_)
    rw [hcq]
    refine mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.2 (neg_nonpos.2 ?_))
    have : (r:ℝ) ≤ q := by exact_mod_cast (by omega : r ≤ q)
    exact div_nonneg (sub_nonneg.2 this) hMp.le

/-- cover probability ≤ 2^-lam before the zero bits, for c signatures per walk, M ≥ 2^16 walks and any steering -/
def Holds (c : ℚ) (w n lam : ℕ) : Prop :=
  ∀ (β : Type) [Fintype β] [DecidableEq β] (M q : ℕ), Fintype.card β = M → 2 ^ 16 ≤ M → (q:ℚ) = c * M →
    ∀ (sel : Runs β q n → Set (Fin q)) b y, cov w sel b y ≤ 1 / 2 ^ lam

theorem h_16_4_75 : Holds 16 4 75 122 := fun _ _ _ =>
  certify _ _ _ 200 _ (by decide) (by decide) (by norm_num) (by norm_num) (by decide +kernel)
theorem h_32_4_75 : Holds 32 4 75 103 := fun _ _ _ =>
  certify _ _ _ 200 _ (by decide) (by decide) (by norm_num) (by norm_num) (by decide +kernel)
theorem h_16_4_74 : Holds 16 4 74 120 := fun _ _ _ =>
  certify _ _ _ 200 _ (by decide) (by decide) (by norm_num) (by norm_num) (by decide +kernel)
theorem h_16_4_92 : Holds 16 4 92 148 := fun _ _ _ =>
  certify _ _ _ 200 _ (by decide) (by decide) (by norm_num) (by norm_num) (by decide +kernel)
theorem h_8_4_66 : Holds 8 4 66 118 := fun _ _ _ =>
  certify _ _ _ 200 _ (by decide) (by decide) (by norm_num) (by norm_num) (by decide +kernel)
theorem h_32_4_86 : Holds 32 4 86 118 := fun _ _ _ =>
  certify _ _ _ 200 _ (by decide) (by decide) (by norm_num) (by norm_num) (by decide +kernel)
theorem h_1_3_89 : Holds 1 3 89 150 := fun _ _ _ =>
  certify _ _ _ 200 _ (by decide) (by decide) (by norm_num) (by norm_num) (by decide +kernel)

#print axioms certify
#print axioms h_16_4_75
end LadderHypertree
