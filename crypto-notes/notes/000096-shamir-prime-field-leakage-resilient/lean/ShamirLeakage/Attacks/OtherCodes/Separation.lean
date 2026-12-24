import Shared.Probability.Fourier.CharacterSums
import ShamirLeakage.Attacks.OtherCodes.Forms

/-!
# Half circles separate two opposite secrets (Theorem A.1, Step 2)

Cut the circle into 100 arcs, and call the arc of a field element its rough position. The rough positions of the hidden
values determine that of a share, give or take three arcs. Because the signs alternate, no change in those positions
can imitate a half turn of the secret, so a randomly placed half circle separates the two shares with constant
probability. There are few enough rough positions for a union bound.

The half circles begin at one of the 100 marks, where the paper begins them at a field element.
-/

namespace ShamirLeakage.OtherCodes

open Finset Real ComplexConjugate ZMod

variable {n r : ℕ}

/-! ## The circle of 100 arcs -/

/-- The arc lies well inside the first half of the circle. -/
abbrev WellInside (u : ZMod 100) : Prop := 3 ≤ u.val ∧ u.val < 49

/-- The two arcs lie well inside opposite halves of the circle. -/
abbrev Separated (u v : ZMod 100) : Prop := WellInside u ∧ WellInside (v + 50) ∨ WellInside (u + 50) ∧ WellInside v

/-- Small errors leave separated arcs in opposite halves. -/
theorem Separated.halves_differ {u v : ZMod 100} (h : Separated u v) {ε ε' : ℤ} (hε : ε ∈ Icc (-3) 1)
    (hε' : ε' ∈ Icc (-3) 1) : decide ((u + ε).val < 50) ≠ decide ((v + ε').val < 50) := by
  have stable : ∀ u : ZMod 100, ∀ ε ∈ Icc (-3 : ℤ) 1,
      (WellInside u → (u + ε).val < 50) ∧ (WellInside (u + 50) → ¬(u + ε).val < 50) := by decide +kernel
  rw [Ne, decide_eq_decide]
  obtain ⟨hu, hv⟩ | ⟨hu, hv⟩ := h
  · exact fun same => (stable v ε' hε').2 hv (same.1 ((stable u ε hε).1 hu))
  · exact fun same => (stable u ε hε).2 hu (same.2 ((stable v ε' hε').1 hv))

/-- The further apart two arcs are, as measured by the cosine, the more rotations separate them. -/
theorem le_pr_separated (u v : ZMod 100) :
    1 / 6 - (stdAddChar (v - u)).re / 4 ≤ (unif (ZMod 100)).pr fun w => Separated (u + w) (v + w) := by
  have count : ∀ Δ : ZMod 100, 2 * |Δ.valMinAbs| ≤ #{w | Separated w (Δ + w)} + 8 := by decide +kernel
  have cosine (m : ℤ) : 1 - 8 / 100 * |(m : ℝ)| ≤ (stdAddChar (m : ZMod 100)).re := by
    have lipschitz := (le_abs_self _).trans (abs_cos_sub_cos_le 0 (π / 50 * m))
    rw [cos_zero, zero_sub, abs_neg, abs_mul, abs_of_pos (by positivity), ← Complex.exp_ofReal_mul_I_re] at lipschitz
    rw [stdAddChar_coe, show 2 * π * Complex.I * m / (100 : ℕ) = (π / 50 * m : ℝ) * Complex.I by push_cast; ring]
    nlinarith [pi_le_four, abs_nonneg (m : ℝ)]
  have shift := pr_unif_comp (law_add_left u) fun w => Separated w (v - u + w)
  simp only [← add_assoc, sub_add_cancel] at shift
  have far := cosine (v - u).valMinAbs
  have many : 2 * |((v - u).valMinAbs : ℝ)| ≤ #{w | Separated w (v - u + w)} + 8 := by exact_mod_cast count (v - u)
  rw [coe_valMinAbs] at far
  rw [shift, pr_unif, ZMod.card]
  push_cast
  linarith

/-- Because the signs alternate, the mean of the character of an alternating sum is a fourth power. -/
theorem ex_cos_alternating_nonneg [NeZero r] (y : Fin r → ZMod 100) :
    0 ≤ (unif (Fin 4 → Fin r)).ex fun a => (stdAddChar (alternating a y)).re := by
  let χ (j : Fin r) := stdAddChar (y j)
  have fourth : ∑ a, stdAddChar (alternating a y) = (Complex.normSq (∑ j, χ j) ^ 2 : ℝ) :=
    calc _ = ∏ k, ∑ j, ![χ j, conj (χ j), χ j, conj (χ j)] k := by
          rw [Fintype.prod_sum]
          simp [Fin.prod_univ_four, alternating, χ, AddChar.map_sub_eq_mul_conj, AddChar.map_add_eq_mul]
      _ = _ := by simp [Fin.prod_univ_four, ← Complex.mul_conj, sq, mul_assoc]
  rw [ex_unif, ← Complex.re_sum, fourth, Complex.ofReal_re]
  positivity

/-- A party is described by its four hidden values and the rotation of its half circle. -/
abbrev Party (r : ℕ) := (Fin 4 → Fin r) × ZMod 100

/-- The party tells the secret `0`, with rough positions `y`, from the opposite secret, with rough positions `y'`. -/
def Separates (c : Party r) (y y' : Fin r → ZMod 100) : Prop :=
  Separated (alternating c.1 y + c.2) (50 + alternating c.1 y' + c.2)

theorem le_pr_separates [NeZero r] (y y' : Fin r → ZMod 100) : 1 / 6 ≤ (unif (Party r)).pr (Separates · y y') := by
  have half_turn : stdAddChar (50 : ZMod 100) = -1 := by
    rw [← Complex.exp_pi_mul_I, stdAddChar_eq_exp_val, show (50 : ZMod 100).val = 50 from rfl]
    congr 1
    push_cast
    ring
  rw [pr_unif_prod]
  calc _ ≤ (unif (Fin 4 → Fin r)).ex fun a => 1 / 6 + (stdAddChar (alternating a (y' - y))).re / 4 := by
        rw [Law.ex_add, Law.ex_const, Law.ex_div_const]
        linarith [ex_cos_alternating_nonneg (y' - y)]
    _ ≤ _ := Law.ex_mono _ fun a => le_trans (le_of_eq ?_) (le_pr_separated (alternating a y) (50 + alternating a y'))
  rw [show 50 + alternating a y' - alternating a y = 50 + alternating a (y' - y) by
    simp only [alternating, Pi.sub_apply]; ring, AddChar.map_add_eq_mul, half_turn]
  simp [neg_div]

/-- **Step 2.** With probability at least one half, every pair of rough positions is separated by some party. -/
theorem pr_unseparated_le [NeZero r] (hn : 60 * r ≤ n) :
    ((unif (Fin n → Party r)).pr fun c => ∃ y y', ∀ i, ¬Separates (c i) y y') ≤ 1 / 2 := by
  have one (y y') : ((unif (Fin n → Party r)).pr fun c => ∀ i, ¬Separates (c i) y y') ≤ ((5 / 6) ^ 60) ^ r := by
    rw [pr_unif_forall fun c => ¬Separates c y y', Fintype.card_fin, ← pow_mul]
    refine (pow_le_pow_left₀ (Law.pr_nonneg _ _) ?_ n).trans (pow_le_pow_of_le_one (by norm_num) (by norm_num) hn)
    rw [Law.pr_not]
    linarith [le_pr_separates y y']
  refine (Law.pr_exists_le_card_mul_const _ fun y => Law.pr_exists_le_card_mul_const _ (one y)).trans ?_
  rw [Fintype.card_fun, Fintype.card_fin, ZMod.card, Nat.cast_pow, ← mul_pow, ← mul_pow]
  exact (pow_le_of_le_one (by positivity) (by norm_num) (NeZero.ne r)).trans (by norm_num)

/-! ## From rough positions to field elements -/

variable {p : ℕ} [NeZero p]

/-- The arc in which a field element lies. -/
def rough (x : ZMod p) : ZMod 100 := (100 * x.val / p : ℤ)

/-- If the secret is within an arc below the mark `σ`, the rough position of a share is as expected, up to carries. -/
theorem rough_share {s : ZMod p} {σ : ℤ} (lower : p * (σ - 1) ≤ 100 * s.val) (upper : 100 * s.val ≤ p * σ)
    (a : Fin 4 → Fin r) (y : Fin r → ZMod p) :
    ∃ ε ∈ Icc (-3 : ℤ) 1, rough (s + alternating a y) = σ + alternating a (fun j => rough (y j)) + ε := by
  have hp : (0 : ℤ) < p := by exact_mod_cast NeZero.pos p
  have floor (x : ZMod p) : ∃ q : ℤ, rough x = q ∧ p * q ≤ 100 * x.val ∧ 100 * x.val < p * q + p :=
    ⟨_, rfl, Int.mul_ediv_self_le hp.ne', Int.lt_mul_ediv_self_add hp⟩
  choose q hq lo hi using floor
  set x := s + alternating a y with hx
  obtain ⟨m, hm⟩ : (p : ℤ) ∣ s.val + alternating a (fun j => ((y j).val : ℤ)) - x.val :=
    (intCast_eq_intCast_iff_dvd_sub _ _ _).1 (by simp [hx, alternating])
  simp only [alternating, hq] at hm ⊢
  refine ⟨q x + 100 * m - σ - (q (y (a 0)) - q (y (a 1)) + q (y (a 2)) - q (y (a 3))), mem_Icc.2 ⟨?_, ?_⟩, ?_⟩
  · refine Int.le_of_lt_add_one (lt_of_mul_lt_mul_left ?_ hp.le)
    linarith [hi x, lo (y (a 0)), hi (y (a 1)), lo (y (a 2)), hi (y (a 3))]
  · refine Int.le_of_lt_add_one (lt_of_mul_lt_mul_left ?_ hp.le)
    linarith [lo x, hi (y (a 0)), lo (y (a 1)), hi (y (a 2)), lo (y (a 3))]
  · have full_turn : (100 : ZMod 100) = 0 := rfl
    push_cast
    rw [full_turn]
    ring

/-- The party's bit: whether the share lies in its half circle. -/
def halfCircle (c : Party r) (x : ZMod p) : Bool := (rough x + c.2).val < 50

/-- A party that separates the rough positions of two sharings leaks different bits for them. -/
theorem Separates.halfCircle_ne {c : Party r} {y y' : Fin r → ZMod p} (hp : 100 ≤ p)
    (h : Separates c (fun j => rough (y j)) fun j => rough (y' j)) :
    halfCircle c (0 + alternating c.1 y) ≠ halfCircle c ((((p - 1) / 2 : ℕ) : ZMod p) + alternating c.1 y') := by
  have val : (((p - 1) / 2 : ℕ) : ZMod p).val = (p - 1) / 2 := val_cast_of_lt (by omega)
  obtain ⟨ε, hε, first⟩ := rough_share (s := 0) (σ := 0) (by simp) (by simp) c.1 y
  obtain ⟨ε', hε', second⟩ := rough_share (s := ((p - 1) / 2 : ℕ)) (σ := 50)
    (by rw [val]; omega) (by rw [val]; omega) c.1 y'
  rw [halfCircle, halfCircle, first, second, add_right_comm _ (ε : ZMod 100), add_right_comm _ (ε' : ZMod 100),
    Int.cast_zero, zero_add]
  exact Separated.halves_differ h hε hε'

end ShamirLeakage.OtherCodes
