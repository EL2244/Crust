import AddingPhases.Reduction.Copies
import AddingPhases.Reduction.Gap
import AddingPhases.Reduction.ReadOut
import Shared.Probability.Concentration.Jensen

/-!
# The first decoder: adding phases

On average over its coins, a copy multiplies the amplitude of `x` by nearly `exp (i χ(x) a)`, where `a` is the signed advantage.
The copies are independent, so their angles add, and about `1 / a` of them make a quarter turn. The errors add too. Each is of
the order of the mean `v` of `δ²`, so this decoder works if `v` is well below the advantage.
-/

noncomputable section
namespace AddingPhases
open Complexity Cryptography Matrix Real

/-! ## One copy turns the phase -/

theorem norm_turn_le_one {G : ℝ} (hG : |G| ≤ 1) : ‖turn G‖ ≤ 1 := by
  have small : G ^ 2 ≤ 1 := (sq_le_one_iff_abs_le_one G).2 hG
  have square : ‖turn G‖ ^ 2 = 1 - G ^ 2 * (1 - G ^ 2) := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp [turn, sq]
    ring
  exact (sq_le_one_iff₀ (norm_nonneg _)).1 (square.trans_le (sub_le_self _ (mul_nonneg (sq_nonneg G) (sub_nonneg.2 small))))

theorem norm_turn_sub_le {G δ : ℝ} (hG : |G| ≤ 1) (hδ : |δ| ≤ 1) : ‖turn G - (1 + δ * Complex.I)‖ ≤ 3 * |G - δ| + δ ^ 2 := by
  have square : G ^ 2 - δ ^ 2 ≤ 2 * |G - δ| :=
    calc _ = (G + δ) * (G - δ) := sq_sub_sq G δ
      _ ≤ |G + δ| * |G - δ| := (le_abs_self _).trans_eq (abs_mul _ _)
      _ ≤ 2 * |G - δ| := by gcongr; linarith [abs_add_le G δ]
  rw [show turn G - (1 + δ * Complex.I) = (G - δ : ℝ) * Complex.I - (G ^ 2 : ℝ) by rw [turn]; push_cast; ring]
  refine (norm_sub_le _ _).trans ?_
  simp only [norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg G)]
  linarith

section Copies
variable {n r : ℕ} (μ : Law (Test n r)) {G δ : Test n r → ℝ} (hG : ∀ D, |G D| ≤ 1) (hδ : ∀ D, |δ D| ≤ 1)
include hG hδ

/-- On average, a copy whose gap is close to `δ` turns the phase by the mean of `δ`. -/
theorem mean_turn : ‖(μ.cex fun D => turn (G D)) - Complex.exp (μ.ex δ * Complex.I)‖ ≤
    3 * (μ.ex fun D => |G D - δ D|) + 2 * μ.ex fun D => δ D ^ 2 := by
  have linear : ‖(μ.cex fun D => turn (G D)) - (1 + μ.ex δ * Complex.I)‖ ≤
      3 * (μ.ex fun D => |G D - δ D|) + μ.ex fun D => δ D ^ 2 := by
    simpa only [Law.cex_sub, Law.cex_add, Law.cex_const, Law.cex_mul_const, Law.cex_ofReal, Law.ex_add, Law.ex_const_mul]
      using (μ.norm_cex_le _).trans (μ.ex_mono fun D => norm_turn_sub_le (hG D) (hδ D))
  have taylor : ‖1 + μ.ex δ * Complex.I - Complex.exp (μ.ex δ * Complex.I)‖ ≤ μ.ex δ ^ 2 := by
    rw [norm_sub_rev, ← sub_sub]
    simpa using Complex.norm_exp_sub_one_sub_id_le (x := μ.ex δ * Complex.I) (by simpa using μ.abs_ex_le_const hδ)
  refine (norm_sub_le_norm_sub_add_norm_sub _ (1 + μ.ex δ * Complex.I) _).trans ?_
  linarith [μ.ex_sq_le δ]

/-- **The angles of independent copies add,** and so do their errors. -/
private theorem angles_add (m : ℕ) :
    ‖((μ.iid (Fin m)).cex fun D => ∏ j, turn (G (D j))) - Complex.exp ((m * μ.ex δ : ℝ) * Complex.I)‖ ≤
      m * (3 * (μ.ex fun D => |G D - δ D|) + 2 * μ.ex fun D => δ D ^ 2) := by
  have powers {z w : ℂ} (hz : ‖z‖ ≤ 1) (hw : ‖w‖ = 1) (m : ℕ) : ‖z ^ m - w ^ m‖ ≤ m * ‖z - w‖ := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [show z ^ (m + 1) - w ^ (m + 1) = z * (z ^ m - w ^ m) + w ^ m * (z - w) by ring]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_mul, norm_pow, hw, one_pow, Nat.cast_succ]
      linarith [mul_le_of_le_one_left (norm_nonneg (z ^ m - w ^ m)) hz]
  rw [Law.cex_pi_prod _ fun _ D => turn (G D), Finset.prod_const, Finset.card_univ, Fintype.card_fin, Complex.ofReal_mul,
    Complex.ofReal_natCast, mul_assoc, Complex.exp_nat_mul]
  exact (powers ((μ.norm_cex_le _).trans (μ.ex_le_const fun D => norm_turn_le_one (hG D)))
    (Complex.norm_exp_ofReal_mul_I _) m).trans (mul_le_mul_of_nonneg_left (mean_turn μ hG hδ) m.cast_nonneg)

end Copies

/-! ## A total angle `Θ` finds `e` with probability about `sin² Θ` -/

variable {n r c t L : ℕ} {e : Str n} {ε : ℝ}

/-- The mean amplitude of the outcome `e` is close to `i sin (m a)`. -/
theorem mean_amplitude [NeZero c] (μ : Law (Test n r)) (he : e ≠ 0) (H : Matrix (Fin (r + c)) (Fin n) F2) (m : ℕ) :
    ‖((μ.iid (Fin m)).cex fun D => amplitude (fun x => ∏ j, turn (gap (D j) (H, H *ᵥ e) x)) e) -
        sin (m * μ.ex (edge · e)) * Complex.I‖ ≤
      m * (3 * ((unif _).ex fun x => μ.ex fun D => |deviation D e H x|) + 2 * μ.ex (edge · e ^ 2)) := by
  have added (x : Str n) := angles_add μ (δ := fun D => bitSign (x ⬝ᵥ e) * edge D e) (abs_gap_le_one · (H, H *ᵥ e) x)
    (fun D => by rw [abs_mul, abs_bitSign, one_mul]; exact abs_edge_le_one D e) m
  simp only [mul_pow, bitSign_sq, one_mul, Law.ex_const_mul, mul_left_comm (m : ℝ) (bitSign _)] at added
  rw [cex_amplitude, ← amplitude_of_turn he]
  refine (norm_amplitude_sub_le _ _ e).trans ((Law.ex_mono _ added).trans_eq ?_)
  simp only [Law.ex_const_mul, Law.ex_add, Law.ex_const, deviation]

/-- The success probability for one matrix `H`. -/
theorem addPhases_on_one_matrix [NeZero c] (μ : Law (Test n r)) (he : e ≠ 0) (H : Matrix (Fin (r + c)) (Fin n) F2) (m : ℕ) :
    sin (m * μ.ex (edge · e)) ^ 2 -
        2 * (m * (3 * ((unif _).ex fun x => μ.ex fun D => |deviation D e H x|) + 2 * μ.ex (edge · e ^ 2))) ≤
      (μ.iid (Fin m)).ex fun D => (addPhases D (H, H *ᵥ e)).mass e := by
  have born (D : Fin m → Test n r) : (addPhases D (H, H *ᵥ e)).mass e = _ := mass_readOut (fun x => (norm_prod _ _).trans_le
    (Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun _ _ => norm_turn_le_one (abs_gap_le_one _ _ x))) he
  have near {z : ℂ} {Θ η : ℝ} (h : ‖z - sin Θ * Complex.I‖ ≤ η) : sin Θ ^ 2 - 2 * η ≤ ‖z‖ ^ 2 := by
    have triangle := (norm_sub_norm_le _ _).trans ((norm_sub_rev _ _).trans_le h)
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs] at triangle
    linarith [sq_abs (sin Θ), sq_nonneg (|sin Θ| - ‖z‖), mul_le_mul_of_nonneg_left triangle (abs_nonneg (sin Θ)),
      mul_le_of_le_one_left ((norm_nonneg _).trans h) (abs_sin_le_one Θ)]
  simp only [born]
  exact (near (mean_amplitude μ he H m)).trans (Law.norm_cex_sq_le _ _)

/-- The success probability on average over `H`, where Lemma 4.1 bounds the deviations. -/
theorem addPhases_finds [NeZero (2 * L)] (μ : Law (Test n r)) (he : e ≠ 0) (m : ℕ) :
    sin (m * μ.ex (edge · e)) ^ 2 - 2 * (m * (3 * (1 / 2 ^ L) + 2 * μ.ex (edge · e ^ 2))) ≤
      (unif (Matrix (Fin (r + 2 * L)) (Fin n) F2)).ex fun H => (μ.iid (Fin m)).ex fun D => (addPhases D (H, H *ᵥ e)).mass e := by
  have representative : ((unif (Matrix (Fin (r + 2 * L)) (Fin n) F2)).ex fun H => (unif _).ex fun x =>
      μ.ex fun D => |deviation D e H x|) ≤ 1 / 2 ^ L := by
    simp only [Law.ex_comm (unif (Matrix (Fin (r + 2 * L)) (Fin n) F2))]
    refine Law.ex_le_const _ fun x => μ.ex_le_const fun D => (Law.ex_abs_le_sqrt_ex_sq _ _).trans ?_
    exact Real.sqrt_le_iff.2 ⟨by positivity, (one_matrix_stands_for_all D e x).trans_eq (by rw [pow_mul', div_pow, one_pow])⟩
  refine le_trans ?_ (Law.ex_mono _ fun H => addPhases_on_one_matrix μ he H m)
  simp only [Law.ex_sub, Law.ex_const_mul, Law.ex_add, Law.ex_const]
  gcongr

/-! ## A quarter turn -/

/-- Near a quarter turn, in either direction, the square of the sine is nearly 1. -/
theorem one_sub_sq_le_sin_sq (m : ℕ) (a : ℝ) : 1 - (π / 2 - m * |a|) ^ 2 ≤ sin (m * a) ^ 2 := by
  have rest : cos (m * a) = sin (π / 2 - m * |a|) := by rw [sin_pi_div_two_sub, ← cos_abs (m * a), abs_mul, Nat.abs_cast]
  rw [sin_sq, rest]
  exact sub_le_sub_left sin_sq_le_sq 1

/-- At most `2 / |a|` steps of the angle `a` come within one step of a quarter turn. -/
theorem exists_quarter_turn {a : ℝ} (pos : 0 < |a|) (small : |a| ≤ 1) :
    ∃ m : ℕ, 0 < m ∧ m * |a| ≤ 2 ∧ 1 - a ^ 2 ≤ sin (m * a) ^ 2 := by
  let m := ⌊π / 2 / |a|⌋₊
  have below : m * |a| ≤ π / 2 := (le_div_iff₀ pos).1 (Nat.floor_le (div_nonneg (by linarith [two_le_pi]) pos.le))
  have above : π / 2 < (m + 1) * |a| := (div_lt_iff₀ pos).1 (Nat.lt_floor_add_one _)
  refine ⟨m, Nat.floor_pos.2 ((one_le_div pos).2 (by linarith [two_le_pi])), by linarith [pi_le_four], ?_⟩
  have rest : (π / 2 - m * |a|) ^ 2 ≤ |a| ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
  linarith [one_sub_sq_le_sin_sq m a, sq_abs a]

/-- **If the advantage varies little from copy to copy, then adding the phases of at most `2 / ε` copies decodes.** -/
theorem first_decoder [NeZero (2 * L)] (h : Scale ε L) (ht : 1 ≤ t) (htn : t ≤ n) (𝒟 : Law (Test n r))
    (adv : ε ≤ advantage t fun I => 𝒟.ex (accepts · I)) (hv : spread t 𝒟 ≤ ε / (2 * L)) :
    ∃ m : ℕ, 0 < m ∧ m ≤ 2 / ε ∧ 1 / 2 < success t (withCopies 𝒟 (addPhases (m := m) (c := 2 * L))) := by
  rw [← abs_signedAdvantage] at adv
  have narrow : spread t 𝒟 ≤ ε / 38 :=
    hv.trans (div_le_div_of_nonneg_left h.pos.le (by norm_num) (by exact_mod_cast Nat.mul_le_mul_left 2 h.nineteen_le))
  have faint := signedAdvantage_sq_le t 𝒟
  obtain ⟨m, pos, few, quarter⟩ :=
    exists_quarter_turn (h.pos.trans_le adv) ((sq_le_one_iff_abs_le_one _).1 (by linarith [h.small]))
  replace few : m * ε ≤ 2 := (mul_le_mul_of_nonneg_left adv m.cast_nonneg).trans few
  refine ⟨m, pos, (le_div_iff₀ h.pos).2 few, lt_of_lt_of_le (b := 9 / 16) (by norm_num) ?_⟩
  refine le_success ht htn fun e weight he => le_trans ?_ (addPhases_finds (copy 𝒟) he m)
  rw [ex_copy_edge weight 𝒟 fun δ => δ, ex_copy_edge weight 𝒟 (· ^ 2), ← signedAdvantage, ← spread]
  linarith [h.small, mul_le_mul_of_nonneg_left narrow m.cast_nonneg, mul_le_mul_of_nonneg_left h.inv_pow_le m.cast_nonneg]

end AddingPhases
