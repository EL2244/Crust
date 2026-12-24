import Vrf.Transparency.Cipher.Statement.Totals
import Vrf.Transparency.Quantum.Proof.HashedMore
noncomputable section
namespace Vrf.Transparency.Post
set_option exponentiation.threshold 400
theorem root_mul (a W : ℝ) (ha : 0 ≤ a) : √(a ^ 2 * W / 2 ^ 128) = a * √(W / 2 ^ 128) := by
  rw [mul_div_assoc, Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq ha]
theorem shape_between (trees : Bool) {W : ℝ} (h0 : 0 ≤ W) (h : W ≤ 2 ^ 116) : let x := √(W / 2 ^ 128)
    (if trees then 2.0002 else 1) * x ≤ shapeErr trees W ∧ shapeErr trees W ≤ (if trees then 2.001 else 1) * x + 1 / 2 ^ 30 := by
  intro x
  have w : √W ≤ 2 ^ 58 := Real.sqrt_le_iff.2 ⟨by positivity, h.trans (by norm_num)⟩
  have w0 : 0 ≤ 8 * √W / 2 ^ 128 := by positivity
  have w1 : 8 * √W / 2 ^ 128 ≤ 8 * 2 ^ 58 / 2 ^ 128 := by gcongr
  cases trees
  · obtain ⟨a, b, -⟩ := hideFigures.1 (1 / 2 ^ 160) W (2 ^ 40) 1812 h0 (h.trans (by norm_num)) (by positivity) le_rfl le_rfl le_rfl
    have c : 0 ≤ Vole.chained (1812 + 3) (2 ^ 256) W (2 ^ 40) := by unfold Vole.chained; positivity
    have d : x ≤ hideErr (1 / 2 ^ 160) W (2 ^ 40) := by unfold hideErr; norm_num at w0 ⊢; simp only [x]; norm_num; linarith
    simp only [shapeErr, Bool.false_eq_true, if_false]
    push_cast at b
    change _ ≤ x + _ at a
    generalize hideErr _ _ _ = y at *; generalize Vole.chained _ _ _ _ = z at *
    clear_value x
    constructor <;> norm_num at * <;> linarith
  · have a : 2.0002 * x ≤ √(4.001 * W / 2 ^ 128) := by
      rw [← root_mul _ _ (by norm_num)]; exact Real.sqrt_le_sqrt (by gcongr; norm_num)
    have b : √(4.001 * W / 2 ^ 128) ≤ 2.001 * x := by
      rw [← root_mul _ _ (by norm_num)]; exact Real.sqrt_le_sqrt (by gcongr; norm_num)
    simp only [shapeErr, if_true, cipherErr]
    generalize √(4.001 * W / 2 ^ 128) = y at *; generalize 8 * √W / 2 ^ 128 = z at *
    constructor <;> norm_num at * <;> linarith
theorem mode_between {r : ℕ} (hr : r ≤ 4) {W : ℝ} (h0 : 0 ≤ W) (h : W ≤ 2 ^ 116) :
    4 * √(W / 2 ^ 128) ≤ modeFigure r W ∧ modeFigure r W ≤ 4 * √(W / 2 ^ 128) + 1 / 2 ^ 20 := by
  have r4 : (r : ℝ) ≤ 4 := by exact_mod_cast hr
  have a : (r ^ 2 * W / 2 ^ 128) ^ 3 ≤ ((4 : ℝ) ^ 2 * 2 ^ 116 / 2 ^ 128) ^ 3 := by gcongr
  have b : r ^ 2 * W / 2 ^ 184 ≤ (4 : ℝ) ^ 2 * 2 ^ 116 / 2 ^ 184 := by gcongr
  have a0 : 0 ≤ (r ^ 2 * W / 2 ^ 128) ^ 3 := by positivity
  have b0 : 0 ≤ r ^ 2 * W / 2 ^ 184 := by positivity
  unfold modeFigure
  rw [show (16 : ℝ) = 4 ^ 2 by norm_num, root_mul _ _ (by norm_num)]
  generalize (r ^ 2 * W / 2 ^ 128 : ℝ) ^ 3 = y at *; generalize (r ^ 2 * W / 2 ^ 184 : ℝ) = z at *; generalize √(W / 2 ^ 128) = x
  constructor <;> norm_num at * <;> linarith
theorem reaches {b : ℝ → ℝ} {n : ℕ} (hn : n < 116) (lo hi u v : ℝ) (hu : 0 ≤ u) (h0 : 0 ≤ lo) (h1 : 0 ≤ hi)
    (hb : ∀ W, 0 ≤ W → W ≤ 2 ^ 116 → lo * √(W / 2 ^ 128) ≤ b W ∧ b W ≤ hi * √(W / 2 ^ 128) + 1 / 2 ^ 10)
    (a : (2 : ℝ) ^ n / 2 ^ 128 ≤ u ^ 2) (a' : hi * u + 1 / 2 ^ 10 ≤ 1 / 2) (c : v ^ 2 ≤ (2 : ℝ) ^ (n + 1) / 2 ^ 128) (c' : 1 / 2 < lo * v) :
    Reaches b n := by
  refine ⟨fun W w0 w => ?_, ?_⟩
  · have : √(W / 2 ^ 128) ≤ u := Real.sqrt_le_iff.2 ⟨hu, (show W / 2 ^ 128 ≤ 2 ^ n / 2 ^ 128 by gcongr).trans a⟩
    have := mul_le_mul_of_nonneg_left this h1
    linarith [(hb W w0 (w.trans (pow_le_pow_right₀ one_le_two hn.le))).2]
  · have := mul_le_mul_of_nonneg_left (Real.le_sqrt_of_sq_le c) h0
    linarith [(hb (2 ^ (n + 1)) (by positivity) (pow_le_pow_right₀ one_le_two hn)).1]
theorem totals : Totals := fun trees => by
  have key (W : ℝ) (h0 : 0 ≤ W) (h : W ≤ 2 ^ 116) := And.intro (shape_between trees h0 h)
    (And.intro (mode_between (r := 1) (by norm_num) h0 h) (mode_between (r := 4) le_rfl h0 h))
  cases trees <;> refine ⟨?_, ?_, ?_⟩
  · refine reaches (by norm_num) 202 202 (1 / 2 ^ 9) (1.41 / 2 ^ 9) (by norm_num) (by norm_num) (by norm_num) (fun W a b => ?_) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
    obtain ⟨⟨a₁, a₂⟩, ⟨a₃, a₄⟩, a₅, a₆⟩ := key W a b
    have := Real.sqrt_nonneg (W / 2 ^ 128)
    generalize shapeErr _ W = y at *; generalize modeFigure 1 W = z at *; generalize modeFigure 4 W = z' at *
    generalize √(W / 2 ^ 128) = x at *
    clear key; norm_num at *; constructor <;> linarith
  · refine reaches (by norm_num) 58 58 (1 / 2 ^ 7) (1.41 / 2 ^ 7) (by norm_num) (by norm_num) (by norm_num) (fun W a b => ?_) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
    obtain ⟨⟨a₁, a₂⟩, ⟨a₃, a₄⟩, a₅, a₆⟩ := key W a b
    have := Real.sqrt_nonneg (W / 2 ^ 128)
    generalize shapeErr _ W = y at *; generalize modeFigure 1 W = z at *; generalize modeFigure 4 W = z' at *
    generalize √(W / 2 ^ 128) = x at *
    clear key; norm_num at *; constructor <;> linarith
  · refine reaches (by norm_num) 116 116 (1 / 2 ^ 8) (1.41 / 2 ^ 8) (by norm_num) (by norm_num) (by norm_num) (fun W a b => ?_) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
    obtain ⟨⟨a₁, a₂⟩, ⟨a₃, a₄⟩, a₅, a₆⟩ := key W a b
    have := Real.sqrt_nonneg (W / 2 ^ 128)
    generalize shapeErr _ W = y at *; generalize modeFigure 1 W = z at *; generalize modeFigure 4 W = z' at *
    generalize √(W / 2 ^ 128) = x at *
    clear key; norm_num at *; constructor <;> linarith
  · refine reaches (by norm_num) 212 212.1 (1 / 2 ^ 9) (1.41 / 2 ^ 9) (by norm_num) (by norm_num) (by norm_num) (fun W a b => ?_) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
    obtain ⟨⟨a₁, a₂⟩, ⟨a₃, a₄⟩, a₅, a₆⟩ := key W a b
    have := Real.sqrt_nonneg (W / 2 ^ 128)
    generalize shapeErr _ W = y at *; generalize modeFigure 1 W = z at *; generalize modeFigure 4 W = z' at *
    generalize √(W / 2 ^ 128) = x at *
    clear key; norm_num at *; constructor <;> linarith
  · refine reaches (by norm_num) 68 68.1 (1.42 / 2 ^ 8) (1 / 2 ^ 7) (by norm_num) (by norm_num) (by norm_num) (fun W a b => ?_) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
    obtain ⟨⟨a₁, a₂⟩, ⟨a₃, a₄⟩, a₅, a₆⟩ := key W a b
    have := Real.sqrt_nonneg (W / 2 ^ 128)
    generalize shapeErr _ W = y at *; generalize modeFigure 1 W = z at *; generalize modeFigure 4 W = z' at *
    generalize √(W / 2 ^ 128) = x at *
    clear key; norm_num at *; constructor <;> linarith
  · refine reaches (by norm_num) 128.002 128.1 (1.42 / 2 ^ 9) (1 / 2 ^ 8) (by norm_num) (by norm_num) (by norm_num) (fun W a b => ?_) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
    obtain ⟨⟨a₁, a₂⟩, ⟨a₃, a₄⟩, a₅, a₆⟩ := key W a b
    have := Real.sqrt_nonneg (W / 2 ^ 128)
    generalize shapeErr _ W = y at *; generalize modeFigure 1 W = z at *; generalize modeFigure 4 W = z' at *
    generalize √(W / 2 ^ 128) = x at *
    clear key; norm_num at *; constructor <;> linarith
theorem auditTotals : AuditTotals := by
  refine ⟨⟨fun W _ h => ?_, by norm_num⟩, ⟨fun W _ h => ?_, by norm_num⟩, ⟨fun W _ h => ?_, by norm_num⟩, fun W n _ h _ h' => ?_,
    by unfold cipherErr; norm_num⟩
  · calc _ ≤ 5 * (3 * 2 ^ 123 / 2 ^ 128) + 2 ^ 123 / 2 ^ 184 + ((2 ^ 123) ^ 2 + 2 ^ 123 : ℝ) / 2 ^ 256 := by dsimp only; gcongr
      _ ≤ _ := by norm_num
  · calc _ ≤ 5 * (3 * 2 ^ 122 / 2 ^ 128) + 2 * 2 ^ 122 / 2 ^ 128 + ((2 ^ 122) ^ 2 + 2 ^ 122 : ℝ) / 2 ^ 256 := by dsimp only; gcongr
      _ ≤ _ := by norm_num
  · calc _ ≤ 6 * (3 * 2 ^ 122 / 2 ^ 128) + 2 ^ 122 / 2 ^ 128 + (2 ^ 122 : ℝ) / 2 ^ 184 := by dsimp only; gcongr
      _ ≤ _ := by norm_num
  · have a : √(4.001 * W / 2 ^ 128) ≤ 1 / 2 ^ 12 := Real.sqrt_le_iff.2 ⟨by positivity,
      (show 4.001 * W / 2 ^ 128 ≤ 4.001 * 2 ^ 100 / 2 ^ 128 by gcongr).trans (by norm_num)⟩
    have b : √W ≤ 2 ^ 50 := Real.sqrt_le_iff.2 ⟨by positivity, h.trans (by norm_num)⟩
    unfold cipherErr
    calc _ ≤ 12 * (1 / 2 ^ 12 + 8 * 2 ^ 50 / 2 ^ 128 + 2 ^ 62 / 2 ^ 100 + 2 * 2 ^ 62 * (1 / 2 ^ 160) + (2 ^ 62) ^ 3 / 2 ^ 194 + 1 / 2 ^ 230) +
          2 * (2 ^ 62 : ℝ) ^ 2 / 2 ^ 128 := by gcongr
      _ ≤ _ := by norm_num
end Vrf.Transparency.Post
