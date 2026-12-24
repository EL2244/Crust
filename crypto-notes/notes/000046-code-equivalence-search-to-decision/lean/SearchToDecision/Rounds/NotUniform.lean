import SearchToDecision.Rounds.Cases
import SearchToDecision.Uniformity.Gowers
import SearchToDecision.Uniformity.Subtracted
import SearchToDecision.Uniformity.SomeSubtraction

/-!
# When Gowers uniformity fails (Lemma 11.7)

Being one column operation away from many points of failure is itself a property of a code, which a circuit can test. If this
property is stable, it is the invariant for the next round. If it were fragile, half of all longer codes would have a
subtraction with the property. Then uniformity would fail on half of the longer codes, against Lemma 11.2.
-/

noncomputable section
namespace SearchToDecision
open Complexity Filter
open Fintype (card)

/-- An invariant that is large where many column operations lead to a point of failure, and small where none does. -/
theorem Machine.Invariant.exists_near_failure {F ρ ι : Type} [Field F] [Fintype F] [Bits F] [Fintype ρ] [DecidableEq ρ]
    [Fintype ι] [DecidableEq ι] [Nonempty ι] {M : Machine F} [M.Fits ρ] [M.Fits ι] {f : Matrix ρ ι F → ℝ} {B : Finset ι}
    {s ξ δ : ℝ} (hf : M.Invariant f B s) (hs : 1 ≤ s) (m : ℕ) (pos : 0 < δ) (half : δ ≤ 1 / 2) (small : δ ≤ ξ ^ 5 / 32) :
    ∃ y, M.Invariant y B (1000 / δ ^ 3 * (16 * s)) ∧ (∀ Y, 0 ≤ y Y ∧ y Y ≤ 1) ∧
      ℙ[Y : Matrix ρ ι F, ξ ≤ ℙ[v : ι × ι × F, ¬UniformAt ξ m f (Y * SearchToDecision.columnOp v)]] * (1 / 2) ≤ 𝔼 Y, y Y ∧
      ∀ Y, δ < y Y → ∃ v, δ < SearchToDecision.localGowers m (fun Z : Matrix ρ ι F => f (Z * SearchToDecision.columnOp v)) Y := by
  have mean := (hf.localGowers m).columnMean.mono (t := 16 * s) (by linarith)
  refine ⟨_, mean.threshold (by linarith) δ pos (by linarith), fun _ => ⟨threshold_nonneg .., threshold_le_one ..⟩,
    pr_mul_le_ex_of_le _ (fun _ => threshold_nonneg ..) fun Y often => ?_, fun Y large => ?_⟩
  · refine le_trans (by linarith) (le_threshold pos (mean.abs_le Y) ?_)
    calc δ + δ ≤ ξ * (ξ ^ 4 / 16) := by linarith only [small]
      _ ≤ ℙ[v : ι × ι × F, ¬UniformAt ξ m f (Y * SearchToDecision.columnOp v)] * (ξ ^ 4 / 16) := by gcongr
      _ ≤ _ := pr_mul_le_ex_of_le _ (fun _ => div_nonneg (gowers_nonneg _) (by norm_num)) fun v fails =>
        div_le_div_of_nonneg_right (not_le.1 fails).le (by norm_num)
  · contrapose! large with uniform
    simp only [localGowers_mul_unit m f Y (isUnit_columnOp _)] at uniform
    exact threshold_le pos (mean.abs_le Y) (Law.ex_le_const _ fun v => by linarith only [uniform v, pos])

variable (F : Type) [Field F] [Fintype F] [Bits F] (A : ℕ)

/-- Unless there is a weak solver, an invariant is uniform one column operation away from every subtraction of most longer
codes. -/
theorem subtractions_are_uniform (hq : 4 ≤ card F) (H e b : ℕ) : ∀ᶠ X in hard F A, ∀ (f : X.Mat → ℝ) (B : Finset X.Col) (m : ℕ),
    X.Invariant f B X.s → B.card ≤ H → 2 ^ m ≤ X.N ^ b →
      ℙ[W : Matrix (Fin e ⊕ X.Row) ((Fin e ⊕ Fin e) ⊕ X.Col) F,
        ∃ (v : X.Col × X.Col × F) (g : MonomialMap F ((Fin e ⊕ Fin e) ⊕ X.Col)),
          1 / X.N ^ b < subtracted (Fin e) (localGowers m fun Y : X.Mat => f (Y * columnOp v)) (W * g.matrix)] ≤ 1 / 4 := by
  let j := b * (card F * (e + e))
  filter_upwards [hard_extend (gowers_uniformity F A hq (e + e + (H + 2)) (j + b + 3) (γ := 1 / 4) (by norm_num)) e 1,
    of_large (large_fits F A (e + e)), of_large (large_isLarge F A (card F)), of_large (large_le_length F A 14)]
    with X uniform fits hX long f B m hf few narrow
  have rows : card (Fin e ⊕ X.Row) = X.k + e := by simp [add_comm]
  have columns : card ((Fin e ⊕ Fin e) ⊕ X.Col) = X.N + 2 * e := by simp only [Fintype.card_sum, Fintype.card_fin]; ring
  have := fits (Fin e) (by rw [Fintype.card_fin]; omega)
  have := fits (Fin e ⊕ X.Row) (by omega)
  have := fits ((Fin e ⊕ Fin e) ⊕ X.Col) (by omega)
  have power {c : ℕ} (le : c ≤ j + b + 3) : X.N ^ c ≤ card ((Fin e ⊕ Fin e) ⊕ X.Col) ^ (j + b + 3) :=
    (Nat.pow_le_pow_right Fintype.card_pos le).trans (Nat.pow_le_pow_left (columns ▸ le_self_add) _)
  have members : card (X.Col × X.Col × F) ≤ X.N ^ 3 := by
    grw [Fintype.card_prod, Fintype.card_prod, hX.length_ge, pow_three]
  have index : card F ^ (m * card (Fin e ⊕ Fin e)) ≤ X.N ^ j :=
    calc card F ^ (m * card (Fin e ⊕ Fin e))
        ≤ (2 ^ card F) ^ (m * card (Fin e ⊕ Fin e)) := Nat.pow_le_pow_left Nat.lt_two_pow_self.le _
      _ = (2 ^ m) ^ (card F * (e + e)) := by rw [Fintype.card_sum, Fintype.card_fin, ← pow_mul, ← pow_mul, mul_left_comm]
      _ ≤ X.N ^ j := by grw [narrow, ← pow_mul]
  -- Lemma 11.2 is applied to one invariant of the longer codes for each column operation.
  have invariant (v : X.Col × X.Col × F) : ∃ B', X.Invariant (subtracted (Fin e) fun Y : X.Mat => f (Y * columnOp v)) B'
      (X.N ^ 1 * X.s) ∧ B'.card ≤ e + e + (H + 2) := by
    refine ⟨_, ((hf.columnOp v).onSubcode 1).mono (by nlinarith only [long, hX.one_le_s]), (card_withExtra _).trans_le ?_⟩
    rw [Fintype.card_sum, Fintype.card_fin]
    linarith only [few, Finset.card_insert_le v.1 (insert v.2.1 B), Finset.card_insert_le v.2.1 B]
  refine le_trans (Law.pr_mono _ ?_) (uniform _ _ rows columns _ _ (fun _ => m) (members.trans (power (by omega))) invariant)
  rintro W ⟨v, g, large⟩
  refine ⟨v, g, fun is_uniform => large.not_ge ?_⟩
  -- The loss in Lemma 11.1(v) is polynomial, because the width is logarithmic.
  have loss : ((card F ^ (m * card (Fin e ⊕ Fin e)) : ℕ) : ℝ) * (1 / card ((Fin e ⊕ Fin e) ⊕ X.Col) ^ (j + b + 3)) ≤
      1 / X.N ^ b := by
    grw [index, ← Nat.cast_pow, ← power (c := j + b) (by omega), Nat.cast_pow, Nat.cast_pow, pow_add]
    exact le_of_eq (by field_simp)
  rw [UniformAt] at is_uniform
  grw [subtracted_localGowers_le (hf.columnOp v).rows m, is_uniform, ← mul_pow, loss]
  exact pow_le_of_le_one (by positivity) (div_le_self zero_le_one (one_le_pow₀ X.one_le_length)) four_ne_zero

/-- **Lemma 11.7.** -/
theorem stable_of_not_uniform (hq : 4 ≤ card F) (p : ℕ) : ∃ a D : ℕ, ∀ H ω₀ : ℕ, ∃ ω : ℕ, ∀ᶠ X in hard F A,
    ∀ r : ℕ, ω ≤ r → r ^ a ≤ X.N → X.OftenNotUniform H X.s p ω₀ r → X.NoiseStable H (r ^ ω * X.s) D r := by
  let D := p * 2 + 1
  refine ⟨2 * D, D, fun H ω₀ => ?_⟩
  let b := ω₀ * 5 + p + 1
  refine ⟨b * 3 + 16000 + (D + D) ^ 2, ?_⟩
  filter_upwards [subtractions_are_uniform F A hq H (D + D) b, of_large (large_one_le_s F A),
    of_large (large_negligible F A (card F ^ (D + D)) 1), of_large (large_negligible F A 1 1)]
    with X uniform hs negligible tall r r_ge r_le ⟨f, B, m, hf, few, narrow, often⟩
  have big : (16000 : ℝ) ≤ r := by exact_mod_cast show 16000 ≤ r by omega
  have one : (1 : ℝ) ≤ r := by linarith only [big]
  have r_le_N : r ≤ X.N := (Nat.le_self_pow (by omega) r).trans r_le
  -- One more factor `r` absorbs each constant.
  have absorb {i j : ℕ} (lt : i < j) {C : ℝ} (pos : 0 < C) (le : C ≤ r) : 1 / (r : ℝ) ^ j ≤ 1 / r ^ i / C := by
    grw [le, div_div, ← pow_succ]
    exact one_div_pow_le_one_div_pow_of_le one lt
  obtain ⟨y, hy, bound, mean, detects⟩ := hf.exists_near_failure (ξ := 1 / r ^ ω₀) (δ := 1 / r ^ b) hs m (by positivity)
    ((absorb (i := 0) (by omega) two_pos (by linarith only [big])).trans_eq (by norm_num))
    ((absorb (i := ω₀ * 5) (C := 32) (by omega) (by norm_num) (by linarith only [big])).trans_eq (by rw [one_div_pow, pow_mul]))
  replace mean : 1 / r ^ p / 2 ≤ 𝔼 Y, y Y := by linarith only [mean, often]
  refine ⟨y, B, hy.mono ?_, few, lt_of_not_ge fun fragile => ?_⟩
  · calc 1000 / (1 / r ^ b) ^ 3 * (16 * X.s)
        = r ^ (b * 3) * 16000 * X.s := by rw [one_div_pow, div_div_eq_mul_div]; ring
      _ ≤ r ^ (b * 3 + 1) * X.s := by grw [big, pow_succ]
      _ ≤ _ := by gcongr _ ^ ?_ * _; omega
  -- Suppose that `y` is fragile. Then it is large at some subtraction of half of the longer codes.
  have inverse_N : 1 / (X.N : ℝ) ^ 1 ≤ 1 / r ^ (2 * D) :=
    one_div_le_one_div_of_le (by positivity) (by rw [pow_one]; exact_mod_cast r_le)
  have some := half_le_pr_some_subtraction (E := Fin (D + D)) (t := 2 / r ^ D) hy.rows bound rfl
    (lt_of_lt_of_le (by positivity) mean) (Fintype.card_fin _) ?small ?fragile ?long ?tall
  case small =>
    have bound := absorb (show p * 2 < D by omega) (C := 1024) (by norm_num) (by linarith only [big])
    rw [pow_mul, ← one_div_pow _ 2] at bound
    rw [← mul_one_div]
    linarith only [bound, pow_le_pow_left₀ (by positivity) mean 2]
  case fragile =>
    rw [Fintype.card_fin, ← mul_one_div 2, mul_pow, one_div_pow, ← pow_mul']
    linarith only [fragile, negligible.1, inverse_N, show (0 : ℝ) ≤ 1 / r ^ (2 * D) by positivity]
  case long =>
    have bound := inverse_N.trans (absorb (show D < 2 * D by omega) (C := (D + D : ℕ) ^ 2) (by positivity)
      (by exact_mod_cast show (D + D) ^ 2 ≤ r by omega))
    rw [le_div_iff₀' (by positivity), pow_one, mul_one_div] at bound
    grw [Fintype.card_fin, bound, one_le_two (α := ℝ)]
  case tall =>
    grw [tall.1, pow_one, ← r_le_N, ← big]
    norm_num
  -- One column operation away from such a subtraction, `f` is not uniform.
  have rarely := uniform f B m hf few (narrow.trans (by gcongr <;> omega))
  refine absurd ((some.trans (Law.pr_mono _ ?_)).trans rarely) (by norm_num)
  rintro W ⟨g, large⟩
  replace large : 1 / r ^ b < subtracted (Fin (D + D)) y (W * g.matrix) := by
    linarith only [large, mean, absorb (i := p) (j := b) (C := 4) (by omega) (by norm_num) (by linarith only [big])]
  obtain ⟨S, reduces⟩ := (exists_rowReduces_iff (P := constraint 1 (W * g.matrix))).2 <| by_contra fun dependent =>
    (large.trans_eq (onSubcode_of_rank_ne y dependent)).not_ge (by positivity)
  obtain ⟨v, fails⟩ := detects _ (large.trans_eq (shortened_eq hy.rows reduces _))
  exact ⟨v, g, lt_of_le_of_lt (by gcongr) (fails.trans_eq (shortened_eq ((hf.columnOp v).rows.localGowers m) reduces _).symm)⟩

end SearchToDecision
