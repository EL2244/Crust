import SearchToDecision.RareSets.Boundary
import SearchToDecision.RareSets.NotUniform
import SearchToDecision.Rounds.Cases

/-!
# The failures of uniformity are one operation away from many codes

The boundary is a very rare stable set, so by Lemma 11.4 uniformity fails near it. The points of failure may be as rare as the
boundary itself. But a column operation leads from the boundary to codes that see very little of it, so these codes are far
more numerous. Since operations commute with steps, just as many codes are one operation away from points of failure. This
ends the proof of Lemma 11.6.
-/

noncomputable section
namespace SearchToDecision
open Complexity Filter
open Fintype (card)
namespace RareSets

variable {F : Type} [Field F] [Fintype F]

section
variable {ρ ι : Type} [Fintype ρ] [Fintype ι] [DecidableEq ι] [Nonempty ι] {u : Matrix ρ ι F → ℝ} {w ς κ h δ : ℝ}

/-- A set near the boundary is seen from `κ/h` times as many codes. -/
theorem massOn_T_boundary_le (nonneg : ∀ x, 0 ≤ u x) (κ_pos : 0 < κ) (h_nonneg : 0 ≤ h) {ξ : ℝ} (hξ : 0 ≤ ξ) (j : ℕ)
    (P : Matrix ρ ι F → Prop) :
    massOn (T j (boundary u κ h)) P ≤ ξ + h / κ * ℙ[Y : Matrix ρ ι F, ξ ≤ ℙ[v : ι × ι × F, P (Y * columnOp v)]] := by
  have seen (x x' : Matrix ρ ι F) :
      ind (columnMean u x ≤ h) * (𝔼 v : ι × ι × F, ind (κ < u (x * columnOp v)) * ind (P (x' * columnOp v))) ≤
      ξ + h / κ * ind (ξ ≤ ℙ[v : ι × ι × F, P (x' * columnOp v)]) := by
    simp only [← ind_and, ← pr_eq_ex_ind]
    rw [mul_comm]
    refine mul_ind_le (by positivity) fun low => ?_
    rcases le_total ξ ℙ[v : ι × ι × F, P (x' * columnOp v)] with often | seldom
    · refine le_add_of_nonneg_of_le hξ ((Law.pr_mono _ fun _ => And.left).trans ?_)
      grw [ind_true often, mul_one, ← low]
      exact Law.pr_gt_le _ (fun _ => nonneg _) κ_pos
    · exact le_add_of_le_of_nonneg ((Law.pr_mono _ fun _ => And.right).trans seldom) (by positivity)
  calc massOn (T j (boundary u κ h)) P
      = 𝔼 x, T j (fun x' => ind (κ < u x) * ind (P x')) x * columnMean (fun z => ind (columnMean u z ≤ h)) x := by
        simp only [massOn_T, T_const_mul, boundary, mul_right_comm]
    _ = 𝔼 x, T j (fun x' => ind (columnMean u x ≤ h) *
          (𝔼 v : ι × ι × F, ind (κ < u (x * columnOp v)) * ind (P (x' * columnOp v)))) x := by
        rw [mean_mul_columnMean]
        exact Law.ex_congr _ fun x => by rw [columnMean_T fun x x' => ind (κ < u x) * ind (P x'), T_const_mul]
    _ ≤ 𝔼 x, T j (fun x' => ξ + h / κ * ind (ξ ≤ ℙ[v : ι × ι × F, P (x' * columnOp v)])) x :=
      Law.ex_mono _ fun x => T_mono j (seen x) x
    _ = _ := by rw [mean_T, Law.ex_add, Law.ex_const, Law.ex_const_mul, ← pr_eq_ex_ind]

/-- The boundary with approximate thresholds, which a circuit can estimate. -/
def softBoundary (u : Matrix ρ ι F → ℝ) (κ h δ : ℝ) (x : Matrix ρ ι F) : ℝ :=
  threshold (κ / 2) δ (u x) * columnMean (fun z => 1 - threshold h δ (columnMean u z)) x

/-- The boundary of `u` at the level `κ` has the very small measure `ς`, and is stable. Here `w` is the paper's `1/W`, and `δ`
is the precision of the thresholds. -/
structure StableBoundary (u : Matrix ρ ι F → ℝ) (w ς κ h δ : ℝ) : Prop where
  nonneg : ∀ x, 0 ≤ u x
  bounded : ∀ x, |u x| ≤ 1
  w_pos : 0 < w
  w_le : w ≤ 1 / 2 ^ 20
  ς_pos : 0 < ς
  ς_le : ς ≤ w ^ 50
  δ_pos : 0 < δ
  δ_le_h : δ ≤ h / 2
  δ_le_ς : δ ≤ w ^ 7 * ς
  h_le : h ≤ κ
  ratio : w ^ 51 * h ≤ κ * ς
  mean : 3 * (𝔼 x, u x) ≤ κ * ς
  stable : w * ς / 3 ≤ ℙ[x, 4 * w ≤ T 14 (boundary u κ h) x]

namespace StableBoundary
variable (hu : StableBoundary u w ς κ h δ)
include hu

theorem κ_pos : 0 < κ := by linarith only [hu.δ_pos, hu.δ_le_h, hu.h_le]

theorem w_le_one : w ≤ 1 := by linarith only [hu.w_le]

theorem abs_columnMean_le (x : Matrix ρ ι F) : |columnMean u x| ≤ 1 := Law.abs_ex_le_const _ fun _ => hu.bounded _

theorem δ_le {n : ℕ} (hn : n ≤ 7) : δ ≤ w ^ n * ς := by
  have ς_pos := hu.ς_pos
  grw [hu.δ_le_ς, pow_le_pow_of_le_one hu.w_pos.le hu.w_le_one hn]

theorem δ_le_w : δ ≤ w := by
  grw [hu.δ_le (n := 0) (by decide), pow_zero, one_mul, hu.ς_le, pow_le_of_le_one hu.w_pos.le hu.w_le_one (by decide)]

theorem le_soft (x : Matrix ρ ι F) : boundary u κ h x / 2 ≤ softBoundary u κ h δ x := by
  have δ_le : δ ≤ 1 / 4 := by linarith only [hu.δ_le_w, hu.w_le]
  have high : ind (κ < u x) ≤ 4 / 3 * threshold (κ / 2) δ (u x) :=
    ind_le (by positivity) fun large => by
      linarith only [δ_le, le_threshold (a := κ / 2) hu.δ_pos (hu.bounded x) (by linarith only [large, hu.δ_le_h, hu.h_le])]
  have low (z) : ind (columnMean u z ≤ h) ≤ 3 / 2 * (1 - threshold h δ (columnMean u z)) :=
    ind_le (by linarith only [threshold_le_one h δ (columnMean u z)]) fun small => by
      linarith only [δ_le, threshold_le hu.δ_pos (hu.abs_columnMean_le z) small]
  have low' : columnMean (fun z => ind (columnMean u z ≤ h)) x ≤
      3 / 2 * columnMean (fun z => 1 - threshold h δ (columnMean u z)) x :=
    (Law.ex_mono _ fun _ => low _).trans_eq (Law.ex_const_mul ..)
  grw [boundary, softBoundary, high, low']
  exacts [by linarith only, Law.pr_nonneg ..]

theorem soft_le (x : Matrix ρ ι F) : softBoundary u κ h δ x ≤ δ + boundary u (κ / 2) (2 * h) x := by
  have nonneg : 0 ≤ columnMean (fun z => 1 - threshold h δ (columnMean u z)) x :=
    Law.ex_nonneg _ _ fun _ => sub_nonneg.2 (threshold_le_one ..)
  rcases le_or_gt (u x) (κ / 2) with small | large
  · refine le_add_of_le_of_nonneg (le_trans ?_ (threshold_le hu.δ_pos (hu.bounded x) small)) (boundary_nonneg ..)
    exact mul_le_of_le_one_right (threshold_nonneg ..) (Law.ex_le_const _ fun _ => sub_le_self 1 (threshold_nonneg ..))
  have low (z) : 1 - threshold h δ (columnMean u z) ≤ δ + ind (columnMean u z ≤ 2 * h) := by
    by_cases small : columnMean u z ≤ 2 * h
    · linarith only [ind_true small, hu.δ_pos, threshold_nonneg h δ (columnMean u z)]
    · have above : h + δ ≤ columnMean u z := by linarith only [not_le.1 small, hu.δ_le_h, hu.δ_pos]
      linarith only [ind_false small, le_threshold hu.δ_pos (hu.abs_columnMean_le z) above]
  grw [softBoundary, boundary, ind_true large, threshold_le_one (κ / 2), one_mul, one_mul]
  exact (Law.ex_mono _ fun _ => low _).trans_eq (by rw [Law.ex_add, Law.ex_const, columnMean])

/-- The soft boundary and its neighborhood meet the hypotheses of Lemma 11.4. -/
theorem nearRareSet : NearRareSet 14 w ς (fun x => threshold w δ (T 14 (softBoundary u κ h δ) x)) (softBoundary u κ h δ) := by
  have nonneg (x) : 0 ≤ softBoundary u κ h δ x := by linarith only [hu.le_soft x, boundary_nonneg u κ h x]
  have le_one (x) : softBoundary u κ h δ x ≤ 1 := mul_le_one₀ (threshold_le_one ..)
    (Law.ex_nonneg _ _ fun _ => sub_nonneg.2 (threshold_le_one ..))
    (Law.ex_le_const _ fun _ => sub_le_self 1 (threshold_nonneg ..))
  have bounded := abs_T_le 14 fun x => (abs_of_nonneg (nonneg x)).trans_le (le_one x)
  refine ⟨hu.w_pos, hu.w_le, hu.ς_pos, hu.ς_le, fun _ => threshold_nonneg .., fun _ => threshold_le_one .., nonneg, le_one, ?rare,
    ?frequent, fun x away => (threshold_le hu.δ_pos (bounded x) away.le).trans (hu.δ_le (by decide))⟩
  case rare =>
    have markov : 𝔼 x, boundary u (κ / 2) (2 * h) x ≤ 2 / 3 * ς :=
      (Law.ex_mono _ fun _ => mul_le_of_le_one_right (ind_nonneg _) (Law.pr_le_one ..)).trans <|
        (Law.pr_gt_le _ (φ := fun x => u x) hu.nonneg (half_pos hu.κ_pos)).trans
          ((div_le_iff₀ (half_pos hu.κ_pos)).2 (by linarith only [hu.mean]))
    have ς_pos := hu.ς_pos
    grw [Law.ex_mono _ hu.soft_le, Law.ex_add, Law.ex_const, markov, hu.δ_le (n := 1) (by decide), pow_one, hu.w_le]
    linarith only [ς_pos]
  case frequent =>
    have detects : ℙ[x, 4 * w ≤ T 14 (boundary u κ h) x] ≤ 𝔼 x, 2 * threshold w δ (T 14 (softBoundary u κ h δ) x) :=
      Law.pr_le_ex _ (fun _ => by positivity) fun x near => by
        have half := (T_div_const 14 _ x 2).ge.trans (T_mono 14 hu.le_soft x)
        linarith only [le_threshold (a := w) hu.δ_pos (bounded x) (by linarith only [half, near, hu.δ_le_w]), hu.δ_le_w, hu.w_le]
    rw [Law.ex_const_mul] at detects
    have pos := mul_pos hu.w_pos hu.ς_pos
    linarith only [detects, hu.stable, mul_le_mul_of_nonneg_right hu.w_le pos.le, pos]

/-- A set on which the neighborhood of the boundary has noticeable mass is seen from a fraction `w⁵⁸` of all codes, however
small `ς` is. -/
theorem seen_from_many {ξ : ℝ} (ξ_nonneg : 0 ≤ ξ) (ξ_le : ξ ≤ δ) {j : ℕ} {P : Matrix ρ ι F → Prop}
    (mass : w ^ 5 * ς ≤ massOn (T j fun x => threshold w δ (T 14 (softBoundary u κ h δ) x)) P) :
    w ^ 58 ≤ ℙ[Y : Matrix ρ ι F, ξ ≤ ℙ[v : ι × ι × F, P (Y * columnOp v)]] := by
  have w_pos := hu.w_pos
  have ς_pos := hu.ς_pos
  have near := hu.nearRareSet
  have below (x) : w * threshold w δ (T 14 (softBoundary u κ h δ) x) ≤ δ + T 14 (boundary u (κ / 2) (2 * h)) x := by
    rcases le_total (T 14 (softBoundary u κ h δ) x) w with away | close
    · grw [← T_nonneg 14 (boundary_nonneg u _ _) x, add_zero, mul_le_of_le_one_left (by positivity) hu.w_le_one]
      exact threshold_le hu.δ_pos (abs_T_le 14 (fun x => (abs_of_nonneg (near.b_nonneg x)).trans_le (near.b_le_one x)) x) away
    · grw [threshold_le_one, mul_one, close, T_mono 14 hu.soft_le x, T_add_fun, T_const]
  have on_boundary : w * (w ^ 5 * ς) ≤ δ + massOn (T (j + 14) (boundary u (κ / 2) (2 * h))) P := by
    have hits_le_one := T_le_const j fun z => ind_le_one (P z)
    grw [mass, T_add, massOn_T, massOn_T, ← Law.ex_const_mul]
    calc _ ≤ 𝔼 x, (δ + T 14 (boundary u (κ / 2) (2 * h)) x * T j (fun z => ind (P z)) x) := Law.ex_mono _ fun x => by
          grw [← mul_assoc, below x, add_mul, mul_le_of_le_one_right hu.δ_pos.le (hits_le_one x)]
      _ = _ := by rw [Law.ex_add, Law.ex_const]
  have seen := massOn_T_boundary_le (h := 2 * h) hu.nonneg (half_pos hu.κ_pos) (by linarith only [hu.δ_pos, hu.δ_le_h]) ξ_nonneg
    (j + 14) P
  have π_nonneg := Law.pr_nonneg (unif _) fun Y : Matrix ρ ι F => ξ ≤ ℙ[v : ι × ι × F, P (Y * columnOp v)]
  generalize ℙ[Y : Matrix ρ ι F, ξ ≤ ℙ[v : ι × ι × F, P (Y * columnOp v)]] = share at seen π_nonneg ⊢
  have ratio : w ^ 51 * (2 * h / (κ / 2)) ≤ 4 * ς := by
    rw [← mul_div_assoc, div_le_iff₀ (half_pos hu.κ_pos)]
    linarith only [hu.ratio]
  generalize 2 * h / (κ / 2) = gain at seen ratio
  have large : 4 * (w ^ 7 * ς) ≤ gain * share := by
    have small : w ^ 6 * ς * w ≤ w ^ 6 * ς * (1 / 6) := by gcongr; linarith only [hu.w_le]
    linarith only [on_boundary, seen, ξ_le, hu.δ_le_ς, small]
  refine le_of_mul_le_mul_left ?_ (by positivity : 0 < 4 * ς)
  calc 4 * ς * w ^ 58 = w ^ 51 * (4 * (w ^ 7 * ς)) := by ring
    _ ≤ 4 * ς * share := by grw [large, ← mul_assoc, ratio]

end StableBoundary
end

variable (F) in
/-- An invariant with a stable boundary gives one that fails to be uniform one operation away from a fraction `W⁻⁵⁸` of the
codes. -/
theorem oftenNotUniform_of_boundary [Bits F] (hq : 4 ≤ card F) (ω : ℕ) : ∃ c : ℕ, ∀ᶠ W : ℕ in atTop,
    ∀ (X : Setting F) (u : X.Mat → ℝ) (B : Finset X.Col) (H : ℕ) (s ς κ h : ℝ), 1 ≤ s → X.Invariant u B s → B.card ≤ H →
      StableBoundary u (1 / W) ς κ h ((1 / W) ^ ω) → X.OftenNotUniform H (W ^ c * s) 58 c W := by
  obtain ⟨c, not_uniform⟩ := not_uniform_near_rare_set F hq ω (m := 14) (by decide)
  refine ⟨c + (ω * 3 + 1) * 2, ?_⟩
  filter_upwards [not_uniform, eventually_ge_atTop 7000] with W not_uniform W_large X u B H s ς κ h hs hu few stable
  have W_large' : (7000 : ℝ) ≤ W := by exact_mod_cast W_large
  have W_ge : (1 : ℝ) ≤ W := by linarith only [W_large']
  have w_pos := stable.w_pos
  have w_le : (1 / W : ℝ) ≤ 1 := div_le_self zero_le_one W_ge
  have δ_le := stable.δ_le_w.trans w_le
  -- The soft boundary and its neighborhood are invariants.
  obtain ⟨C, C_eq⟩ : ∃ C, 1000 / ((1 / W : ℝ) ^ ω) ^ 3 = C := ⟨_, rfl⟩
  obtain ⟨C_ge, C_le⟩ : 1 ≤ C ∧ 7 * C ≤ (W : ℝ) ^ (ω * 3 + 1) := by
    rw [← C_eq, ← pow_mul, one_div_pow, div_div_eq_mul_div, div_one, pow_succ]
    have := one_le_pow₀ (n := ω * 3) W_ge
    generalize (W : ℝ) ^ (ω * 3) = V at this
    constructor <;> nlinarith only [this, W_large']
  have s_le : s ≤ C * s := le_mul_of_one_le_left (by linarith only [hs]) C_ge
  have s_le' : C * s ≤ C * (C * s) := le_mul_of_one_le_left (by linarith only [hs, s_le]) C_ge
  have C_le' : C ≤ C * s := le_mul_of_one_le_right (by linarith only [C_ge]) hs
  have hb : X.Invariant (softBoundary u κ h ((1 / W) ^ ω)) B (5 * (C * s)) :=
    ((hu.threshold hs _ stable.δ_pos δ_le).mul
      (hu.columnMean.one_sub_threshold (by linarith only [hs]) _ stable.δ_pos δ_le).columnMean).mono
      (by rw [C_eq]; linarith only [hs, s_le, C_le'])
  have ha := ((hb.T 14).threshold (by linarith only [hs, s_le]) (1 / W) stable.δ_pos δ_le).mono (t := 6 * (C * (C * s)))
    (by rw [C_eq]; linarith only [s_le', C_le'])
  obtain ⟨J, _, f, n, R, count, loss, hf, widths, reaches⟩ :=
    not_uniform X _ _ B _ ς ha (hb.mono (by linarith only [hs, s_le, s_le']))
      stable.nearRareSet (by simpa only [pow_zero, one_mul] using stable.δ_le (Nat.zero_le _))
  -- One member of the family of Lemma 11.4 fails on a noticeable share of the mass.
  obtain ⟨j, mass⟩ := reaches.exists_mass
  have nonneg := T_nonneg j stable.nearRareSet.a_nonneg
  have total := (stable.nearRareSet.frequent.trans mass).trans
    (mul_le_mul_of_nonneg_right (show _ ≤ (W : ℝ) by exact_mod_cast loss) (massOn_nonneg nonneg _))
  have W_pos := one_pos.trans_le W_ge
  obtain ⟨i, fails⟩ := exists_le_massOn nonneg (mul_pos (pow_pos w_pos 5) stable.ς_pos) (pow_pos W_pos 2)
    (le_of_mul_le_mul_left (le_of_eq_of_le (by field_simp) total) W_pos) (by exact_mod_cast count)
  -- That member is the witness.
  have ξ_le {e} (he : e ≤ c + (ω * 3 + 1) * 2) := pow_le_pow_of_le_one w_pos.le w_le he
  refine ⟨f i, B, n i, (hf i).mono ?_, few, (widths i).trans (Nat.pow_le_pow_right (by omega) (by omega)), ?_⟩
  · calc _ ≤ (7 * C) ^ 2 * s := by linarith only [hs, s_le, s_le']
      _ ≤ W ^ ((ω * 3 + 1) * 2) * s := by grw [C_le, ← pow_mul]
      _ ≤ _ := by gcongr; omega
  · simp only [← one_div_pow]
    refine (stable.seen_from_many (by positivity) (ξ_le (by omega)) fails).trans (Law.pr_mono _ fun Y often => often.trans ?_)
    exact Law.pr_mono _ fun v not holds => not (uniformAt_mono holds (by positivity) (ξ_le (by omega)))

end RareSets

end SearchToDecision
