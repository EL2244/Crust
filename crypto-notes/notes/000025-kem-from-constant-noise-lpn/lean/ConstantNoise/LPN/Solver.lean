import ConstantNoise.Coins.Best
import ConstantNoise.Coins.Search
import ConstantNoise.LPN.Batches
import ConstantNoise.LPN.Column

/-!
# Finding the secret

The secret has three parts. The solver searches for a good batch, and then reads the third part from its coins, piece by
piece. The batch turns this into the second part. The first part is short enough to be found by exhaustive search, from
plain samples.
-/

noncomputable section
namespace ConstantNoise.LPN
open Real
variable {a b k d R B p N m : ℕ}

/-- A toss of the coin of a batch and an equation joins `B` runs, each on a new bucket. -/
def toss (D : Test R k) (B : ℕ) (s : Str (b + k)) (batch : Batch b k) (q : Equation k) : Law Bool :=
  anyOf B ((bucket R s).bind (run D batch q))

/-- An equation for piece `j`, as an equation for the whole third part. Its right side is complemented if true equations
have the lower probability. -/
def onPiece (cut : Fin p × Fin d ≃ Fin k) (flip : F2) (j : Fin p) (q : Equation d) : Equation k :=
  (fun c => if (cut.symm c).1 = j then q.1 (cut.symm c).2 else 0, q.2 + flip)

/-- For each piece, toss the coins of `m` equations and take the value that agrees best with the heads. -/
def readThirdPart (cut : Fin p × Fin d ≃ Fin k) (flip : F2) (m : ℕ) (coin : Equation k → Law Bool) : Law (Str k) :=
  (Law.pi fun j => (collect (headsOnly fun q => coin (onPiece cut flip j q)) m (2 * m)).map bestVector).map
    fun pieces c => pieces (cut.symm c).1 (cut.symm c).2

/-- Once the rest of the secret is known, a sample is a noisy equation for its first part. -/
def readFirstPart (m : ℕ) (s : Str (a + d)) (rest : Str d) : Law (Str a) :=
  (collect ((lpnSample s).map fun x => some (front x.1, errorOf rest (back x.1, x.2))) m (2 * m)).map bestVector

/-- **The solver.** It sees the secret `s` only through samples. -/
def solver (D : Test R k) (B : ℕ) (rule : SearchRule) (cut : Fin p × Fin d ≃ Fin k) (flip : F2) (N m tries : ℕ)
    (s : Str (a + (b + k))) : Law (Str (a + (b + k))) :=
  (search rule (drawBatch (back s) tries) (fun batch => toss D B (back s) batch 0) 1 N).bind fun batch =>
  (readThirdPart cut flip m (toss D B (back s) batch)).bind fun third =>
    let rest := Fin.append (fun l => errorOf third (batch l)) third
    (readFirstPart m s rest).map fun first => Fin.append first rest

theorem reading_error {I : ℝ} (short : d ≤ 168) (many : 1.72e11 ≤ (m : ℝ)) (visible : 2.17e-9 ≤ I) :
    1 - 0.00042 ≤ 1 - exp (0.13863 * d - m * I / 12) - 1e-9 := by
  have short : (d : ℝ) ≤ 168 := by exact_mod_cast short
  have : exp (0.13863 * d - m * I / 12) ≤ 0.000415 :=
    (exp_le_exp.2 (by linarith [mul_le_mul many visible (by norm_num) m.cast_nonneg])).trans
      (show exp (-7.8) ≤ 0.000415 by numerical)
  linarith

/-- The coin of a true equation has the probability `q₁`, and that of a false one `q₀`. -/
theorem third_part_is_read {q₀ q₁ : ℝ} (visible : 2.17e-9 ≤ info q₀ q₁) (cut : Fin p × Fin d ≃ Fin k) (few : p ≤ 24)
    (short : d ≤ 168) (many : 1.72e11 ≤ (m : ℝ)) {z : Str k} {coin : Equation k → Law Bool}
    (coins : ∀ q, (coin q).pr (· = true) = if errorOf z q = 0 then q₁ else q₀) (le₀ : q₀ ≤ 1) (le₁ : q₁ ≤ 1) :
    0.989 ≤ (readThirdPart cut (if q₀ < q₁ then 0 else 1) m coin).pr (· = z) := by
  have error (flip j) (q : Equation d) : errorOf z (onPiece cut flip j q) = q.2 + flip - (fun i => z (cut (j, i))) ⬝ᵥ q.1 := by
    refine congrArg (q.2 + flip - ·) ?_
    rw [dotProduct, ← cut.sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
    simp [onPiece, dotProduct, mul_comm]
  have piece (j) : 1 - 0.00042 ≤ ((collect (headsOnly fun q => coin (onPiece cut (if q₀ < q₁ then 0 else 1) j q)) m (2 * m)).map
      bestVector).pr (· = fun i => z (cut (j, i))) := by
    have ne : q₀ ≠ q₁ := by rintro rfl; norm_num [info] at visible
    have sorted : 2.17e-9 ≤ info (min q₀ q₁) (max q₀ q₁) := by
      rcases le_total q₀ q₁ with h | h
      · rwa [min_eq_left h, max_eq_right h]
      · rwa [min_eq_right h, max_eq_left h, info_comm]
    refine (reading_error short many sorted).trans ((reading_from_coins (Z := .univ) (fun q => ?_) (min_lt_max.2 ne) (by simp)
      ?_).trans (Law.pr_mono _ fun _ => bestVector_eq))
    · rw [coins, error]
      by_cases h : q₀ < q₁
      · rw [ite_eq_left h, min_eq_left h.le, max_eq_right h.le]
        exact if_congr ((by decide : ∀ x y : F2, x + 0 - y = 0 ↔ y = x) _ _) rfl rfl
      · rw [ite_eq_right h, min_eq_right (not_lt.1 h), max_eq_left (not_lt.1 h), ← ite_not]
        exact if_congr ((by decide : ∀ x y : F2, ¬x + 1 - y = 0 ↔ y = x) _ _) rfl rfl
    · rw [min_add_max]
      push_cast
      linarith [mul_le_mul_of_nonneg_left (add_le_add le₀ le₁) m.cast_nonneg]
  rw [readThirdPart, Law.pr_map]
  refine le_trans ?_ (Law.pr_mono _ (E := fun pieces : Fin p → Str d => ∀ j, pieces j = fun i => z (cut (j, i)))
    fun pieces h => funext fun c => by simp [h])
  rw [Law.pr_pi_forall _ fun j x => x = fun i => z (cut (j, i))]
  refine le_trans ?_ (Finset.prod_le_prod₀ (fun _ _ => by norm_num) fun j _ => piece j)
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  exact le_trans (by norm_num) (pow_le_pow_of_le_one (by norm_num) (by norm_num) few)

theorem first_part_is_read (short : a ≤ 168) (many : 1.72e11 ≤ (m : ℝ)) (s : Str (a + d)) :
    1 - 0.00042 ≤ (readFirstPart m s (back s)).pr (· = front s) := by
  have same : ((lpnSample s).map fun x => some (front x.1, errorOf (back s) (back x.1, x.2))) =
      (noiseBit.map some).bind (equationWith (front s)) := Law.ext' fun φ => by
    simp only [lpnSample_eq, sampleOff, equationWith, Law.ex_map, Law.ex_bind, Option.map_some]
    rw [Law.ex_comm]
    refine Law.ex_congr _ fun e => ?_
    simp only [ex_unif_append, errorOf_apply, dotProduct_split, front_append, back_append, dotProduct_comm (front s),
      show ∀ x y : F2, x + y + e + 0 - y = x + e from fun _ _ => by ring, Law.ex_const]
  have mass (e : F2) : (noiseBit.map some).mass (some e) = if e = 1 then 1 / 16 else 1 - 1 / 16 :=
    (Law.mass_map_of_injective _ (Option.some_injective _) e).trans (mass_bernoulliBit (by norm_num) (by norm_num) e)
  rw [readFirstPart, same]
  exact (reading_error short many (by rw [info_of_le] <;> norm_num)).trans ((reading (Z := .univ) (p := 1 / 8) (p' := 15 / 8)
    (by rw [mass, ite_eq_right zero_ne_one]; norm_num) (by rw [mass, ite_eq_left rfl]; norm_num) (by norm_num) (by simp)
    (by push_cast; linarith)).trans (Law.pr_mono _ fun _ => bestVector_eq))

/-- About one batch in 37,000 is good, and the search ends on a good one a little more often than not. -/
theorem good_batch_is_found {q₀ q₁ : ℝ} (visible : Visible q₀ q₁) (le₀ : q₀ ≤ 1) (le₁ : q₁ ≤ 1) (short : b ≤ 163)
    (many : 6.93e12 ≤ (N : ℝ)) {tries : ℕ} (enough : 40 ≤ tries) :
    ∃ rule, ∀ (s : Str (b + k)) (coin : Batch b k → Law Bool), (∀ batch, Good s batch → (coin batch).pr (· = true) = q₁) →
      (∀ batch, ¬Good s batch → (coin batch).pr (· = true) = q₀) →
      0.508 ≤ (search rule (drawBatch s tries) coin 1 N).pr (Good s) := by
  obtain ⟨p₀, p₁, range₀, range₁, hI, close, side₀, side₁⟩ := visible.thresholds le₀ le₁
  have survives : Real.exp (-0.12) ≤ 1 - 0.1128 := by numerical
  obtain ⟨rule, finds⟩ := sequential_search (t := 2.699e-5) (ω := 0) (s := 0.12) (g := 0.1128) (ν := 2.397e-5) (B := 1)
    { range₀, range₁, close, visible := by rw [hI]; norm_num, narrow := by norm_num }
    (by refine { survival := ⟨?_, survives⟩, shares := ?_, credit := ?_, slow := ?_, rate := ?_, short := ?_ } <;> norm_num)
  refine ⟨rule, fun s coin good null => le_trans ?_ (finds _ coin (Good s) (¬Good s ·) N ?_
    (by rw [Law.pr_eq_zero _ fun _ h => h.2 h.1, zero_mul]) (fun c h => by rwa [null c h]) fun c h => by rwa [good c h])⟩
  · have : exp (-(1.97 * 2.397e-5 * info p₀ p₁ * (N * (1 : ℕ)))) ≤ 0.492 :=
      (exp_le_exp.2 (by rw [hI]; push_cast; linarith only [many])).trans (show exp (-0.71) ≤ 0.492 by numerical)
    rw [add_zero, div_self (by norm_num)]
    linarith only [this]
  · refine le_trans ?_ (pr_good_drawBatch s tries)
    calc (2.699e-5 : ℝ) ≤ (15 / 16) ^ 163 * (1 - (3 / 4) ^ 40) := by norm_num
      _ ≤ _ := mul_le_mul (pow_le_pow_of_le_one (by norm_num) (by norm_num) short)
        (sub_le_sub_left (pow_le_pow_of_le_one (by norm_num) (by norm_num) enough) 1) (by norm_num) (by positivity)

/-- **Probability of success**, for every secret. -/
theorem solver_succeeds {D : Test R k} (separates : Separates D B) (cut : Fin p × Fin d ≃ Fin k) {tries : ℕ}
    (sizes : a ≤ 168 ∧ b ≤ 163 ∧ p ≤ 24 ∧ d ≤ 168 ∧ 40 ≤ tries) (searching : 6.93e12 ≤ (N : ℝ)) (many : 1.72e11 ≤ (m : ℝ)) :
    ∃ rule flip, ∀ s : Str (a + (b + k)), 0.502 ≤ (solver D B rule cut flip N m tries s).pr (· = s) := by
  classical
  obtain ⟨q₀, q₁, visible, uniform, samples⟩ := separates
  obtain ⟨ha, hb, hp, hd, enough⟩ := sizes
  have le₀ : q₀ ≤ 1 := uniform ▸ Law.pr_le_one _ _
  have le₁ : q₁ ≤ 1 := samples 0 ▸ Law.pr_le_one _ _
  have coins (s : Str (b + k)) (batch q) :
      (toss D B s batch q).pr (· = true) = if Good s batch ∧ errorOf (back s) q = 0 then q₁ else q₀ := by
    rw [toss, run_eq]
    split_ifs
    exacts [samples _, uniform]
  obtain ⟨rule, finds⟩ := good_batch_is_found (k := k) visible le₀ le₁ hb searching enough
  refine ⟨rule, if q₀ < q₁ then 0 else 1, fun s => le_trans (b := 0.508 * (0.989 * (1 - 0.00042))) (by norm_num) ?_⟩
  refine mul_le_pr_bind (finds (back s) _ (fun batch h => by simp [coins, h]) fun batch h => by simp [coins, h]) (by norm_num)
    fun batch good => ?_
  refine mul_le_pr_bind (third_part_is_read (z := back (back s)) visible.1 cut hp hd many (fun q => by simp [coins, good])
    le₀ le₁) (by norm_num) ?_
  rintro _ rfl
  simp only [show (fun l => errorOf (back (back s)) (batch l)) = front (back s) from funext good, append_front_back]
  exact (first_part_is_read ha many s).trans (Law.pr_mono _ fun _ h => h ▸ append_front_back s)

end ConstantNoise.LPN
