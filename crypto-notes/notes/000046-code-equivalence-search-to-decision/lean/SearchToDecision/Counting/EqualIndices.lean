import SearchToDecision.Counting.NeighborVariance
import SearchToDecision.Counting.SignedShifts
import SearchToDecision.Counting.Count
import SearchToDecision.Analysis.NoiseSpectrum

/-!
# A signed term is not small

Its mean square is a constant share of the variance of the invariant. This completes part (a) of the proof of Lemma 11.12. We
prove it on average over the indices, for the codes without a word of low weight. By symmetry it then holds for every index.
-/

noncomputable section
namespace SearchToDecision
open Complexity Filter Matrix MonomialMap
open Fintype (card)

theorem variance_le_of_eq_off {α : Type} (μ : Law α) {f g : α → ℝ} {bad : α → Prop} (f_le : ∀ a, |f a| ≤ 1)
    (g_le : ∀ a, |g a| ≤ 1) (same : ∀ a, ¬bad a → f a = g a) : μ.variance f ≤ μ.variance g + 4 * μ.pr bad := by
  classical
  refine (μ.variance_le_ex_sub_sq f (μ.ex g)).trans ?_
  rw [Law.variance, Law.pr_eq, ← Law.ex_const_mul, ← Law.ex_add]
  refine μ.ex_mono fun a => ?_
  by_cases h : bad a
  · grw [ite_eq_left h, ← sq_abs, abs_sub_le_two (f_le a) (μ.abs_ex_le_const g_le)]
    linarith [sq_nonneg (g a - μ.ex g)]
  · simp [h, same a h]

section
variable {F E ρ ι : Type} [Field F] [Fintype F] [Fintype E] [Fintype ρ] [Fintype ι] {u : Matrix ρ ι F → ℝ}

/-- A word that is not of low weight contains a constant fraction of the indices in its support. -/
theorem le_pr_index_in_support [DecidableEq F] [Nonempty ι] {g : ℕ} (g_pos : 0 < g) {v : ι → F} (heavy : ¬LowWeight g v) :
    (1 / g : ℝ) ^ card E ≤ ℙ[ν : Index F E ι, ∀ i, v (ν i).1 ≠ 0] := by
  rw [pr_unif_forall fun x : ι × Fˣ => v x.1 ≠ 0, pr_unif_fst fun c => v c ≠ 0, pr_unif]
  gcongr ?_ ^ _
  field_simp
  exact_mod_cast (not_le.1 heavy).le

/-- The mean over the neighbors, set to zero when the columns of `D` are dependent. -/
def fullNeighborMean (u : Matrix ρ ι F → ℝ) (Y : Matrix ρ ι F) (x : Matrix ρ E F × Matrix E ι F) : ℝ :=
  if x.1.rank = card E then neighborMean u Y x.1 x.2 else 0

omit [Fintype ι] in
theorem abs_fullNeighborMean_le (bound : ∀ Y, |u Y| ≤ 1) (Y) (x : Matrix ρ E F × Matrix E ι F) :
    |fullNeighborMean u Y x| ≤ 1 := by
  unfold fullNeighborMean
  split
  · exact abs_neighborMean_le _ _ _ bound
  · simp

theorem mean_sq_signedShift_le [DecidableEq ι] (bound : ∀ Y, |u Y| ≤ 1) (α : Fˣ) (Y : Matrix ρ ι F) (ν : Index F E ι) :
    𝔼 x, signedShift α Y ν (fullNeighborMean u Y) x ^ 2 ≤
      jointMoment (signedTerm α u) (fun _ : Fin 2 => ν) Y + 2 * ℙ[D : Matrix ρ E F, D.rank ≠ card E] := by
  have near (D V) : |signedShift α Y ν (fullNeighborMean u Y) (D, V) - signedTerm α u ν Y D V| ≤
      𝔼 S : E → Bool, if (D - Y * (ν.rescale α S).select).rank ≠ card E then 1 else 0 := Law.abs_ex_sub_le _ fun S => by
    rw [← mul_sub, abs_mul, abs_subsetSign, one_mul]
    by_cases full : (D - Y * (ν.rescale α S).select).rank = card E
    · simp [fullNeighborMean, indexTerm, full]
    · simpa [fullNeighborMean, indexTerm, full] using abs_neighborMean_le _ _ _ bound
  have small (x) : |signedShift α Y ν (fullNeighborMean u Y) x| ≤ 1 :=
    Law.abs_ex_le_const _ fun S => abs_mul_le_one (abs_subsetSign S).le (abs_fullNeighborMean_le bound Y _)
  have squares (D V) := sq_le_sq_add_abs_sub (small (D, V)) (signedTerm α u ν Y D V)
  grw [ex_unif_pair, Law.pr_eq, squares, near]
  simp only [Law.ex_add, Law.ex_const, Law.ex_const_mul, jointMoment, Fin.prod_univ_two, sq, Law.ex_comm _ (unif (E → Bool)),
    mean_sub_right _ fun D : Matrix ρ E F => if D.rank ≠ card E then 1 else 0, le_rfl]

end

variable (F : Type) [Field F] [Fintype F] [Bits F] (A : ℕ)

/-- **Equal indices.** -/
theorem equal_moment_ge (E : Type) [Fintype E] [Nonempty E] {α : Fˣ} (hα : α ≠ 1) : ∃ c > 0, ∀ h a : ℕ, ∀ᶠ X in large F A,
    ∀ (u : X.Mat → ℝ) (B : Finset X.Col) (s : ℝ), X.Invariant u B s → B.card ≤ h → 1 / X.N ^ a ≤ Var u →
      ∀ ν : Index F E X.Col, ν.Valid B → c * Var u ≤ 𝔼 Y, jointMoment (signedTerm α u) (fun _ : Fin 2 => ν) Y := by
  classical
  obtain ⟨c, c_pos, keeps⟩ := signedShift_keeps_variance E hα
  obtain ⟨g, g_pos, noLight⟩ := large_lowWeight F A
  obtain ⟨p, p_pos, hp⟩ : ∃ p : ℝ, 0 < p ∧ p = (1 / g : ℝ) ^ card E / 2 := ⟨_, by positivity, rfl⟩
  obtain ⟨c', c'_pos, hc'⟩ : ∃ c' : ℝ, 0 < c' ∧ 1 / (Nat.card (Matrix E E F) : ℝ) = c' :=
    ⟨_, one_div_pos.2 (Nat.cast_pos.2 Nat.card_pos), rfl⟩
  have pc : 0 < p * c := mul_pos p_pos c_pos
  refine ⟨p * c * c' / 4, by positivity, fun h a => ?_⟩
  filter_upwards [noLight (a + 1), large_negligible F A ((card F : ℝ) ^ card E) (a + 1), large_valid F A E h p_pos,
    large_fits F A (card E), large_le_length F A ((6 * (p * c) + 2) / (p * c * c' / 4))]
    with X noLight negligible valid fits long u B s hu few noticeable ν₀ valid₀
  have : X.Fits E := fits _ (by omega)
  have errors : (6 * (p * c) + 2) * (1 / X.N ^ (a + 1)) ≤ p * c * c' / 4 * Var u :=
    calc _ = (6 * (p * c) + 2) / X.N * (1 / X.N ^ a) := by ring
      _ ≤ _ := by grw [noticeable, (div_le_comm₀ (by positivity) (by positivity)).1 long]
  have dependent : ℙ[D : Matrix X.Row E F, D.rank ≠ card E] ≤ 1 / X.N ^ (a + 1) := pr_rank_ne_card_width_le.trans negligible.1
  generalize 1 / (X.N : ℝ) ^ (a + 1) = η at noLight errors dependent
  have η_nonneg : 0 ≤ η := (Law.pr_nonneg _ _).trans dependent
  let shifted (Y : X.Mat) : ℝ :=
    𝔼 ν : Index F E X.Col, (if ν.Valid B then 1 else 0) * 𝔼 x, signedShift α Y ν (fullNeighborMean u Y) x ^ 2
  -- The terms vary with `D`.
  have varies : c' * (Var u / 2) - η ≤ 𝔼 Y, 𝔼 V : Matrix E X.Col F, Var fun D => neighborMean u Y D V := by
    grw [← le_variance_neighborMean hu.rows hu.abs_le, hc', ← half_variance_le u Fintype.card_pos, dependent]
  -- The signs keep a share of this variance.
  have kept (Y : X.Mat) : p * c * (𝔼 V : Matrix E X.Col F, (Var fun D => neighborMean u Y D V) - 4 * η -
      if ∃ m ≠ 0, LowWeight g (m ᵥ* Y) then 1 else 0) ≤ shifted Y := by
    split
    · have small : 𝔼 V : Matrix E X.Col F, (Var fun D => neighborMean u Y D V) ≤ 1 :=
        Law.ex_le_const _ fun V => variance_le_one _ fun D => abs_neighborMean_le Y D V hu.abs_le
      exact (mul_nonpos_of_nonneg_of_nonpos pc.le (by linarith)).trans
        (Law.ex_nonneg _ _ fun _ => mul_nonneg (by split <;> simp) (Law.ex_nonneg _ _ fun _ => sq_nonneg _))
    next heavy =>
    refine le_trans ?_ (keeps _ _ Y (fullNeighborMean u Y) B p (fun U D V => ?_) fun m ne => ?_)
    · have close (V : Matrix E X.Col F) := variance_le_of_eq_off (unif _) (fun D => abs_neighborMean_le Y D V hu.abs_le)
        (fun D => abs_fullNeighborMean_le hu.abs_le Y (D, V)) fun D full => (ite_eq_left (not_not.1 full)).symm
      grw [close, dependent, Law.ex_add]
      simp
    · simp only [fullNeighborMean, rank_mul_unit]
      split
      exacts [neighborMean_mul_unit hu.rows ‹_› U Y V, rfl]
    · refine le_trans ?_ (Law.le_pr_and _ _ _)
      linarith [valid B few, le_pr_index_in_support (E := E) g_pos fun light => heavy ⟨m, ne, light⟩]
  -- All valid indices are alike.
  have alike : 𝔼 Y, shifted Y ≤ 𝔼 Y, jointMoment (signedTerm α u) (fun _ : Fin 2 => ν₀) Y + 2 * η := by
    have each {ν : Index F E X.Col} (valid : ν.Valid B) : 𝔼 Y, 𝔼 x, signedShift α Y ν (fullNeighborMean u Y) x ^ 2 ≤
        𝔼 Y, jointMoment (signedTerm α u) (fun _ : Fin 2 => ν₀) Y + 2 * η := by
      obtain ⟨g, hg, rfl⟩ := Index.exists_smul_eq valid₀ valid
      grw [mean_sq_signedShift_le hu.abs_le, dependent, Law.ex_add, Law.ex_const]
      exact add_le_add_left ((hu.family α).mean_jointMoment_smul hg fun _ => ν₀).le _
    refine (Law.ex_comm ..).trans_le (Law.ex_le_const _ fun ν => ?_)
    rw [Law.ex_const_mul]
    split
    · exact (one_mul _).trans_le (each ‹_›)
    · exact (zero_mul _).trans_le ((Law.ex_nonneg _ _ fun _ => Law.ex_nonneg _ _ fun _ => sq_nonneg _).trans (each valid₀))
  have total := (Law.ex_mono (unif _) kept).trans alike
  grw [Law.ex_const_mul, Law.ex_sub, Law.ex_sub, Law.ex_const, ← Law.pr_eq, ← varies, noLight.2] at total
  linarith

end SearchToDecision
