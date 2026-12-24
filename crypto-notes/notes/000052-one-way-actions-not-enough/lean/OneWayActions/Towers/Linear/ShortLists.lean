import OneWayActions.Towers.ShortLists
import OneWayActions.Towers.Linear.Fair
import OneWayActions.Towers.Linear.FourthMoment

/-!
# Linear hashes have short lists

This is Lemma 7.2. A vote for a hash value is an opinion on the value of every combination `x` of the rows of the voter's
key. Let `f x` be the mean opinion of the voters whose keys contain `x`. A vector's share in the sample is essentially a
Fourier coefficient of `f`, restricted to the row space of the long hash. And the large coefficients of the restriction come
from the few large coefficients of `f`.
-/

noncomputable section
namespace OneWayActions
open Matrix Classical AddChar ComplexConjugate
open Fintype (card)

variable {F ι : Type} [Field F] {ρ m : ℕ}

/-! ## A key that contains a given row -/

/-- The matrix `V`, adjusted so that the combination `ξ` of its rows is `x`. -/
def plantRow (ξ : Fin ρ → F) (x : ι → F) (V : Matrix (Fin ρ) ι F) : Matrix (Fin ρ) ι F :=
  V + vecMulVec (Classical.epsilon fun e => ξ ⬝ᵥ e = 1) (x - ξ ᵥ* V)

theorem vecMul_plantRow {ξ : Fin ρ → F} (ne : ξ ≠ 0) (x : ι → F) (V : Matrix (Fin ρ) ι F) : ξ ᵥ* plantRow ξ x V = x := by
  obtain ⟨i, nonzero⟩ : ∃ i, ξ i ≠ 0 := Function.ne_iff.1 ne
  have dual := Classical.epsilon_spec (p := fun e => ξ ⬝ᵥ e = 1) ⟨Pi.single i (ξ i)⁻¹, by simp [nonzero]⟩
  rw [plantRow, vecMul_add, vecMul_vecMulVec, dual, one_smul, add_sub_cancel]

theorem plantRow_mul (ξ : Fin ρ → F) (a : Fin m → F) (R : Matrix (Fin ρ) (Fin m) F) (W : Matrix (Fin m) ι F) :
    plantRow ξ a R * W = plantRow ξ (a ᵥ* W) (R * W) := by
  rw [plantRow, plantRow, Matrix.add_mul, vecMulVec_mul, sub_vecMul, vecMul_vecMul]

variable [Fintype F]

/-- Planting a uniform row in a uniform matrix gives a uniform matrix. -/
theorem law_plantRow (ξ : Fin ρ → F) :
    law (fun p : (Fin m → F) × Matrix (Fin ρ) (Fin m) F => plantRow ξ p.1 p.2) = unif _ := by
  refine law_of_surjective (AddMonoidHom.mk' (fun p : (Fin m → F) × Matrix (Fin ρ) (Fin m) F => plantRow ξ p.1 p.2)
    fun p p' => ?_) fun R => ⟨(ξ ᵥ* R, R), ?_⟩
  · ext i j
    simp only [plantRow, Prod.fst_add, Prod.snd_add, vecMul_add, Matrix.add_apply, vecMulVec_apply, Pi.sub_apply,
      Pi.add_apply]
    ring
  · ext i j
    simp [plantRow, vecMulVec_apply]

/-! ## Shares are Fourier coefficients -/

variable (ψ : AddChar F ℂ) (Φ : Matrix (Fin ρ) ι F → Law (Option (Fin ρ → F)))

/-- What the voter with the key `V` says about the combination `ξ` of its rows, as a complex number. -/
def opinion (V : Matrix (Fin ρ) ι F) (ξ : Fin ρ → F) : ℂ := (Φ V).cex fun vote => vote.elim 0 fun v => ψ.dot v ξ

theorem norm_opinion_le (V : Matrix (Fin ρ) ι F) (ξ : Fin ρ → F) : ‖opinion ψ Φ V ξ‖ ≤ 1 :=
  norm_cex_le_one _ fun vote => by cases vote <;> simp

/-- What the voter says about the row `x`, once that is planted in its key `V`. -/
def opinionOn (x : ι → F) (V : Matrix (Fin ρ) ι F) : ℂ := (unif (Fin ρ → F)).cex fun ξ => opinion ψ Φ (plantRow ξ x V) ξ

theorem norm_opinionOn_le (x : ι → F) (V : Matrix (Fin ρ) ι F) : ‖opinionOn ψ Φ x V‖ ≤ 1 :=
  norm_cex_le_one _ fun _ => norm_opinion_le ψ Φ _ _

/-- The mean opinion on `x` in the whole vote, which is the paper's `f`. -/
def meanOpinion [Fintype ι] (x : ι → F) : ℂ := (unif _).cex (opinionOn ψ Φ x)

/-- The mean opinion in the sample on the combination `a` of the rows of `W`, which is the paper's `f'`. -/
def sampleOpinion (W : Matrix (Fin m) ι F) (a : Fin m → F) : ℂ := (combineRows ρ W).cex (opinionOn ψ Φ (a ᵥ* W))

/-- The two are usually close, since the sample is fair even when one combination of the rows is held fixed. -/
theorem pr_sampleOpinion_far_le [Fintype ι] {δ : ℝ} (pos : 0 < δ) :
    ((unif (Matrix (Fin m) ι F)).pr fun W =>
      δ ^ 2 ≤ (unif _).ex fun a => ‖sampleOpinion ψ Φ W a - meanOpinion ψ Φ (a ᵥ* W)‖ ^ 2) ≤
    card F ^ (ρ + 1) / card F ^ m * 2 ^ 2 / δ ^ 2 := by
  refine (Law.pr_ge_le _ (fun _ => Law.ex_nonneg _ _ fun _ => sq_nonneg _) (by positivity)).trans
    (div_le_div_of_nonneg_right ?_ (sq_nonneg _))
  rw [Law.ex_comm]
  exact Law.ex_le_const _ fun a => ex_combineRows_sq_le a _ (norm_opinionOn_le ψ Φ)

variable {ψ}

/-- The probability of a vote is a Fourier coefficient of the voter's opinions. -/
theorem coeff_opinion (primitive : ψ.IsPrimitive) (V : Matrix (Fin ρ) ι F) (v : Fin ρ → F) :
    coeff (opinion ψ Φ V) (ψ.dot v) = ((Φ V).pr (· = some v) : ℝ) := by
  rw [Law.pr_eq, ← Law.cex_ofReal]
  refine (coeff_cex _ _ _).trans (Law.cex_congr _ fun vote => ?_)
  cases vote with
  | none => simp [coeff_eq_cex]
  | some v' =>
    refine (coeff_addChar (ψ.dot v') _).trans ?_
    by_cases same : v' = v <;> simp [same, primitive.dot_injective.eq_iff]

/-- For `ξ ≠ 0`, one can draw `R` by drawing its combination `a = ξ ᵥ* R` first and planting that. -/
theorem cex_opinion_eq_planted {ξ : Fin ρ → F} (ne : ξ ≠ 0) (W : Matrix (Fin m) ι F) (y : Fin m → F) :
    ((unif (Matrix (Fin ρ) (Fin m) F)).cex fun R => opinion ψ Φ (R * W) ξ * conj (ψ.dot (R *ᵥ y) ξ)) =
      (unif (Fin m → F)).cex fun a => (unif (Matrix (Fin ρ) (Fin m) F)).cex fun R =>
        opinion ψ Φ (plantRow ξ (a ᵥ* W) (R * W)) ξ * conj (ψ.dot y a) := by
  have row (a : Fin m → F) (R : Matrix (Fin ρ) (Fin m) F) : ψ.dot (plantRow ξ a R *ᵥ y) ξ = ψ.dot y a := by
    rw [dot_apply, dotProduct_comm, dotProduct_mulVec, vecMul_plantRow ne, dotProduct_comm, dot_apply]
  conv_lhs => rw [← law_plantRow (m := m) ξ, law_prod]
  simp only [law, Law.cex_bind, Law.cex_map, row, plantRow_mul]

/-- The share in the sample of the class with the long hash `y` is a Fourier coefficient of the sample's mean opinions. The
error comes from the combination `ξ = 0`. -/
theorem share_le_coeff (primitive : ψ.IsPrimitive) (W : Matrix (Fin m) ι F) (y : Fin m → F) :
    ((unif (Matrix (Fin ρ) (Fin m) F)).ex fun R => (Φ (R * W)).pr (· = some (R *ᵥ y))) ≤
      ‖coeff (sampleOpinion ψ Φ W) (ψ.dot y)‖ + 2 / card F ^ ρ := by
  -- Both the share and the coefficient are means over `ξ`.
  let direct (ξ : Fin ρ → F) : ℂ :=
    (unif (Matrix (Fin ρ) (Fin m) F)).cex fun R => opinion ψ Φ (R * W) ξ * conj (ψ.dot (R *ᵥ y) ξ)
  let planted (ξ : Fin ρ → F) : ℂ := (unif (Fin m → F)).cex fun a => (unif (Matrix (Fin ρ) (Fin m) F)).cex fun R =>
    opinion ψ Φ (plantRow ξ (a ᵥ* W) (R * W)) ξ * conj (ψ.dot y a)
  have share : (unif _).cex direct =
      ((unif (Matrix (Fin ρ) (Fin m) F)).ex fun R => (Φ (R * W)).pr (· = some (R *ᵥ y)) : ℝ) := by
    rw [← Law.cex_ofReal]
    simp only [← coeff_opinion Φ primitive, coeff_eq_cex]
    exact Law.cex_comm _ _ _
  have coefficient : (unif _).cex planted = coeff (sampleOpinion ψ Φ W) (ψ.dot y) := by
    rw [coeff_eq_cex, Law.cex_comm]
    simp only [Law.cex_mul_const]
    exact Law.cex_congr _ fun a => congrArg (· * _) (Law.cex_comm _ _ _)
  -- Their terms are bounded, and differ only at `ξ = 0`.
  have close (ξ : Fin ρ → F) : ‖direct ξ - planted ξ‖ ≤ if ξ = 0 then 1 + 1 else 0 := by
    split_ifs with zero
    · refine (norm_sub_le _ _).trans (add_le_add (norm_cex_le_one _ fun R => ?_)
        (norm_cex_le_one _ fun a => norm_cex_le_one _ fun R => ?_)) <;> simpa using norm_opinion_le ψ Φ _ ξ
    · exact (norm_eq_zero.2 (sub_eq_zero.2 (cex_opinion_eq_planted Φ zero W y))).le
  have error := ((unif _).norm_cex_le _).trans (Law.ex_mono _ close)
  rw [Law.cex_sub, Law.ex_ite, pr_unif_eq] at error
  rw [← coefficient]
  calc _ = ((unif _).cex direct).re := by rw [share, Complex.ofReal_re]
    _ ≤ ‖(unif _).cex planted‖ + ‖(unif _).cex direct - (unif _).cex planted‖ :=
        (Complex.re_le_norm _).trans (norm_le_norm_add_norm_sub' _ _)
    _ ≤ _ := add_le_add le_rfl (error.trans_eq (by simp [div_eq_inv_mul, one_add_one_eq_two]))

/-- **Lemma 7.2.** A winner is unlisted only if the restriction of the mean opinions has a new large coefficient, or the
opinions in the sample are far from the true ones. -/
theorem hasShortLists_linearHash [Fintype ι] {θ μ : ℝ} (pos : 0 < θ) (rows : 2 / card F ^ ρ ≤ θ / 2) (μ_pos : 0 < μ)
    (le_one : μ ≤ 1) (m : ℕ) : (linearHash F ι ρ).HasShortLists (linearHash F ι m) (combineRows ρ) θ (1 / μ)
      ((μ + (4 / μ) ^ 2 * (card F ^ 4 / card F ^ m)) / (θ / 4) ^ 4 +
        card F ^ (ρ + 1) / card F ^ m * 2 ^ 2 / (θ / 4) ^ 2) := by
  intro Φ
  obtain ⟨ψ, primitive⟩ := exists_isPrimitive F
  have quarter : 0 < θ / 4 := by positivity
  obtain ⟨Λ, short, newCoefficient⟩ := exists_list_of_large_coeffs primitive (f := meanOpinion ψ Φ)
    (fun x => norm_cex_le_one _ (norm_opinionOn_le ψ Φ x)) μ_pos le_one quarter m
  refine ⟨Λ, short, (Law.pr_le_add _ fun W ⟨u, wins, new⟩ => ?_).trans
    (add_le_add newCoefficient (pr_sampleOpinion_far_le ψ Φ quarter))⟩
  have large : θ ≤ ‖coeff (sampleOpinion ψ Φ W) (ψ.dot (W *ᵥ u))‖ + 2 / card F ^ ρ :=
    (wins.trans_eq (by simp only [mulVec_mulVec]; rfl)).trans (share_le_coeff Φ primitive W (W *ᵥ u))
  rcases le_or_gt (θ / 4) ‖coeff (fun a => meanOpinion ψ Φ (a ᵥ* W)) (ψ.dot (W *ᵥ u))‖ with big | little
  · exact .inl ⟨_, big, fun z mem same => new ⟨z, mem, same⟩⟩
  · have far : θ / 4 ≤ ‖coeff (fun a => sampleOpinion ψ Φ W a - meanOpinion ψ Φ (a ᵥ* W)) (ψ.dot (W *ᵥ u))‖ := by
      rw [coeff_sub]
      exact le_trans (by linarith) (norm_sub_norm_le _ _)
    exact .inr ((pow_le_pow_left₀ quarter.le (far.trans (norm_coeff_le _ _)) 2).trans (Law.ex_sq_le _ _))

end OneWayActions
