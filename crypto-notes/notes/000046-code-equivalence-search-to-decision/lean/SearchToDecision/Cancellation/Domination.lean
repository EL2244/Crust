import SearchToDecision.Cancellation.LevelInequality

/-!
# Domination (Lemma 11.9)

The operator `T` multiplies the Fourier coefficient at a matrix of rank `j` by `q^(-j)`. So `T f` is a sum of eigenfunctions of
low level and a small remainder, and the level inequality applies to its derivatives: the Fourier weight of `T f` near `Y` is
rarely on a frequency for which `Y` is exceptional.
-/

noncomputable section
namespace SearchToDecision.Cancellation
open Matrix ComplexConjugate
open Fintype (card)

variable {F ρ ι : Type} [Field F] [Fintype F] [Fintype ρ] [DecidableEq ρ] [Fintype ι]

/-- The eigenvalue of `T` at the frequency `Ξ`. -/
theorem cex_χ_rankOne (Ξ : Matrix ρ ι F) :
    ((unif (Step F ρ ι)).cex fun s => χ (pair Ξ (rankOne s))) = ((1 / (card F : ℝ) ^ Ξ.rank : ℝ) : ℂ) := by
  classical
  have adjoint (d v) : pair Ξ (rankOne (d, v)) = pair (Ξ *ᵥ v) d := by
    simp only [pair_matrix, pair_vector, rankOne_apply, mulVec, dotProduct, Finset.sum_mul, mul_assoc, mul_comm (d _)]
  have inner (v : ι → F) : ((unif (ρ → F)).cex fun d => χ (pair Ξ (rankOne (d, v)))) =
      ((if Ξ.mulVecLin.rangeRestrict v = 0 then 1 else 0 : ℝ) : ℂ) := by
    have zero : Ξ.mulVecLin.rangeRestrict v = 0 ↔ Ξ *ᵥ v = 0 := Subtype.ext_iff
    simp only [adjoint]
    rw [cex_χ_pair]
    by_cases h : Ξ *ᵥ v = 0 <;> simp only [zero, h, ite_true, ite_false, Complex.ofReal_one, Complex.ofReal_zero]
  rw [cex_step, Law.cex_comm, Law.cex_congr _ inner, Law.cex_ofReal,
    mean_surjective Ξ.mulVecLin.rangeRestrict (map_add _) Ξ.mulVecLin.surjective_rangeRestrict fun x => if x = 0 then 1 else 0,
    ← Law.pr_eq, ← Law.mass_def, mass_unif', Module.natCard_eq_pow_finrank (K := F), Nat.card_eq_fintype_card, Nat.cast_pow]
  rfl

variable [DecidableEq ι] (m : ℕ → ℝ) (f : Matrix ρ ι F → ℝ)

/-- The function `f` with its Fourier coefficients at the matrices of rank `j` multiplied by `m j`. -/
def byRank (Y : Matrix ρ ι F) : ℝ := ∑ Ξ : Matrix ρ ι F, m Ξ.rank * (fourier f Ξ * χ (pair Ξ Y)).re

theorem byRank_one : byRank (fun _ => 1) f = f := funext fun Y => by
  simp only [byRank, one_mul, ← Complex.re_sum, fourier_inversion, Complex.ofReal_re]

theorem T_byRank : T 1 (byRank m f) = byRank (fun j => m j / (card F : ℝ) ^ j) f := funext fun Y => by
  simp only [T_one_eq, byRank, Law.ex_sum, Law.ex_const_mul]
  refine Finset.sum_congr rfl fun Ξ _ => ?_
  simp only [map_add, AddChar.map_add_eq_mul, ← mul_assoc]
  rw [← Law.re_cex, Law.cex_const_mul, cex_χ_rankOne, Complex.re_mul_ofReal]
  ring

theorem mean_sq_byRank_le {m : ℕ → ℝ} {C : ℝ} (bound : ∀ j, m j ^ 2 ≤ C) : 𝔼 Y, byRank m f Y ^ 2 ≤ C * 𝔼 Y, f Y ^ 2 := by
  have term (Ξ : Matrix ρ ι F) : 𝔼 Y, byRank m f Y * (m Ξ.rank * (fourier f Ξ * χ (pair Ξ Y)).re) ≤
      (C * fourierWeight f Ξ + fourierWeight (byRank m f) Ξ) / 2 := calc
    _ = (m Ξ.rank * fourier f Ξ * conj (fourier (byRank m f) Ξ)).re := by
      rw [fourier.eq_1 (byRank m f), Law.conj_cex, ← Law.cex_const_mul, Law.re_cex]
      refine Law.ex_congr _ fun Y => ?_
      rw [← Complex.re_ofReal_mul, ← Complex.re_ofReal_mul, map_mul, Complex.conj_conj, Complex.conj_ofReal]
      exact congrArg _ (by ring)
    _ ≤ |m Ξ.rank| * ‖fourier f Ξ‖ * ‖fourier (byRank m f) Ξ‖ := (Complex.re_le_norm _).trans_eq (by simp)
    _ ≤ _ := by
      unfold fourierWeight
      linarith [sq_nonneg (|m Ξ.rank| * ‖fourier f Ξ‖ - ‖fourier (byRank m f) Ξ‖),
        mul_le_mul_of_nonneg_right ((sq_abs _).trans_le (bound Ξ.rank)) (sq_nonneg ‖fourier f Ξ‖)]
  have total := Finset.sum_le_sum fun Ξ (_ : Ξ ∈ Finset.univ) => term Ξ
  rw [← Finset.sum_div, Finset.sum_add_distrib, ← Finset.mul_sum, sum_fourierWeight, sum_fourierWeight, ← Law.ex_sum] at total
  simp only [← Finset.mul_sum, ← byRank.eq_1, ← sq] at total
  linarith

variable [DecidableEq F] {w : Step F ρ ι → Matrix ρ ι F → ℝ}

variable (w) in
/-- The Fourier weight of `u` near `Y` at the frequencies `b ≠ 0` for which `Y` lies in `w b`, on average over `Y`. -/
def weightOn (u : Matrix ρ ι F → ℝ) : ℝ := ∑ b ∈ Finset.univ.erase 0, 𝔼 Y, ‖derivative u Y b‖ ^ 2 * w b Y

theorem weightOn_le_localVariance (w1 : ∀ b Y, w b Y ≤ 1) (u : Matrix ρ ι F → ℝ) :
    weightOn w u ≤ 𝔼 Y, localVariance (.id _) u Y := by
  rw [weightOn, ← Law.ex_sum]
  refine Law.ex_mono _ fun Y => ?_
  rw [localVariance, variance_eq_sum_fourierWeight]
  exact Finset.sum_le_sum fun b _ => mul_le_of_le_one_right (sq_nonneg _) (w1 b Y)

theorem weightOn_sum_le (w0 : ∀ b Y, 0 ≤ w b Y) (S : Finset ℕ) (G : ℕ → Matrix ρ ι F → ℝ) :
    weightOn w (fun Y => ∑ j ∈ S, G j Y) ≤ S.card * ∑ j ∈ S, weightOn w (G j) := by
  simp only [weightOn]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_le_sum fun b _ => ?_
  rw [← Law.ex_sum, ← Law.ex_const_mul]
  refine Law.ex_mono _ fun Y => ?_
  have := w0 b Y
  unfold derivative
  grw [← Finset.sum_mul, ← mul_assoc, fourier_sum, norm_sum_le, sq_sum_le_card_mul_sum_sq]

/-- **Lemma 11.9 (domination).** Let `Q = q^J`. If each `w b` is very small given any `J` frequencies that include `b`, then
these sets carry at most `1/Q` of the local Fourier weight of `T f`. -/
theorem domination (hq : 4 ≤ card F) {J : ℕ} {Q ε : ℝ} (hQ : Q = (card F : ℝ) ^ J) (hε : ε ≤ (1 / (20 * Q ^ 4)) ^ 2 ^ J)
    (w0 : ∀ b Y, 0 ≤ w b Y) (w1 : ∀ b Y, w b Y ≤ 1) (small : ∀ σ : List _, σ.length ≤ J → ∀ b ∈ σ, SmallGiven σ ε (w b))
    (bounded : 𝔼 Y, f Y ^ 2 ≤ 1) : weightOn w (T 1 f) ≤ 1 / Q := by
  have q1 : (1 : ℝ) ≤ card F := by exact_mod_cast Fintype.card_pos
  have Q1 : 1 ≤ Q := hQ ▸ one_le_pow₀ q1
  -- Split `T f` by the rank of the frequency. Each part but the last is an eigenfunction, and the last is small.
  let G (j : ℕ) := byRank (fun r => if min r J = j then 1 / (card F : ℝ) ^ r else 0) f
  have decomposition : T 1 f = fun Y => ∑ j ∈ Finset.range (J + 1), G j Y := by
    refine (congrArg _ (byRank_one f).symm).trans ((T_byRank _ f).trans (funext fun Y => ?_))
    simp only [G, byRank]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun Ξ _ => ?_
    rw [← Finset.sum_mul, Finset.sum_ite_eq, ite_eq_left (Finset.mem_range.2 (by omega))]
  have norm (j) : 𝔼 Y, G j Y ^ 2 ≤ (1 / (card F : ℝ) ^ j) ^ 2 := by
    refine (mean_sq_byRank_le f fun r => ?_).trans (mul_le_of_le_one_right (sq_nonneg _) bounded)
    split_ifs with h
    · grw [← show j ≤ r by omega]
    · simp [sq_nonneg]
  have eigen {j} (lt : j < J) (Y) : (card F : ℝ) ^ j * walk (.id _) (G j) Y = G j Y := by
    rw [show walk (.id _) (G j) Y = T 1 (G j) Y from (T_one_eq _ Y).symm, T_byRank, byRank, Finset.mul_sum]
    refine Finset.sum_congr rfl fun Ξ _ => ?_
    by_cases h : min Ξ.rank J = j
    · rw [← mul_assoc, ← show Ξ.rank = j by omega, mul_div_cancel₀ _ (by positivity)]
    · simp only [h, ite_false, zero_div, zero_mul, mul_zero]
  -- So each part has little weight on the sets: that of level 0 is constant, and the others obey the level inequality.
  have piece (j) (hj : j ∈ Finset.range (J + 1)) : weightOn w (G j) ≤ (1 / Q) ^ 2 := by
    rcases (Finset.mem_range_succ_iff.1 hj).eq_or_lt with rfl | lt
    · grw [weightOn_le_localVariance w1, mean_localVariance_le, norm, hQ]
    rcases j with _ | j
    · have constant := add_eq_of_walk_eq (L := .id _) (G := G 0) (by simpa only [pow_zero, one_mul] using eigen lt)
      refine (weightOn_le_localVariance w1 _).trans ?_
      simp only [localVariance, constant, Law.variance_const, Law.ex_const, sq_nonneg]
    have y1 : 1 / (20 * Q ^ 4) ≤ 1 := by grw [← Q1]; norm_num
    have avoids (b : Step F ρ ι) := level_inequality (σ := [b]) (j := j) (w0 b) (w1 b) (y := 1 / (20 * Q ^ 4)) (by positivity)
      (hε.trans (pow_le_pow_of_le_one (by positivity) y1 (Nat.pow_le_pow_right two_pos (by omega))))
      fun τ hτ => small _ (by rw [List.length_append, hτ]; exact lt.le) b (by simp)
    have unit : 𝔼 Y, G (j + 1) Y ^ 2 ≤ 1 := by grw [norm, ← q1]; simp
    have below : (card F : ℝ) ^ j ≤ Q := hQ ▸ pow_le_pow_right₀ q1 (by omega)
    calc weightOn w (G (j + 1)) ≤ 20 * (1 / (20 * Q ^ 4)) * ((card F : ℝ) ^ j) ^ 2 * 𝔼 Y, G (j + 1) Y ^ 2 :=
          sum_derivative_le (L := .id _) avoids (by positivity) (fun _ _ => rfl) (eigen lt)
      _ ≤ 20 * (1 / (20 * Q ^ 4)) * Q ^ 2 := by grw [unit, below, mul_one]
      _ = _ := by field
  have few : (J + 1 : ℝ) ^ 2 ≤ Q := calc
    (J + 1 : ℝ) ^ 2 ≤ (2 ^ J) ^ 2 := by gcongr; exact mod_cast Nat.lt_two_pow_self
    _ = 4 ^ J := by rw [pow_right_comm]; norm_num
    _ ≤ Q := by rw [hQ]; gcongr; exact mod_cast hq
  calc weightOn w (T 1 f) ≤ (Finset.range (J + 1)).card * ∑ _j ∈ Finset.range (J + 1), (1 / Q) ^ 2 := by
        grw [decomposition, weightOn_sum_le w0, Finset.sum_le_sum piece]
    _ = (J + 1) ^ 2 * (1 / Q) ^ 2 := by simp [sq, mul_assoc]
    _ ≤ Q * (1 / Q) ^ 2 := by gcongr
    _ = _ := by field

end SearchToDecision.Cancellation
