import Shared.LinearAlgebra.GrowthTactic
import WorstCaseCodes.Background.Syndromes
import WorstCaseCodes.Converse.Shuffle
import WorstCaseCodes.Converse.Sparsity
import WorstCaseCodes.Statements

/-!
# The converse (Section 4)

If the assumption fails, then some circuit finds a sparse `u` from `(S + L) u + y`, for a sparse `y` and a uniform symmetric
matrix `S` (Lemma 4.2). If LPN is hard, the circuit cannot tell when `S` is `Vᵀ V + N` instead (Lemma 4.3). But then

    Vᵀ (V u) = (S + L) u + (N u + L u),

so its input can be computed from `V u`. Take `u = L⁻¹ z` for noise `z`, which makes `N u + L u` sparse, and `V = H L`. The
circuit now finds `z` from `H z`, and that is a form of LPN.
-/

noncomputable section
namespace WorstCaseCodes
open Complexity Cryptography Cryptography.Noise Filter Finset Matrix

namespace Gram
variable {ℓ k t S T : ℕ} {τ ε : ℝ} {f : Square ℓ × Str ℓ → Str ℓ}

/-- The probability that `f` finds `u = L⁻¹ z` from `S` and `(S + L) u + (N u + z)`, when `S` is drawn from `matrix N`. -/
def findProb (τ : ℝ) (matrix : Square ℓ → Law (Square ℓ)) (z : Str ℓ) (f : Square ℓ × Str ℓ → Str ℓ) : ℝ :=
  (symmetricNoise ℓ τ).ex fun N => (matrix N).pr fun A =>
    f (A, (A + partialSums ℓ) *ᵥ differences z + (N *ᵥ differences z + z)) = differences z

/-- The matrix `Vᵀ V + N`. -/
def noisyGram (t : ℕ) (N : Square ℓ) : Law (Square ℓ) := (gram ℓ t).map (· + N)

/-- With a uniform `S`, a solver for all errors of weight at most `W` succeeds unless our error is heavier. -/
theorem le_findProb_uniform {D : Law (Square ℓ × Str ℓ → Str ℓ)} {W : ℝ} (pos : 0 < W)
    (solves : ∀ u y : Str ℓ, (hammingNorm u + hammingNorm y : ℝ) ≤ W →
      1 / 6 ≤ (randomSymmetric ℓ).ex fun A => D.pr fun f => f (A, (A + partialSums ℓ) *ᵥ u + y) = u) (z : Str ℓ) :
    1 / 6 - (symmetricNoise ℓ τ).ex (errorWeight z) / W ≤ D.ex (findProb τ (fun _ => randomSymmetric ℓ) z) := by
  unfold findProb
  rw [Law.ex_comm, ← Law.ex_div_const, ← (symmetricNoise ℓ τ).ex_const (1 / 6), ← Law.ex_sub]
  refine Law.ex_mono _ fun N => ?_
  rcases le_total (errorWeight z N) W with light | heavy
  · exact (sub_le_self _ (div_nonneg (errorWeight_nonneg z N) pos.le)).trans ((solves _ _ light).trans_eq (Law.ex_comm ..))
  · exact le_trans (by linarith [(one_le_div pos).2 heavy]) (Law.ex_nonneg _ _ fun _ => Law.pr_nonneg _ _)

/-- Whether a circuit succeeds is an efficient test of `S`, which needs only `N u`. So Lemma 4.3 applies. -/
theorem findProb_uniform_le (hard : (lpn k ℓ τ).DecisionHard T ε) (hf : HasCirc f S) (hk : k ≤ ℓ)
    (size : S + 12 * ℓ ^ 3 ≤ T) {z : Str ℓ} (light : hammingNorm (differences z) ≤ k) :
    findProb τ (fun _ => randomSymmetric ℓ) z f ≤ findProb τ (noisyGram (10 * k + 1)) z f + (ℓ * ε + 4 / 2 ^ k) := by
  have linear : ℓ ≤ ℓ ^ 3 := Nat.le_self_pow (by omega) ℓ
  have square : ℓ * ℓ ≤ ℓ * (ℓ * ℓ) := Nat.mul_le_mul_left ℓ ℓ.le_mul_self
  have p := IsProj.id (α := Square ℓ × Str ℓ)
  have const {Y : Type} [Bits Y] (y : Y) := (IsProj.const (α := Square ℓ × Str ℓ) y).hasCirc (s := 0)
  have matrix := ringCirc_F2.matrixAdd (Fintype.card_fin ℓ).le (Fintype.card_fin ℓ).le (p.fst.hasCirc (s := 0))
    (const (partialSums ℓ))
  have input := ringCirc_F2.addVec (ringCirc_F2.mulVec matrix (const (differences z))) (p.snd.hasCirc (s := 0))
  have test := (hf.comp ((p.fst.hasCirc (s := 0)).prodMk input)).eqTest (const (differences z))
  have alike := gram_add_noise (S := S + 7 * ℓ ^ 3) hard (by linarith [Nat.mul_le_mul_left (ℓ * ℓ) hk])
    (U := {j | differences z j ≠ 0}) light (fun N => N *ᵥ differences z + z) ?_ _ (test.mono ?_)
  · simp only [Law.pr_bind, Law.pr_map, ite_eq_left_iff, zero_ne_one, imp_false, not_not] at alike
    simp only [findProb, noisyGram, Law.pr_map]
    linarith [(abs_le.1 alike).1]
  · refine fun N N' same => congrArg (· + z) (funext fun i => ?_)
    simp only [mulVec, dotProduct]
    refine sum_congr rfl fun j _ => ?_
    by_cases hj : differences z j = 0
    · rw [hj, mul_zero, mul_zero]
    · exact congrArg (· * _) (same i j (mem_filter.2 ⟨mem_univ j, hj⟩))
  · simp only [Fintype.card_fin, len_fun, len_F2]
    linarith

/-- Since `L` is invertible, `V = H L` is uniform. -/
theorem law_mul_partialSums : (law fun H : Matrix (Fin t) (Fin ℓ) F2 => H * partialSums ℓ) = unif _ := by
  refine law_bijective (Finite.injective_iff_bijective.1 fun H H' same => Matrix.ext fun i j => ?_)
  have column := congrArg (fun V => (V *ᵥ differences (Pi.single j 1)) i) same
  simp only [← mulVec_mulVec, partialSums_differences] at column
  simpa using column

/-- With `S = Vᵀ V + N`, success means finding `z` from the syndrome `H z`. -/
theorem findProb_noisyGram_le {χ : Law (Str ℓ)} (hard : Unpredictable (syndromeDecoding t χ) T ε) (hf : HasCirc f S)
    (ht : t ≤ ℓ) (size : S + 10 * ℓ ^ 3 ≤ T) : (χ.ex fun z => findProb τ (noisyGram t) z f) ≤ ε := by
  refine (χ.ex_comm _ _).trans_le (Law.ex_le_const _ fun N => ?_)
  have rows : Fintype.card (Fin t) ≤ ℓ := (Fintype.card_fin t).trans_le ht
  have columns := (Fintype.card_fin ℓ).le
  have p := IsProj.id (α := Matrix (Fin t) (Fin ℓ) F2 × Str t)
  have const (A : Square ℓ) := (IsProj.const (α := Matrix (Fin t) (Fin ℓ) F2 × Str t) A).hasCirc (s := 0)
  have transposed : HasCirc (fun p : Matrix (Fin t) (Fin ℓ) F2 × Str t => p.1ᵀ) 0 :=
    (isProj_matrix fun i j => isProj_entry p.fst j i).hasCirc
  have matrix := ringCirc_F2.matrixAdd columns columns
    (ringCirc_F2.matrixMul columns rows columns transposed (p.fst.hasCirc (s := 0))) (const N)
  have answer := hf.comp (matrix.prodMk (ringCirc_F2.mulVec transposed (p.snd.hasCirc (s := 0))))
  have finder := (ringCirc_F2.mulVec (const (partialSums ℓ)) answer).comp ((ringCirc_F2.matrixMul rows columns columns
    (p.fst.hasCirc (s := 0)) (const (partialSums ℓ))).prodMk (p.snd.hasCirc (s := 0)))
  refine le_trans ?_ (hard _ (finder.mono ?_))
  · refine le_trans (Law.ex_mono _ fun z => ?_) (χ.ex_comm (unif (Matrix (Fin t) (Fin ℓ) F2)) _).le
    rw [noisyGram, gram, ← law_comp law_mul_partialSums]
    refine (unif (Matrix (Fin t) (Fin ℓ) F2)).pr_mono fun H found => ?_
    have input (V : Matrix (Fin t) (Fin ℓ) F2) : (Vᵀ * V + N + partialSums ℓ) *ᵥ differences z + (N *ᵥ differences z + z)
        = Vᵀ *ᵥ (V *ᵥ differences z) := by
      rw [add_assoc _ N, add_mulVec, add_mulVec, partialSums_differences, LinearBits.add_add_cancel_right, mulVec_mulVec]
    dsimp only at found ⊢
    rw [input, ← mulVec_mulVec _ H, partialSums_differences] at found
    rw [found, partialSums_differences]
  · simp only [Fintype.card_fin]
    linarith [Nat.mul_le_mul_left ℓ ht, Nat.mul_le_mul_left ℓ ℓ.le_mul_self]

/-- **The converse at one length.** If circuits of size `S` find every `u` as in Lemma 4.2 up to a weight `W` well above
`(ℓ τ)²`, then LPN with `ℓ` equations is not hard. -/
theorem advantage_of_sparse_solver {D : Law (Square ℓ × Str ℓ → Str ℓ)} {W : ℝ} (small : ∀ f ∈ D.support, HasCirc f S)
    (solves : ∀ u y : Str ℓ, (hammingNorm u + hammingNorm y : ℝ) ≤ W →
      1 / 6 ≤ (randomSymmetric ℓ).ex fun A => D.pr fun f => f (A, (A + partialSums ℓ) *ᵥ u + y) = u)
    (hard : (lpn k ℓ τ).DecisionHard T ε) (h0 : 0 ≤ τ) (h1 : τ ≤ 1) (pos : 0 < W) (hW : W ≤ k) (hk : 13 * k + 2 ≤ ℓ)
    (size : S + 50 * ℓ ^ 5 ≤ T) : 1 / 6 ≤ (3 + 4 * (ℓ * τ)) * (ℓ * τ) / W + (ℓ + 2) * ε + 10 / 2 ^ k := by
  have cube : ℓ ^ 3 ≤ ℓ ^ 5 := Nat.pow_le_pow_right (by omega) (by omega)
  have linear : ℓ ≤ ℓ ^ 5 := Nat.le_self_pow (by omega) ℓ
  have seldom : ((bernoulliBits (Fin ℓ) τ).ex fun z => D.ex (findProb τ (noisyGram (10 * k + 1)) z)) ≤ 2 * (ε + 3 / 2 ^ k) :=
    (Law.ex_comm ..).trans_le <| D.ex_le_const_support fun f hf =>
      findProb_noisyGram_le (syndrome_search_of_lpn hard (by omega) (by omega)) (small f hf) (by omega) le_rfl
  have often (z : Str ℓ) : 1 / 6 - (symmetricNoise ℓ τ).ex (errorWeight z) / W ≤
      D.ex fun f => findProb τ (noisyGram (10 * k + 1)) z f + (ℓ * ε + 4 / 2 ^ k) := by
    rcases le_total (hammingNorm (differences z)) k with light | heavy
    · exact (le_findProb_uniform pos solves z).trans
        (D.ex_mono_support fun f hf => findProb_uniform_le hard (small f hf) (by omega) (by omega) light)
    · have mean : W ≤ (symmetricNoise ℓ τ).ex (errorWeight z) :=
        Law.const_le_ex _ fun N => (hW.trans (Nat.cast_le.2 heavy)).trans (le_add_of_nonneg_right (Nat.cast_nonneg _))
      have hε : 0 ≤ ε := Indist.nonneg hard
      refine le_trans (by linarith [(one_le_div pos).2 mean]) (D.ex_nonneg _ fun f => add_nonneg ?_ (by positivity))
      exact Law.ex_nonneg _ _ fun _ => Law.pr_nonneg _ _
  have average := (bernoulliBits (Fin ℓ) τ).ex_mono often
  simp only [Law.ex_sub, Law.ex_add, Law.ex_const, Law.ex_div_const] at average
  have sparse := div_le_div_of_nonneg_right (ex_errorWeight_le (ℓ := ℓ) h0 h1) pos.le
  simp only [div_eq_mul_inv _ ((2 : ℝ) ^ k)] at seldom average ⊢
  linarith

end Gram

/-- **Theorem 1.3.** We use LPN with `ℓ` equations in `k = ⌊ℓ / 16⌋` unknowns. The condition on `φ` makes `(ℓ τ)²` much
smaller than `ℓ ^ a`. -/
theorem decoding_from_lpn : DecodingFromLPN := by
  intro a φ half low lt hard
  by_contra easy
  have pos : 0 < a := by linarith
  have φ_pos : 0 < φ := by linarith
  obtain ⟨c, solvers⟩ := exists_sparse_solver pos half easy
  have unknowns : Tendsto (fun ℓ : ℕ => ℓ / 16) atTop atTop := by growth
  have size : ∀ᶠ ℓ : ℕ in atTop, ℓ ^ c + 50 * ℓ ^ 5 ≤ (ℓ / 16) ^ (c + 6) := by growth
  have few : ∀ᶠ ℓ : ℕ in atTop, (ℓ : ℝ) ^ a / 4 ≤ (ℓ / 16 : ℕ) := by growth
  have sparse : ∀ᶠ ℓ : ℕ in atTop,
      (3 + 4 * (ℓ * ((ℓ / 16 : ℕ) : ℝ) ^ (-φ))) * (ℓ * ((ℓ / 16 : ℕ) : ℝ) ^ (-φ)) / ((ℓ : ℝ) ^ a / 4) < 1 / 18 := by growth
  have negligible : ∀ᶠ ℓ : ℕ in atTop,
      (ℓ + 2 : ℝ) * (1 / ((ℓ / 16) ^ (c + 6) : ℕ)) < 1 / 18 ∧ (10 : ℝ) / 2 ^ (ℓ / 16) < 1 / 18 := by growth
  refine solvers ?_
  filter_upwards [unknowns.eventually (hard (c + 6)), size, few, sparse, negligible, eventually_ge_atTop 16]
    with ℓ hard size few sparse negligible large
  rintro ⟨D, small, solves⟩
  have rate : ((ℓ / 16 : ℕ) : ℝ) ^ (-φ) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (Nat.one_le_cast.2 (by omega)) (by linarith)
  have weight : 0 < (ℓ : ℝ) ^ a / 4 := div_pos (Real.rpow_pos_of_pos (Nat.cast_pos.2 (by omega)) a) (by norm_num)
  have equations : ℓ ≤ ℓ ^ 5 := Nat.le_self_pow (by omega) ℓ
  have advantage := Gram.advantage_of_sparse_solver small solves (hard ℓ (by omega)) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    rate weight few (by omega) size
  linarith [negligible.1, negligible.2]

end WorstCaseCodes
