import Shared.Algebra.Polynomial.Lagrange
import Shared.Algebra.Fields.Existence
import Shared.Algebra.Hamming
import Shared.Probability.Uniform
import Shared.Probability.Fourier.Definitions

/-! # Small-bias sample spaces

The powering construction of Alon, Goldreich, Håstad and Peralta stretches two elements `x, y` of an extension `K` of `F` to the
word `φ (x ^ i * y)`, `i < n`, where `φ` is any nonzero linear form on `K`, such as one coordinate. A linear test of this word
is `φ (p(x) * y)` for a polynomial `p`, and so is uniform unless `x` is a root of `p`. -/

open Finset Matrix Polynomial

namespace SmallBias

variable {F K : Type*} [Field F] [Field K]

/-- The powering generator, on the seed `z = (x, y)`. -/
def powering [Algebra F K] (φ : K →ₗ[F] F) (n : ℕ) (z : K × K) : Fin n → F := fun i => φ (z.1 ^ (i : ℕ) * z.2)

variable [Fintype K] {n : ℕ}

/-- A nonzero linear test of the generator is zero with some probability `ρ ≤ (n - 1) / |K|`, and otherwise uniform. -/
theorem ex_powering [Finite F] [Algebra F K] {φ : K →ₗ[F] F} (hφ : φ ≠ 0) {a : Fin n → F} (ha : a ≠ 0) :
    ∃ ρ : ℝ, 0 ≤ ρ ∧ ρ ≤ (n - 1) / Fintype.card K ∧ ∀ ψ : F → ℝ,
      ((law (powering φ n)).ex fun s => ψ (a ⬝ᵥ s)) = ρ * ψ 0 + (1 - ρ) * (unif F).ex ψ := by
  classical
  obtain ⟨j, hj⟩ := Function.ne_iff.1 ha
  obtain ⟨w, hw⟩ : ∃ w, φ w ≠ 0 := not_forall.1 fun h => hφ (LinearMap.ext h)
  let p := (degreeLTEquiv K n).symm fun i => algebraMap F K (a i)
  have hp : p.1 ≠ 0 := fun h => hj <| (algebraMap F K).injective <| by
    have := congrFun ((degreeLTEquiv K n).apply_symm_apply fun i => algebraMap F K (a i)) j
    rw [← this, degreeLTEquiv_apply]
    exact (congrArg (coeff · j) h).trans (by simp)
  have test (x y : K) : a ⬝ᵥ powering φ n (x, y) = φ (p.1.eval x * y) := by
    rw [eval_degreeLTEquiv_symm, sum_mul, map_sum]
    exact sum_congr rfl fun i _ => by rw [mul_assoc, ← Algebra.smul_def, φ.map_smul]; rfl
  have uniform {c : K} (hc : c ≠ 0) : (law fun y => φ (c * y)) = unif F :=
    law_of_surjective (AddMonoidHom.mk' (fun y => φ (c * y)) fun y y' => by rw [mul_add, map_add]) fun b =>
      ⟨c⁻¹ * (b / φ w) • w, show φ _ = b by rw [mul_inv_cancel_left₀ hc, φ.map_smul, smul_eq_mul, div_mul_cancel₀ _ hw]⟩
  refine ⟨(unif K).pr fun x => p.1.eval x = 0, Law.pr_nonneg _ _, ?_, fun ψ => ?_⟩
  · have roots : (#{x : K | p.1.eval x = 0} + 1 : ℝ) ≤ n := by
      exact_mod_cast Nat.succ_le_of_lt ((card_filter_eval_eq_zero_le hp univ).trans_lt (natDegree_lt_of_mem_degreeLT p.2 hp))
    rw [pr_unif]
    exact div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
  · rw [ex_law, ex_unif_pair, ← Law.ex_ite]
    refine Law.ex_congr _ fun x => ?_
    simp only [test]
    split_ifs with h
    · simp only [h, zero_mul, map_zero, Law.ex_const]
    · exact ex_unif_comp (uniform h) ψ

/-- Over `F₂` the powering generator has bias at most `(n - 1) / |K|`. -/
theorem smallBias_powering [Algebra (ZMod 2) K] {φ : K →ₗ[ZMod 2] ZMod 2} (hφ : φ ≠ 0) (n : ℕ) :
    (law (powering φ n)).SmallBias ((n - 1) / Fintype.card K) := by
  intro a ha
  obtain ⟨ρ, h0, h1, h⟩ := ex_powering hφ ha
  have s0 : bitSign (0 : ZMod 2) = 1 := ite_eq_right (by decide)
  have s1 : bitSign (1 : ZMod 2) = -1 := ite_eq_left (by decide)
  rw [Law.bias, h bitSign, ex_unif_F2, s0, s1]
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-- A seed of `2 m` bits gives `n` bits with bias at most `(n - 1) / 2 ^ m`. -/
theorem exists_generator (n : ℕ) {m : ℕ} (hm : m ≠ 0) :
    ∃ g : (Fin (2 * m) → ZMod 2) → Fin n → ZMod 2, (law g).SmallBias ((n - 1) / 2 ^ m) := by
  obtain ⟨K, _, _, _, hK⟩ := FiniteField.exists_extension (K := ZMod 2) hm
  have hcard : Fintype.card K = 2 ^ m := by rw [Module.card_eq_pow_finrank (K := ZMod 2), ZMod.card, hK]
  let b := Module.finBasisOfFinrankEq (ZMod 2) K hK
  let i : Fin m := ⟨0, Nat.pos_of_ne_zero hm⟩
  have hφ : b.coord i ≠ 0 := fun h => by simpa using LinearMap.congr_fun h (b i)
  obtain ⟨e⟩ : Nonempty ((Fin (2 * m) → ZMod 2) ≃ K × K) := Fintype.card_eq.1 (by simp [hcard, two_mul, pow_add])
  refine ⟨fun s => powering (b.coord i) n (e s), ?_⟩
  rw [law_equiv]
  simpa [hcard] using smallBias_powering hφ n

/-- Naor and Naor's composition: if `H` detects any `t` errors and `x` is `ε`-biased, then every nonempty sum of at most `t` bits
of the longer word `x H` has bias at most `ε`. -/
theorem abs_bias_vecMul_le {ι κ : Type*} [Fintype ι] [Fintype κ] {μ : Law (κ → ZMod 2)} {ε : ℝ} (hμ : μ.SmallBias ε) {t : ℕ}
    {H : Matrix κ ι (ZMod 2)} (hH : ∀ e, H *ᵥ e = 0 → hammingNorm e ≤ t → e = 0) {y : ι → ZMod 2} (hy : y ≠ 0)
    (hw : hammingNorm y ≤ t) : |(μ.map (· ᵥ* H)).bias y| ≤ ε := by
  refine le_of_eq_of_le (congrArg _ ?_) (hμ (H *ᵥ y) fun h => hy (hH y h hw))
  rw [Law.bias, Law.ex_map]
  exact Law.ex_congr _ fun x => by rw [dotProduct_comm y, dotProduct_comm _ x, dotProduct_mulVec]

end SmallBias
