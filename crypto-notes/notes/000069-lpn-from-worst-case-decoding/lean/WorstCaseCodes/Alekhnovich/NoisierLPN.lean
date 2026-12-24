import Shared.Cryptography.Noise.FixedWeight
import Shared.Cryptography.Noise.LPN
import Shared.LinearAlgebra.GrowthTactic
import WorstCaseCodes.Definitions

/-!
# More noise, and errors of a fixed weight (Footnote 1)

Adding noise only makes the search problem harder. Independent noise has the weight of its mean with noticeable probability,
so the search problem stays hard at that weight. And search reduces to decision, whatever the distribution of the errors.
-/

noncomputable section
namespace WorstCaseCodes
open Complexity Cryptography Filter NoisyEquations Shared

section
variable {k m S T : ℕ} {τ τ' ε : ℝ} {errors : Law (Str m)}

theorem NoiseAtLeast.mono (noise : NoiseAtLeast τ errors) (le : τ' ≤ τ) : NoiseAtLeast τ' errors :=
  noise.imp (fun ⟨η, above, rest⟩ => ⟨η, le.trans above, rest⟩)
    fun ⟨t, above, rest⟩ => ⟨t, (mul_le_mul_of_nonneg_right le m.cast_nonneg).trans above, rest⟩

theorem NoiseAtLeast.searchHard (noise : NoiseAtLeast τ errors) (hard : (lpn k m τ).SearchHard T ε) (nonneg : 0 ≤ ε)
    (size : S + 2 * m * (k + 1) + k ≤ T) : SearchHard ⟨unif _, unif (Str k), errors⟩ S ((m + 1) * ε) := by
  rcases noise with ⟨η, above, half, rfl⟩ | ⟨t, above, half, rfl⟩
  · exact (lpn_search_mono hard le_rfl le_rfl above half size).mono le_rfl (le_mul_of_one_le_left nonneg (by simp))
  refine decoding_of_lpn_at_mean ?_ (by omega)
  rcases m.eq_zero_or_pos with rfl | pos
  · have empty (η : ℝ) : bernoulliBits (Fin 0) η = .pure 0 := Law.pi_of_isEmpty _ _
    simpa only [lpn, empty] using hard.mono (by omega : S ≤ T) le_rfl
  have half : (2 * t : ℝ) ≤ m := by exact_mod_cast half
  exact lpn_search_mono hard le_rfl le_rfl ((le_div_iff₀ (Nat.cast_pos.2 pos)).2 above)
    ((div_le_iff₀ (Nat.cast_pos.2 pos)).2 (by linarith)) size

end

/-- LPN stays hard with any such errors. The number `κ k` of unknowns need only be polynomially related to `k`. -/
theorem LPNHard.noisier {φ : ℝ} (hard : LPNHard φ) (pos : 0 < φ) (κ : ℕ → ℕ) {m : ℕ → ℕ} {errors : ∀ k, Law (Str (m k))}
    (large : ∀ᶠ k in atTop, k ≤ κ k ^ 2) (poly : PolyBounded m)
    (noise : ∀ᶠ k in atTop, NoiseAtLeast ((κ k : ℝ) ^ (-φ)) (errors k)) :
    Polynomially fun k => DecisionHard ⟨unif _, unif (Str (κ k)), errors k⟩ := by
  have low : ∀ᶠ k : ℕ in atTop, (k : ℝ) ^ (-φ) ≤ 1 / 2 - 1 / (k : ℝ) ^ 1 := by growth
  have search := DecisionLPN.search hard (low.mono fun k le => ⟨by positivity, le⟩)
  let All (k S : ℕ) (ε : ℝ) := ∀ m ≤ S, ∀ errors : Law (Str m), NoiseAtLeast ((k : ℝ) ^ (-φ)) errors →
    DecisionHard ⟨unif _, unif (Str k), errors⟩ S ε
  have mono : Monotonic All := fun _ _ _ _ _ all hS hε m hm errors noise => (all m (hm.trans hS) errors noise).mono hS hε
  have all : Polynomially All := by
    refine Level.reduce (L := Polynomially) search (by monotonic) mono 25 ?_
    filter_upwards [eventually_ge_atTop 3] with k three S large _ search m hm errors noise
    have S_pos : (0 : ℝ) < S := Nat.cast_pos.2 (by omega)
    have square : m + 1 ≤ S ^ 2 := by nlinarith
    have size : S ^ 23 + 2 * m * (k + 1) + k ≤ S ^ 25 := by
      linarith [Nat.mul_le_mul hm large, Nat.pow_le_pow_right (by omega : 0 < S) (by norm_num : 2 ≤ 23),
        Nat.mul_le_mul_left (S ^ 23) (Nat.pow_le_pow_left (three.trans large) 2), Nat.le_self_pow two_ne_zero S]
    refine SearchHard.decision ((noise.searchHard (search m (hm.trans (Nat.le_self_pow (by norm_num) S))) (by positivity)
      size).mono le_rfl ?_) (by omega) (by simpa) (by simpa)
    calc _ ≤ (S : ℝ) ^ 2 * (1 / (S : ℝ) ^ 25) := mul_le_mul_of_nonneg_right (by exact_mod_cast square) (by positivity)
      _ = _ := by field_simp
  refine Level.of_reduces (Level.comp all mono large) (.intro_poly (fun k => @mono (κ k)) (by monotonic) poly 1 ?_)
  exact noise.mono fun k noise S _ hm all => by simpa using all _ (by simpa using hm) _ noise

end WorstCaseCodes
