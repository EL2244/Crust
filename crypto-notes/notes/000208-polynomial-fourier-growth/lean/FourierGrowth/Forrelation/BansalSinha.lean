import FourierGrowth.Forrelation.Advantage
import FourierGrowth.Forrelation.Gap
/-!
# The theorem of Bansal and Sinha

A function that solves ℓ-fold Forrelation has a restriction with large Fourier growth. The paper quotes this theorem in
Section 6.3. The proof here follows the plan of Bansal and Sinha, a product of correlated vectors and integration by
parts, with a grid in place of their Gaussians. It varies only the start of the chain, and so needs only level ℓ, where
they use the levels from ℓ to ℓ(ℓ - 1). It works for all thresholds up to (3/5)^(ℓ - 1), and so covers Forrelation on two
strings too.
-/
namespace FourierGrowth
open Finset Function Filter Forrelation

/-- The sets with one variable in each of `ℓ` strings are among the sets of size `ℓ`. -/
theorem Forrelation.weight_le_levelL1 {ℓ m : ℕ} (f : (Position ℓ m → Bool) → Bool)
    (fixed : Fin ℓ → Complexity.Restriction (Index m)) :
    weight (fun z => plusMinus f (uncurry z)) fixed ≤ Cube.levelL1 (plusMinus (restrict f (uncurry fixed))) ℓ := by
  let graph (a : Fin ℓ → Index m) : Finset (Position ℓ m) := univ.map ⟨fun j => (j, a j), fun _ _ => congrArg Prod.fst⟩
  have injective : Injective graph := fun a b h => funext fun j => by
    obtain ⟨i, -, hi⟩ := mem_map.1 (h ▸ mem_map.2 ⟨j, mem_univ j, rfl⟩ : (j, a j) ∈ graph b)
    obtain ⟨rfl, same⟩ := Prod.mk.inj hi
    exact same.symm
  calc _ = ∑ S ∈ univ.map ⟨graph, injective⟩, |Cube.coeff (plusMinus (restrict f (uncurry fixed))) S| := by
        rw [sum_map]
        refine sum_congr rfl fun a _ => congrArg abs ?_
        rw [Cube.coeff, ← ex_unif_equiv (Equiv.curry (Fin ℓ) (Index m) Bool).symm]
        have character (x : Position ℓ m → Bool) : Cube.chi (graph a) x = ∏ j, bitSign (x (j, a j)) := prod_map _ _ _
        exact Law.ex_congr _ fun x => congrArg _ (character (uncurry x)).symm
    _ ≤ _ := by
        refine sum_le_sum_of_subset_of_nonneg (fun S hS => ?_) fun _ _ _ => abs_nonneg _
        obtain ⟨a, -, rfl⟩ := mem_map.1 hS
        simp [graph, mem_powersetCard]

/-- The two estimates of the advantage, put together: on strings of length N = 2^m, some restriction of a solution has
L_{1,ℓ} = Ω(N^((ℓ - 1)/2)). -/
theorem Forrelation.Admissible.le_levelL1 {k : ℕ} {yes no : ℝ} (h : Admissible (k + 2) yes no) :
    ∃ a > (0 : ℝ), ∀ᶠ m : ℕ in atTop, ∀ (f : (Position (k + 2) m → Bool) → Bool) (B : ℝ), SolvesForrelation yes no f →
      (∀ fixed, Cube.levelL1 (plusMinus (restrict f fixed)) (k + 2) ≤ B) → a * √(2 ^ m) ^ (k + 1) ≤ B := by
  obtain ⟨δ, pos, noticed⟩ := h.exists_advantage
  refine ⟨δ / (6000 * 16000000 ^ (k + 1)), by positivity, noticed.mono fun m noticed f B solves growth => ?_⟩
  have both := (noticed f solves).trans <| advantage_le (abs_entry (m := m)) (by positivity) one_div_sqrt_le_one
    fun fixed => (weight_le_levelL1 f fixed).trans (growth _)
  rw [mul_one_div, div_pow, ← mul_div_assoc, div_mul_eq_mul_div, le_div_iff₀ (by positivity)] at both
  rwa [div_mul_eq_mul_div, div_le_iff₀ (by positivity), mul_comm B]

/-- **Bansal and Sinha.** If a function of n = ℓ 2^m bits solves the problem, and all its restrictions satisfy
L_{1,ℓ} ≤ b^ℓ, then b = Ω(n^((1 - 1/ℓ)/2)). -/
theorem bansal_sinha {ℓ : ℕ} {yes no : ℝ} (h : Admissible ℓ yes no) :
    ∃ c > (0 : ℝ), ∀ᶠ m : ℕ in atTop, ∀ (f : (Position ℓ m → Bool) → Bool) (b : ℝ), 0 ≤ b → SolvesForrelation yes no f →
      (∀ fixed, Cube.levelL1 (plusMinus (restrict f fixed)) ℓ ≤ b ^ ℓ) →
        c * (ℓ * 2 ^ m : ℝ) ^ ((1 - 1 / ℓ) / 2 : ℝ) ≤ b := by
  have strings : (0 : ℝ) < ℓ := Nat.cast_pos.2 (two_pos.trans_le h.strings)
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' h.strings
  obtain ⟨a, pos, large⟩ := h.le_levelL1
  obtain ⟨c, pos, root⟩ : ∃ c > (0 : ℝ), c ^ (k + 2) ≤ a :=
    ⟨_, by positivity, (Real.rpow_inv_natCast_pow pos.le (by omega)).le⟩
  refine ⟨c / (k + 2 : ℕ) ^ ((1 - 1 / (k + 2 : ℕ)) / 2 : ℝ), by positivity,
    large.mono fun m large f b hb solves growth => ?_⟩
  have power : ((2 ^ m : ℝ) ^ ((1 - 1 / (k + 2 : ℕ)) / 2 : ℝ)) ^ (k + 2) = √(2 ^ m) ^ (k + 1) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast (by positivity), ← Real.rpow_mul_natCast (by positivity)]
    exact congrArg _ (by push_cast; field_simp; ring)
  rw [Real.mul_rpow strings.le (by positivity), ← mul_assoc, div_mul_cancel₀ _ (by positivity)]
  refine le_of_pow_le_pow_left₀ (n := k + 2) (by omega) hb ?_
  rw [mul_pow, power]
  exact (mul_le_mul_of_nonneg_right root (by positivity)).trans (large f _ solves growth)

end FourierGrowth
