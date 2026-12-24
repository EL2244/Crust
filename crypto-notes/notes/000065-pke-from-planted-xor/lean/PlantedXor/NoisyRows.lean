import PlantedXor.FreshNoise.UniformMatrices
import PlantedXor.IdentityFactor.Decomposition
import Shared.LinearAlgebra.GrowthTactic

/-!
# Noisy sums of rows look uniform (Theorem 10.1)

The four steps of the proof are put together here.

1. `decomposition`: every family is a linear function of a short key, up to an error of low rank.
2. `top_up`: the error can be given the law of a noise matrix.
3. `garbling`: so there is a code whose noisy codewords look uniform.
4. `uniform_matrices`: this code turns the planted XOR of short strings into a noisy sum of uniform matrices.

The conditions on the sizes are circular, since the key must be short compared with the matrices and grows with them. They
can be met because its number of digits grows only as a power of the logarithm of theirs.
-/

noncomputable section
namespace PlantedXor
open Complexity Cryptography Filter Shared

/-- A power of the logarithm is eventually below any fixed fraction. -/
theorem polylog_eventually_le {f : ℕ → ℕ} (hf : PolylogBounded f) (c : ℕ) : ∀ᶠ l in atTop, c * f l ≤ l := by growth

theorem lt_longest {D l : ℕ} {α : Type} [Setting D α] (admissible : l < 3 * (D * longest α)) (w : ℕ) (le : 3 * (D * w) ≤ l) :
    w < longest α := Nat.lt_of_mul_lt_mul_left (a := D) (by omega)

/-- **Planted XOR makes its own substitute for LPN.** There is a code whose noisy codewords look uniform, for noise of
relative rank `q ^ (-g)`. The length of its words has a number of digits proportional to `l`, and for its dimension that
number is only a power of `log l`. -/
theorem exists_noisyCode (D g : ℕ) : ∃ κ : ℕ → ℕ, PolylogBounded κ ∧ ∀ᶠ l in atTop, ∀ (α : Type) [Setting D α],
    l < 3 * (D * longest α) → HasNoisyCode α (l / (16 * D)) l (κ l) (l - g) := by
  obtain ⟨c, decomposes⟩ := decomposition D
  -- The key of a decomposition with the relative error `q ^ (-g')`, the plaintext, and the error of a gate.
  let key (l g' : ℕ) := (Nat.clog 2 (l + 1) + g' + 2) ^ c
  let plaintext (l : ℕ) := key l (g + 22) + 16 + 6
  let g₂ (l : ℕ) := g + D * plaintext l + 6
  refine ⟨fun l => D * plaintext l + key l (g₂ l) + 6, by dsimp only [g₂, plaintext, key]; fun_prop, ?_⟩
  have slow : PolylogBounded fun l => key l (g + 22) + key l (g₂ l) + g₂ l + D + 22 := by
    dsimp only [g₂, plaintext, key]
    fun_prop
  filter_upwards [polylog_eventually_le slow 4] with l room α _ admissible
  have bits := Nat.le_pow_clog one_lt_two (l + 1)
  have members : 16 * D * (l / (16 * D)) ≤ l := Nat.mul_div_le _ _
  have spare : 16 * (D * (l / (16 * D))) ≤ l := by rwa [← mul_assoc]
  have gap : g₂ l = g + D * plaintext l + 6 := rfl
  have inputs : AllDecomposable α (l / (16 * D)) (l + 1) (key l (g + 22)) (l + 1 - (g + 22)) :=
    decomposes _ _ _ _ bits (by omega) (show key l (g + 22) ≤ _ by omega) α admissible
  have gates : AllDecomposable α (l / (16 * D)) l (key l (g₂ l)) (l - g₂ l) :=
    decomposes _ _ _ _ (by omega) members (show key l (g₂ l) ≤ _ by omega) α admissible.le
  have errors := top_up inputs (by rw [mul_assoc, mul_add_one]; omega) (lt_longest admissible _ (by omega))
  exact garbling errors gates (by omega) (show l - g₂ l + D * plaintext l + 6 ≤ _ by omega)
    (lt_longest admissible (plaintext l) (by omega)).le

/-- **Theorem 10.1,** as a sequence of hybrids. The matrices have `l` digits. The array may have as few as `q ^ (l / c)`
rows, each with as many as `q ^ (l / 16 D)` matrices, and the noise may have relative rank as low as `q ^ (-g)`.
The assumption is needed for strings with up to `l / 3 D` digits. -/
theorem noisyRows_alike (D c g : ℕ) (pos : 0 < c) : ∀ᶠ l in atTop, ∀ (α : Type) [Setting D α] (n J m t r : α → ℕ),
    l < 3 * (D * longest α) → PTime code n → PTime code J → PTime code m → PTime code t → PTime code r →
    (∀ᶠ a in large α, n a ≤ q a ^ l ∧ m a ≤ q a ^ (l / (16 * D)) ∧ q a ^ (l / c) ≤ J a ∧ (∀ w, summands w a ≤ t a) ∧
      2 * t a ≤ J a ∧ q a ^ (l - g) ≤ r a) →
    (fun a => noisyRows (n a) (J a) (m a) (t a) (r a)) ≈ₕ fun _ => unif _ := by
  obtain ⟨κ, slow, noisyCode⟩ := exists_noisyCode D (g + 2)
  have short : ∀ᶠ l in atTop, c * (D * (κ l + 3) + 1) ≤ l := polylog_eventually_le (by fun_prop) c
  have short' : ∀ᶠ l in atTop, 3 * (D * (κ l + 2)) ≤ l := polylog_eventually_le (by fun_prop) 3
  filter_upwards [noisyCode, short, short', eventually_ge_atTop (g + 2)]
    with l noisyCode short short' big α _ n J m t r admissible hn hJ hm ht hr sizes
  refine uniform_matrices (noisyCode α admissible) (lt_longest admissible _ short') hn hJ hm ht hr ?_
  filter_upwards [sizes] with a ⟨side, members, rows, weight, half, rank⟩
  exact ⟨side, members, (q_pow_le a ((Nat.le_div_iff_mul_le pos).2 (by rwa [mul_comm]))).trans rows, weight _, half,
    (q_pow_le a (by omega)).trans rank⟩

end PlantedXor
