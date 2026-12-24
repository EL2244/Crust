import PlantedXor.Noise
import Shared.Complexity.Math.F2
import Shared.Cryptography.Noise.FixedWeight

/-! # The scheme never errs (Section 2)

The array cancels in decryption. What remains is the message times the identity, and `2 t + 1` noise matrices. -/

noncomputable section
namespace PlantedXor
open Complexity Cryptography Finset

variable {n J t r : ℕ} {secret : Law (Str J)}

theorem scheme_gen : (scheme n r secret).gen = (unif (Fin J → Fin J → Square n)).bind fun T =>
    secret.bind fun z => (noisySum r T z).map fun row => (Fin.cons row T, z) := rfl

theorem scheme_enc (T : Fin (J + 1) → Fin J → Square n) (μ : F2) : (scheme n r secret).enc T μ =
    secret.bind fun z' => (noisySum r (fun j i => T i j) z').map fun column => column + Pi.single 0 (μ • 1) := rfl

/-- Alice and Bob both know the sum of the entries where her rows cross his columns, so it drops out. -/
theorem array_cancels (T : Fin J → Fin J → Square n) (z z' : Str J) (E E' : Fin J → Square n) (E₀ message : Square n) :
    ∑ j, z' j • (∑ i, z i • T i j + E j) + E₀ + message + ∑ i, z i • (∑ j, z' j • T i j + E' i) =
      message + (∑ j, z' j • E j + E₀ + ∑ i, z i • E' i) := by
  have crossing : ∑ j, z' j • ∑ i, z i • T i j = ∑ i, z i • ∑ j, z' j • T i j := by
    simp only [smul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => smul_comm _ _ _
  simp only [smul_add, sum_add_distrib, crossing]
  rw [← add_zero (message + _), ← ZModModule.add_self (∑ i, z i • ∑ j, z' j • T i j)]
  abel

theorem rank_sparse_sum_le {z : Str J} {E : Fin J → Square n} (light : hammingNorm z ≤ t) (low : ∀ i, (E i).rank ≤ r) :
    (∑ i, z i • E i).rank ≤ t * r := calc
  _ ≤ ∑ i, (z i • E i).rank := Matrix.rank_sum_le _ _
  _ ≤ ∑ i, if z i ≠ 0 then r else 0 := sum_le_sum fun i _ => by
    obtain h | h := F2.eq_zero_or_one (z i) <;> simp [h, low i]
  _ = hammingNorm z * r := by rw [← sum_filter, sum_const, smul_eq_mul, hammingNorm]
  _ ≤ t * r := by gcongr

/-- Through noise of rank below `n / 2` one can tell the zero matrix from the identity. -/
theorem read_message {N : Square n} (low : 2 * N.rank < n) (μ : F2) :
    (if 2 * (μ • 1 + N).rank < n then 0 else 1) = μ := by
  obtain rfl | rfl := F2.eq_zero_or_one μ
  · rw [zero_smul, zero_add, ite_eq_left low]
  · have high := Matrix.rank_add_le (1 + N) N
    rw [add_add_cancel_right, Matrix.rank_one, Fintype.card_fin] at high
    rw [one_smul, ite_eq_right (by omega)]

/-- Decryption succeeds whenever Alice's row and Bob's column are within rank `r` of sums of `t` lines. -/
theorem decrypts {T : Fin J → Fin J → Square n} {row C : Fin J → Square n} {C₀ : Square n} {z z' : Str J} {μ : F2}
    (low : (4 * t + 2) * r < n) (light : hammingNorm z ≤ t) (light' : hammingNorm z' ≤ t)
    (alice : ∀ j, (row j - ∑ i, z i • T i j).rank ≤ r) (corner : (C₀ - ∑ j, z' j • row j - μ • 1).rank ≤ r)
    (bob : ∀ i, (C i - ∑ j, z' j • T i j).rank ≤ r) : (if 2 * (C₀ + ∑ i, z i • C i).rank < n then 0 else 1) = μ := by
  have cancels := array_cancels T z z' (fun j => row j - ∑ i, z i • T i j) (fun i => C i - ∑ j, z' j • T i j)
    (C₀ - ∑ j, z' j • row j - μ • 1) (μ • 1)
  simp only [add_sub_cancel] at cancels
  rw [show ∑ j, z' j • row j + (C₀ - ∑ j, z' j • row j - μ • 1) + μ • 1 = C₀ by abel] at cancels
  rw [cancels]
  refine read_message ?_ μ
  grw [Matrix.rank_add_le, Matrix.rank_add_le, rank_sparse_sum_le light' alice, corner, rank_sparse_sum_le light bob]
  linarith

/-- **The scheme is perfectly correct** for any law of secrets of weight at most `t`. -/
theorem scheme_correct (light : ∀ z ∈ secret.support, hammingNorm z ≤ t) (low : (4 * t + 2) * r < n) :
    (scheme n r secret).Correct 0 := by
  refine fun μ => Law.ex_le_const_support _ fun keys hkeys => (Law.pr_eq_zero_iff.2 fun C hC => not_not.2 ?_).le
  simp only [scheme_gen, noisySum, Law.mem_support_bind, Law.mem_support_map] at hkeys
  obtain ⟨T, -, z, hz, _, ⟨E, hE, rfl⟩, rfl⟩ := hkeys
  simp only [scheme_enc, noisySum, Law.mem_support_bind, Law.mem_support_map] at hC
  obtain ⟨z', hz', _, ⟨E', hE', rfl⟩, rfl⟩ := hC
  have hE := fun j => rank_le_of_mem_noise (Law.mem_support_pi.1 hE j)
  have hE' := fun i => rank_le_of_mem_noise (Law.mem_support_pi.1 hE' i)
  exact congrArg some (decrypts (T := T) (row := fun j => ∑ i, z i • T i j + E j) low (light z hz) (light z' hz')
    (by simpa using hE) (by simpa [add_assoc] using hE' 0) fun i => by simpa using hE' i.succ)

end PlantedXor
