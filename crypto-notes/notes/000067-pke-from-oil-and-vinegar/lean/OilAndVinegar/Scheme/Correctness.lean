import OilAndVinegar.Operators.Tiles

/-!
# The scheme always decrypts correctly (Section 6.4)

The two operators commute, so the mosaic cancels. Alice is left with the bit times the identity, plus two noise matrices
whose rank the operators have kept low.
-/

noncomputable section
namespace OilAndVinegar.Scheme
open Complexity Cryptography Filter Matrix

variable {F : Type} [Field F]

/-- **The mosaic cancels.** Here `B` is what Bob adds for his bit. -/
theorem mosaic_cancels {S T S' T' : Type} [Fintype S] [Fintype T] [Fintype S'] [Fintype T'] (fA : Operator F S T)
    (fB : Operator F S' T') (X E : Tiled F S S') (E' : Tiled F T S') (B : Tiled F T T') :
    acrossTiles fB (insideTiles fA X + E') + B - insideTiles fA (acrossTiles fB (X + E)) =
      B + (acrossTiles fB E' - insideTiles fA (acrossTiles fB E)) := by
  rw [acrossTiles_add, acrossTiles_add, insideTiles_add, insideTiles_acrossTiles fA fB X]
  abel

/-- If the rank of the noise is below half the side, then the rank of the sum determines the bit. -/
theorem rank_determines_bit {R : Type} [Fintype R] [DecidableEq R] {noise : Matrix R R F} {side : ℕ}
    (h : Fintype.card R = side) (low : 2 * noise.rank < side) (b : F2) :
    (if 2 * ((if b = 0 then 0 else 1) + noise).rank < side then 0 else 1) = b := by
  rcases F2.eq_zero_or_one b with rfl | rfl
  · simp [low]
  · have nearly_full := rank_le_rank_add_add_rank 1 noise
    rw [rank_one, h] at nearly_full
    rw [ite_eq_right one_ne_zero, ite_eq_right (by omega)]

theorem rank_crop_le {G : Type} [Fintype G] {s t : ℕ} (h : t ≤ s) (U : Tiled F (Fin s) G) : (crop h U).rank ≤ U.rank :=
  rank_submatrix_le U (Prod.map (Fin.castLE h) id) (Prod.map (Fin.castLE h) id)

variable [Fintype F] {ops : Operators F} {M : Mosaics F}

/-- The operators multiply the ranks of the two noise matrices by at most 6 and 36. -/
theorem correct_of_low_rank {ℓ : ℕ}
    (low : ∀ E ∈ (M.noise ℓ).support, 2 * (6 + 36) * E.rank < ops.t ℓ * ops.t (M.grid ℓ)) :
    PerfectlyCorrect (scheme ops M ℓ) := by
  simp only [PerfectlyCorrect, scheme, Law.bind_eq, Law.pure_eq, Law.mem_support_bind, Law.support_pure,
    Finset.mem_singleton]
  rintro _ ⟨fA, -, Y, -, E, hE, E', hE', rfl⟩ b _ ⟨fB, -, rfl⟩
  simp only [mosaic_cancels]
  refine congrArg some (rank_determines_bit (by simp) ?_ b)
  have bob := rank_acrossTiles_le fB (crop (ops.t_le ℓ) E')
  have bob' := rank_acrossTiles_le fB E
  have alice := rank_insideTiles_le fA (acrossTiles fB E)
  have both := rank_sub_le (acrossTiles fB (crop (ops.t_le ℓ) E')) (insideTiles fA (acrossTiles fB E))
  linarith [low E hE, low E' hE', rank_crop_le (ops.t_le ℓ) E']

/-- **Correctness.** The side of what Alice holds is at least `36 (ℓ m) ^ (1 - c₀)`, which is above 144 times the rank
of the noise. -/
theorem correct [Coded F] [Bits F] {γ c₀ : ℝ} (hops : ops.Suitable γ c₀) (hM : M.Suitable γ c₀)
    (large : ∀ᶠ ℓ in atTop, ℓ ≤ M.grid ℓ) : ∀ᶠ ℓ in atTop, PerfectlyCorrect (scheme ops M ℓ) := by
  have grows : Tendsto M.grid atTop atTop := tendsto_atTop_mono' _ large tendsto_id
  filter_upwards [hM.low_rank, hops.shrink_little, grows.eventually hops.shrink_little] with ℓ low alice bob
  have side : 36 * (ℓ * M.grid ℓ : ℝ) ^ (1 - c₀) ≤ ops.t ℓ * ops.t (M.grid ℓ) := calc
    _ = 6 * (ℓ : ℝ) ^ (1 - c₀) * (6 * (M.grid ℓ : ℝ) ^ (1 - c₀)) := by
      rw [Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
      ring
    _ ≤ _ := by gcongr
  refine correct_of_low_rank fun E hE => Nat.cast_lt (α := ℝ).1 ?_
  push_cast
  linarith [low E hE, Nat.cast_nonneg (α := ℝ) E.rank]

end OilAndVinegar.Scheme
