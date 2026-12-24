import RefutingSat.Sparse.MinRank
import RefutingSat.Hints.FromHardness
import PlainMinRank.Main
import MinRankToLPN.Main

/-!
# Sparse formulas (Section 11)

    refutation ─→ noisy parities ─→ long systems ─→ pads ───────────────┐
        ├───────→ the forger's cipher ─→ tree generator ─→ programs ────┼─→ MinRank ─→ LPN, encryption
        └───────→ SAT is hard ─→ the hint problem ─→ hinting circuits ──┘

Only the last row needs the hardness `2 ^ n ^ σ`. Its last two steps also use the tree generator.
The arrows into and out of MinRank are theorems of *Encryption from plain MinRank* and *MinRank implies LPN*.
-/

noncomputable section
namespace RefutingSat
open Cryptography Filter Sparse

variable {model : Model} {a σ β : ℝ}

/-- Any hardness that is at least quasi-polynomial gives the assumption (Refutation) of Section 11. -/
theorem RefutationIsHard.quasiHard {size : ℕ → ℝ → ℝ} (hard : ∀ c, RefutationIsHard model 3 (sparse a) (size c))
    (half : 1 / 2 < a) (large : ∀ c, ∀ᶠ v : ℕ in atTop, (2 ^ v ^ c : ℕ) ≤ size c (2 ^ v)) : QuasiHard := fun c => by
  have few : ∀ᶠ v : ℕ in atTop, (9 * gain v : ℕ) ≤ (v : ℝ) ^ a := by growth
  filter_upwards [(hard c).hard, large c, few] with v hard large few
  refine hard _ _ ?_ large
  rw [sparse, Real.logb_two_two_pow, Nat.cast_pow, Nat.cast_ofNat, pow_add, ← Real.rpow_natCast 2 (9 * gain v)]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le one_le_two few) (by positivity)

/-- Hardness at an exponent `β > 1` gives polynomial hardness, since `2 ^ (log t) ^ β` is above every polynomial. -/
theorem MinRankIsHard.polynomially (hard : MinRankIsHard (AtExponent β)) (one_lt : 1 < β) :
    PlainMinRank.RegionIsHard .classical .polynomial := fun x y region c => by
  have below : ∀ᶠ t : ℕ in atTop, 0 < t ∧ t ^ c ≤ 2 ^ ⌊Real.logb 2 t ^ β⌋₊ := by growth
  filter_upwards [hard x y region, below] with t hard ⟨pos, below⟩
  exact Indist.mono hard below (one_div_le_one_div_of_le (by positivity) (Nat.cast_le.2 below))

/-- The theorem of *MinRank implies LPN*. -/
theorem lpn_of_minRank (hard : PlainMinRank.RegionIsHard .classical .polynomial) : ConstantNoiseLPNIsHard :=
  fun _ => MinRankToLPN.MinRankIsHard.decisionLPN (.inr hard)

/-- **Theorem 11.2.** The first two cases make the hint problem hard, and so lead to the third. -/
theorem minRank_from_sparse_formulas : MinRankFromSparseFormulas := by
  intro model a half β one_lt cases
  suffices QuasiHard ∧ ∃ γ > β, HintsAreHardAtExponent γ from
    have ⟨refutation, _, lt, hints⟩ := this
    have hard := refutation.minRank hints one_lt lt
    ⟨hard, lpn_of_minRank (hard.polynomially one_lt)⟩
  rcases cases with ⟨σ, above, hard⟩ | ⟨hard, rest⟩
  · exact ⟨RefutationIsHard.quasiHard (fun _ => hard) half fun c => by have : 0 < σ := (by linarith); growth,
      σ + β / 2, by linarith, hints_from_sparse_formulas model a half σ (by linarith) hard _ (by linarith)⟩
  have refutation := RefutationIsHard.quasiHard hard half fun c => .of_forall fun v => by
    rw [Real.logb_two_two_pow]; norm_cast
  refine ⟨refutation, rest.elim (fun ⟨σ, above, sat⟩ => ?_) id⟩
  exact ⟨σ + β / 2, by linarith, refutation.stretches.hints sat (by linarith) (by linarith)⟩

/-- The hypothesis of Theorem 1.2 makes MinRank hard for circuits of polynomial size, throughout the region. -/
theorem RefutationIsHard.region (hard : RefutationIsHard model 3 (sparse a) fun n => 2 ^ n ^ σ) (half : 1 / 2 < a)
    (above : 1 / 2 < σ) : PlainMinRank.RegionIsHard .classical .polynomial :=
  have one_lt : 1 < σ + 1 / 2 := by linarith
  (minRank_from_sparse_formulas model a half _ one_lt (.inl ⟨σ, by linarith, hard⟩)).1.polynomially one_lt

/-- **Theorem 1.2.** -/
theorem lpn_from_sparse_formulas : LPNFromSparseFormulas := fun _ _ half _ above hard =>
  have minRank := hard.region half above
  ⟨lpn_of_minRank minRank, PlainMinRank.region_gives_encryption .polynomial minRank⟩

/-- **Section 5.2.** -/
theorem scheme_from_sparse_formulas : SchemeFromSparseFormulas := by
  intro _ _ half _ above hard y pos lt c
  filter_upwards [PlainMinRank.region_gives_secure_scheme _ _ (hard.region half above) y pos lt c] with t secure
  exact PlainMinRank.Circuits.Secure.hides secure (by positivity)

end RefutingSat
