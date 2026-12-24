import ShannonKEM.DecryptionFailures.NoiseWeight.Coarse.ComputationIsSound
import ShannonKEM.DecryptionFailures.NoiseWeight.SingleWeights
/-! This file derives from certificates the bounds `CoarseNoiseBound` on the probability that the
weight of the noise lies in given intervals, for every key in a class of keys. The main result,
`more`, adds the bounds of a certificate that has been checked to a list of bounds already proved,
for a class of the form `⟨Q, 0, o, c⟩`. The theorem `nothing` starts from the empty list, and
`fewer` weakens a list by dropping entries, shrinking intervals or raising bounds. -/
noncomputable section
namespace ShannonKEM.Slots
open Classical Counting Scheme
variable {n l ta t Q o c s : ℕ} {As Bs : List (ℕ × ℕ × ℕ)} {ρ : Rung}
/-- The keys of a class satisfy conditions (i) to (iii) of the overlap test, with the corresponding
limits. -/
theorem passes {κ : Type} [Fintype κ] {u : Table (Fin l) κ} (hu : ∀ i, (cn fun x => u i x = 1) = t) (h : In ⟨Q, 0, o, c⟩ u) : Passes ⟨Nat.card κ + l * t + Q, o, c⟩ u := by
  refine ⟨Rat.le_trans (Finset.sum_le_sum (g := fun x => 1 + (Basic.mu u x : ℚ) + bend (onesAt u x)) fun x _ => ?_) ?_, h.2.2.1, h.2.2.2⟩
  · have := Rat.natCast_le_natCast.1 (Rat.le_trans (Finset.single_le_sum (fun _ _ => Rat.natCast_nonneg) (Finset.mem_univ x)) h.2.1)
    rw [← onesAt_eq_mu, bend, Nat.min_eq_left (Nat.sub_eq_zero_iff_le.1 (Nat.le_zero.1 this))]
    norm_cast; omega
  · rw [Finset.sum_add_distrib, Finset.sum_add_distrib, sum_const_eq_mul_card, NoiseLaw.sum_mu hu, Rat.one_mul, Rat.natCast_add, Rat.natCast_add, Rat.natCast_mul]
    exact Rat.add_le_add_left.2 h.1
/-- The empty list of bounds holds. -/
theorem nothing : CoarseNoiseBound n l ta t ρ s [] := fun _ _ _ _ _ _ => ⟨fun _ => cn_le _, nofun⟩
/-- A successful computation adds its intervals to the list of proved bounds. -/
theorem more {k : NoiseLaw.Packed} {a e H α : ℕ} (h : k.span a e o c t Q H α s As = true) (ok : l = k.l ∧ n = l * o + (l * a + e) ∧ ta = o + a) (z : CoarseNoiseBound n l ta t ⟨Q, 0, o, c⟩ s Bs) :
    CoarseNoiseBound n l ta t ⟨Q, 0, o, c⟩ s (As ++ Bs) := fun κ _ hκ u hu q => by
  obtain ⟨rfl, rfl, rfl⟩ := ok
  exact ⟨fun _ => cn_le _, fun p m => (List.mem_append.1 m).elim (NoiseLaw.spans (C := ⟨Nat.card κ + k.l * (o + a) + Q, o, c⟩) ⟨Nat.le_refl _, Nat.le_refl _, by rw [hκ]⟩ h κ hκ u hu (passes hu q) p) ((z κ hκ u hu q).2 p)⟩
/-- A list of bounds implies any list with fewer or smaller intervals and larger bounds. -/
theorem fewer (z : CoarseNoiseBound n l ta t ρ s As) (h : ∀ p ∈ Bs, ∃ q ∈ As, q.1 ≤ p.1 ∧ p.2.1 ≤ q.2.1 ∧ q.2.2 ≤ p.2.2) : CoarseNoiseBound n l ta t ρ s Bs := fun κ _ hκ u hu w => ⟨fun _ => cn_le _, fun p m => by
  obtain ⟨q, m, x⟩ := h p m
  exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_right (avg_le fun f => ind_le (by omega)) (pow_nonneg (by decide) _)) (Rat.le_trans ((z κ hκ u hu w).2 q m) (Rat.natCast_le_natCast.2 x.2.2))⟩
end ShannonKEM.Slots
