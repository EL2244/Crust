import NoisyXor.Parities.Checking
import NoisyXor.Parities.Numbers
import NoisyXor.Parities.Sums

/-! # From any predicate to pseudorandom parities (Section 9)

Every nonconstant predicate hides a noisy parity of some of its arguments. If one more of these parities could be
predicted from a batch of `n ^ (1 + 1 / 2d)`, even with correlation `n ^ (-1 / 8d)`, then votes would give a short list
that contains the key, and further samples would pick it out. So the parities are mildly unpredictable. By the XOR lemma,
sums of `48 d` of them under independent keys are so unpredictable that a whole batch looks uniform.

The paper asks for rational values of the predicate. Here they are any real numbers. -/

noncomputable section
namespace NoisyXor
open Complexity Cryptography Filter Parities

variable {k d : ℕ}

/-- **The hidden parity of a hard predicate is mildly unpredictable.** -/
theorem Parities.HiddenParity.unpredictable {P : Predicate k} {μ : ℝ} (hp : HiddenParity P μ) (varies : ∃ z z', P z ≠ P z')
    (hd : 0 < d) : ∃ loss, ∀ᶠ u in atTop, ∀ G model L, HardPredicate G model P d (u + k) (L + loss * u) →
      ∀ C : Batch hp.set u (stretch (2 * d) u) × _ → F2, HasCircWith G C (2 ^ L) →
        correlation μ C ≤ 1 / 2 ^ (u / (8 * d)) := by
  obtain ⟨cost, not_hard_of_list⟩ := not_hard_of_list varies
  obtain ⟨c, hc⟩ : ∃ c, c = 2 * 2 ^ k + 2 * (k + 1) + 4 := ⟨_, rfl⟩
  refine ⟨(7 + cost) * c + 7, ?_⟩
  filter_upwards [eventually_room k c cost hd, eventually_gt_atTop k] with u room hu G model L hard C hC
  have blocks : 2 ^ k ≤ u * 2 ^ k := Nat.le_mul_of_pos_left _ (by omega)
  have scale : c * u = 2 * (u * 2 ^ k) + (k + 1) * (2 * u) + 4 * u := by rw [hc]; ring
  have samples : stretch d (u + k) ≤ 2 ^ (c * u) := (stretch_le _ _).trans (Nat.pow_le_pow_right two_pos (by omega))
  by_contra! predicts
  obtain ⟨Guess, _, few, lists⟩ := hp.listsKey (τ := c * u) model hC predicts.le (Nat.two_pow_pos _) room.long room.many
    ((Nat.mul_le_mul_left (k + 1) (show u + k + 1 ≤ 2 * u by omega)).trans (by omega)) (by rw [add_one_mul]; omega)
    ((Nat.le_add_right _ _).trans (room.enough.trans samples))
  have size : (2 ^ L + 41) * (2 ^ (c * u)) ^ 7 + 2 ^ (cost * (c * u)) ≤ 2 ^ (L + ((7 + cost) * c + 7) * u) := by
    have := Nat.two_pow_pos L
    calc _ ≤ 64 * 2 ^ L * (2 ^ (c * u)) ^ 7 * 2 ^ (cost * (c * u)) + 64 * 2 ^ L * (2 ^ (c * u)) ^ 7 * 2 ^ (cost * (c * u)) :=
          Nat.add_le_add ((Nat.mul_le_mul_right _ (by omega)).trans (Nat.le_mul_of_pos_right _ (by positivity)))
            (Nat.le_mul_of_pos_left _ (by positivity))
      _ = 2 ^ (L + (7 + cost) * c * u + 7) := by ring
      _ ≤ _ := Nat.pow_le_pow_right two_pos (by rw [add_mul _ 7]; omega)
  refine not_hard_of_list G model Guess (u + k) (c * u) _ _ _ _ (by omega) few samples room.typical room.enough
    (lists.mono (Nat.le_sub_of_add_le size) le_rfl) ?_
  rwa [Nat.sub_add_cancel ((Nat.le_add_left _ _).trans size)]

/-- **Proposition 9.3.** If a nonconstant predicate is hard with `n ^ (1 + 1 / d)` samples, then `n ^ (1 + 1 / 2d)`
samples of some noisy parity look uniform. -/
theorem parities_of_predicate (P : Predicate k) (varies : ∃ z z', P z ≠ P z') (hd : 0 < d) :
    ∃ κ μ, 0 < κ ∧ 0 ≤ μ ∧ μ < 1 / 2 ∧
      ∀ G model, Gives (HardPredicate G model P d) (HardParities G κ μ (2 * d)) := by
  obtain ⟨μ, nonneg, rate, ⟨hp⟩⟩ := exists_hiddenParity varies
  obtain ⟨loss, unpredictable⟩ := hp.unpredictable varies hd
  have : Nonempty hp.set := hp.nonempty.to_subtype
  have bias_pos : 0 < (1 - 2 * μ) ^ (48 * d) := pow_pos (by linarith) _
  have bias_le : (1 - 2 * μ) ^ (48 * d) ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
  refine ⟨48 * d * Fintype.card hp.set, (1 - (1 - 2 * μ) ^ (48 * d)) / 2, Nat.mul_pos (by omega) Fintype.card_pos,
    by linarith, by linarith, fun G model => ⟨loss + 80, by omega, ?_⟩⟩
  filter_upwards [unpredictable, eventually_room k 0 0 hd, eventually_ge_atTop (48 * d)]
    with u unpredictable room hu L _ hard
  refine sums_look_uniform nonneg rate.le (stretch_le _ _) (hu.trans Nat.lt_two_pow_self.le) room.summands
    (unpredictable G model _ (hard _ ((Nat.div_le_self _ _).trans (Nat.le_add_right _ _)) _ ?_))
  nlinarith [Nat.zero_le (loss * L)]

end NoisyXor
