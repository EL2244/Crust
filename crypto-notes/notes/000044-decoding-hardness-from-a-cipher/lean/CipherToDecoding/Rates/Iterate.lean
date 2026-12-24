import CipherToDecoding.Rates.Samples
import CipherToDecoding.Rates.Step

/-!
# Lowering the noise rate

Lemma 14.8. Lengthening the secret lowers the noise rate in proportion, except that the weight grows too. We show by
induction that the exponent of the weight can be made to grow by an ever smaller fraction `q / (q + i)` of the exponent
of the length. To get from one fraction to the next, we alternate many times between Lemma 14.7 and the statement for
the earlier fraction, which is applied to the whole secret built so far.
-/

namespace CipherToDecoding.Rates

/-- From `λ ^ r` exact equations for a secret of weight `λ ^ w` we can go on for as long as we like, adding `length` to
the exponent of the length for every `weight` that is added to the exponent of the weight. -/
def GrowsAtRatio (weight length : ℕ) : Prop :=
  ∃ loss, ∃ unit > 0, ∀ (S : Shape) (r w : ℕ), S.Weight w → S.Exact r → w + loss < r →
    ∀ j, S.Reaches (r + length * (unit * j)) (w + loss + weight * (unit * j))

variable {q K L : ℕ}

/-- Lemma 14.2 adds no coordinates at all. -/
theorem NoiseFills.reaches (noise : NoiseFills K) {S : Shape} {r w v : ℕ} (weight : S.Weight w) (exact : S.Exact r)
    (loss : w + K + 2 ≤ v) (le : v ≤ r) : S.Reaches r v :=
  ⟨S, .refl, weight.weaken (by omega), noise.more_samples weight exact (by omega)⟩

/-- **Lemma 14.8.** The ratio of weight to length can be made as small as we like. -/
theorem growsAtRatio (noise : NoiseFills K) (steps : Steps q L) (pos : 0 < q) (i : ℕ) : GrowsAtRatio q (q + i) := by
  induction i with
  | zero =>
    exact ⟨K + 2, 1, one_pos, fun S r w weight exact room j =>
      (noise.reaches weight exact le_rfl room.le).weaken (by omega) (by omega) (by rw [Nat.add_zero]; omega)⟩
  | succ i ih =>
    obtain ⟨b, u, u_pos, ih⟩ := ih
    -- One round gains `x` from a step and then goes on for `ℓ` at the earlier ratio. It loses at most `a`.
    obtain ⟨a, ha⟩ : ∃ a, a = L + b + 1 := ⟨_, rfl⟩
    obtain ⟨y, hy⟩ : ∃ y, (q + i + 1) * a = y + 1 :=
      ⟨_, (Nat.sub_add_cancel (Nat.mul_pos (by omega) (by omega))).symm⟩
    obtain ⟨ℓ, hℓ⟩ : ∃ ℓ, ℓ = u * (q * y + L) := ⟨_, rfl⟩
    have large : q * y + L ≤ ℓ := hℓ ▸ Nat.le_mul_of_pos_left _ u_pos
    have a_le : a ≤ q * a := Nat.le_mul_of_pos_left a pos
    refine ⟨q * (ℓ + y) + L + K + 2, ℓ + a, by omega, fun S r w weight exact room j => ?_⟩
    have round (c v : ℕ) (heavy : w + q * (ℓ + y) + L ≤ v) (gap : v < c) (h : S.Reaches c v) :
        S.Reaches (c + (q + (i + 1)) * (ℓ + a)) (v + q * (ℓ + a)) := by
      obtain ⟨T, first, weight, exact⟩ := steps S w c v (ℓ + y) weight heavy (by omega) h
      obtain ⟨U, second, weight, noisy⟩ := ih T _ _ weight exact (by rw [add_one_mul] at hy; omega) (q * y + L)
      rw [← hℓ] at second weight noisy
      refine ⟨U, (first.trans second).weaken ?_, weight.weaken ?_, noisy.weaken ?_⟩
      all_goals
        simp only [add_mul, mul_add, one_mul] at hy ⊢
        omega
    induction j with
    | zero => exact noise.reaches weight exact (by omega) room.le
    | succ j reached =>
      have := round _ _ (by omega) (by rw [add_mul q]; omega) reached
      simpa only [mul_add_one (ℓ + a), mul_add _ ((ℓ + a) * j), add_assoc] using this

end CipherToDecoding.Rates
