import OneHardCode.Stretch.Bits
import OneHardCode.Stretch.RankPad
import OneHardCode.Objects.Conditions
import OneHardCode.Stretch.Sums
import Shared.LinearAlgebra.GrowthTactic

/-!
# Making the secret of a pad sparse

A pad from MinRank has a short secret, but a dense one. If the secret is a sum of few public vectors, then the pad is a sum of few
public families. This is used twice: first with a small secret whose bits are sparse only up to low rank (Lemma 16.8), and at the
end with a long code (Lemma 16.10).
-/

noncomputable section
namespace OneHardCode.Stretch
open Complexity Cryptography Fintype Matrix Filter

variable {Q l K r n n' u m : ℕ} {b : Budget}

/-- Substitute for each secret bit its sparse sum of matrices. The remainders at most double the rank of the noise. -/
theorem RankPad.sparse_of_bits {θ : ℝ} {w : ℕ} (pad : RankPad Q l K r b.ε) (bits : SparseBits K l n u θ b.ε)
    (small : K * θ * 2 ^ l ≤ r) (weight : u < w) (length : n < n') (hQ : Q ≤ b.Y) (hK : K ≤ b.Y) (hl : 2 ^ l ≤ b.Y)
    (hn : n ≤ b.Y) : SparsePad Q l n' w (r + r) (b.after 1) := by
  obtain ⟨N, _, short, bits⟩ := bits
  rw [← card_fin Q] at hQ
  rw [← card_fin K] at hK
  rw [← card_fin (2 ^ l)] at hl
  have square := Fits.matrix hl hl
  refine renumber (ι := Unit ⊕ N) (R := fun U Z : Fin Q → Square l => ∀ q, (U q + Z q).rank ≤ r + r) ?_
    (by rw [card_sum, card_unit]; omega)
  refine combine (Hides.mono pad (b.le_after 0)) (Hides.mono bits (b.le_after 0))
    (((square.list hQ).list hK).pair (square.list hQ)) ((square.list (short.trans hn)).list hK)
    (fun P F => Sum.elim (fun _ => P.2) fun ν q => ∑ k, P.1 k q * F k ν) ?_
  rintro U P s F low ⟨e, close⟩
  have few := (SumOf.single P.2).append (.of_weight (u := u) (fun ν q => ∑ k, P.1 k q * F k ν) e.2)
  refine ⟨_, few.mono (by omega), fun q => ?_⟩
  have rest : (∑ k, P.1 k q * (s k • 1 + codeword (F k) e.1)).rank ≤ r := by
    have := relRank_sum_le fun k => (relRank_le_relRank (rank_mul_le_right (P.1 k q) _)).trans (close k)
    rw [relRank, card_fin, card_fin, div_le_iff₀ (by positivity), Nat.cast_pow, Nat.cast_ofNat] at this
    exact_mod_cast this.trans small
  refine le_of_eq_of_le (congrArg rank ?_) ((rank_add_le _ _).trans (Nat.add_le_add (low q) rest))
  simp only [codeword_def, Matrix.mul_add, Finset.sum_add_distrib, Matrix.mul_smul, Matrix.mul_one, Finset.sum_apply, Pi.smul_apply,
    Pi.add_apply, add_assoc, add_add_cancel_left, Matrix.mul_sum, Finset.smul_sum]
  rw [Finset.sum_comm]

/-- Mask the secret of the pad by a syndrome. -/
theorem RankPad.sparse_of_masks (pad : RankPad Q l K r b.ε) (masks : Masks n K u b.ε) (hQ : Q ≤ b.Y) (hK : K ≤ b.Y)
    (hl : 2 ^ l ≤ b.Y) (hn : n ≤ b.Y) (length : n < n') : SparsePad Q l n' (u + 1) r (b.after 1) := by
  rw [← card_fin Q] at hQ
  rw [← card_fin K] at hK
  rw [← card_fin n] at hn
  rw [← card_fin (2 ^ l)] at hl
  have family := (Fits.matrix hl hl).list hQ
  refine renumber (ι := Unit ⊕ Fin n) (R := fun U Z : Fin Q → Square l => ∀ q, (U q + Z q).rank ≤ r) ?_
    (by rw [card_sum, card_unit, card_fin]; omega)
  refine combine (Hides.mono pad (b.le_after 0)) (Hides.mono masks (b.le_after 0))
    ((family.list hK).pair family) (((Fits.bit.list hK).list hn).pair (Fits.bit.list hK))
    (fun P G => Sum.elim (fun _ => P.2 + codeword P.1 G.2) fun ν => codeword P.1 (G.1 ν)) ?_
  rintro U P _ G low ⟨e, weight, rfl⟩
  have few := (SumOf.single (P.2 + codeword P.1 G.2)).append ((SumOf.of_weight G.1 weight).map (codeword P.1) (codeword_add _))
  exact ⟨_, few.mono (by omega), by simpa only [codeword_add, Pi.add_apply, add_assoc] using low⟩

/-- **The condition (Sparse-pad):** a pad on families, whose secret is masked by a long code. -/
theorem RankPads.sparsePads (pads : RankPads) (codes : LongCodes) : SparsePads := by
  obtain ⟨χ, pads⟩ := pads
  obtain ⟨C', codes⟩ := codes χ
  refine ⟨C' + 1, fun C => (pads C).imp fun A₀ pads A => .of_forall fun c => ?_⟩
  obtain ⟨y, total⟩ : ∃ y, y = C + χ + A + C' := ⟨_, rfl⟩
  obtain ⟨c', security⟩ : ∃ c', c' = 20 * (y + 1) + c := ⟨_, rfl⟩
  filter_upwards [pads, codes.eventually c', eventually_gt_atTop 0,
    (by growth : ∀ᶠ s : ℕ in atTop, A * s ≤ s * Nat.log 2 s ^ 4 ∧ c' * s ≤ s * Nat.log 2 s ^ 8)]
    with s pads ⟨ε, small, masks⟩ pos ⟨range, secure⟩ l lower upper
  have fits {x} (h : x ≤ y) : 2 ^ (x * s) ≤ (Budget.ofBits (y * s) (c' * s)).Y := Budget.pow_le (Nat.mul_le_mul_right s h)
  exact Hides.mono (RankPad.sparse_of_masks (b := .ofBits (y * s) (c' * s))
    (Hides.mono (pads l lower (upper.trans range)) (one_div_pow_le_one_div_pow_of_le one_le_two secure)) (Hides.mono masks small)
    (fits (by omega)) (fits (by omega)) ((Nat.pow_le_pow_right two_pos upper).trans (fits (by omega))) (fits (by omega))
    (Nat.pow_lt_pow_right one_lt_two (by linarith)))
    (Budget.after_le (by rw [security]; linarith [Nat.one_le_of_lt pos]))

end OneHardCode.Stretch
