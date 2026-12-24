import Vrf.Symmetric.Ideal.Proof.Ascon
/-! # Listing and telling for the Ascon mode -/
noncomputable section
namespace Vrf.Symmetric.AsconVrf
open Common hiding right
open Classical Vrf.Core Vrf.Ascon Qrom Fintype
set_option exponentiation.threshold 600
theorem listing (hT : Select.Tuples) : Listing := by
  intro Z Z' V V' X In e E he h₁ h₂ hE B q d h q' d' u n g g' b hg hl
  have m := marksL (X := X) (e := e) In
  obtain ⟨x, y, z⟩ := bridge In he h₁ h₂ hE (n := n) (W := work q' d' (u + 2 : ℕ))
  obtain ⟨b1, b2, b3⟩ := b
  rw [funext fun c => (m c).1] at b1 b2
  rw [funext fun c => (m c).2.1] at b1; rw [funext fun c => (m c).2.2.1] at b2
  rw [funext fun c => (m c).2.2.2.1] at b3
  rw [funext fun c => (m c).2.2.2.2] at hg
  have := Ideal.listing hT _ _ _ _ _ (mode X In e) _ E _ _ _ _ (mode_ok In he h₁ h₂) hE x y B q d h q' d' u n g g' ⟨b1, b2, b3⟩ hg hl
  rw [show ((card (mode X In e).X : ℕ) : ℝ) = 2 ^ 320 by rw [card_block]; norm_num] at this
  rw [(games In _).1, world_eq (e := e)]
  refine le_trans this ?_
  linarith [show (g' : ℝ) * (1 / 2 ^ 128) = g' / 2 ^ 128 by ring]
theorem telling (hT : Select.Tuples) : Telling := by
  intro Z Z' V V' X In e E he h₁ h₂ hE B q d h q' d' u n b
  have k := marksT (X := X) (e := e) In
  obtain ⟨x, y, z⟩ := bridge In he h₁ h₂ hE (n := n) (W := work q' d' (u + 2 : ℕ))
  obtain ⟨b1, b2, b3⟩ := b
  rw [funext fun c => (k c).1] at b1 b2
  rw [funext fun c => (k c).2.1] at b1; rw [funext fun c => (k c).2.2.1] at b2
  rw [funext fun c => (k c).2.2.2.1] at b3
  have := Ideal.telling hT _ _ _ _ _ (mode X In e) _ E _ _ _ _ (mode_ok In he h₁ h₂) hE x y B q d h q' d' u n ⟨b1, b2, b3⟩
  rw [(games In _).2, world_eq (e := e)]
  have m : max (2 * load) (1 / 2 ^ 128) = max (2 * load) 0 := by rw [max_eq_left, max_eq_left] <;> norm_num [load]
  have s (c : ℝ) (hc : c ≤ 2 * load) (W : ℝ) (hW : 0 ≤ W) : √(W * (c - 2 * load)) = 0 :=
    Real.sqrt_eq_zero_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hW (by linarith))
  refine le_trans this ?_
  simp only [Ideal.split, Ideal.rounds, m, s _ (by norm_num [load] : (1 : ℝ) / 2 ^ 128 ≤ _) (work ..) (sq_nonneg _),
    s 0 (by norm_num [load]) (work ..) (sq_nonneg _)]
  linarith
end Vrf.Symmetric.AsconVrf
