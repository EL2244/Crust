import LubyRackoffSix.Distinguishers.SixRounds

/-!
# The usual Feistel network

When both halves lie in one abelian group, the networks of this project are those of the shared library, `feistel f` for a uniform
list `f` of round functions. `Multiplicative G` is the same type as `G`, with its addition written as a product.
-/

namespace LubyRackoffSix
open Cryptography

variable {G A : Type} [AddCommGroup G] [Fintype G]

private theorem randomRound_eq : randomRound (Multiplicative G) (Multiplicative G) = law (feistelRound (G := G)) :=
  law_congr fun _ => Equiv.ext fun _ => rfl

private theorem law_feistel_first_round (r : ℕ) :
    law (feistel (G := G) (r := r + 1)) = law feistelRound ≫ law (feistel (G := G) (r := r)) := by
  rw [law_finCons]
  rfl

private theorem cascade_first (μ : Law (A ≃ A)) (k : ℕ) : cascade μ (k + 1) = μ ≫ cascade μ k := by
  induction k with
  | zero => rfl
  | succ k ih => exact congrArg (· ≫ μ) ih

/-- `k` copies of `Ψ₆` are the network with `6k` independent uniform round functions. -/
theorem cascade_eq_feistel (k : ℕ) :
    cascade (Ψ₆ (Multiplicative G) (Multiplicative G)) k = law fun f : Fin (6 * k) → G → G => feistel f := by
  induction k with
  | zero => exact (law_const (Ω := Fin 0 → G → G) (Equiv.refl (G × G))).symm
  | succ k ih =>
    have six : law (feistel (G := G) (r := 6 * k + 6)) = law feistelRound ≫ law feistelRound ≫ law feistelRound ≫
        law feistelRound ≫ law feistelRound ≫ law feistelRound ≫ law (feistel (G := G) (r := 6 * k)) := by
      simp only [law_feistel_first_round, andThen_assoc]
    rw [cascade_first, ih, Ψ₆, Ψ₅, Ψ₄, randomRound_eq]
    exact six.symm

/-- `Ψ₆` is the network with six independent uniform round functions. -/
theorem Ψ₆_eq_feistel : Ψ₆ (Multiplicative G) (Multiplicative G) = law fun f : Fin 6 → G → G => feistel f :=
  cascade_eq_feistel 1

/-- So are the networks with four, five and seven rounds. -/
theorem other_rounds_eq_feistel :
    Ψ₄ (Multiplicative G) (Multiplicative G) = (law fun f : Fin 4 → G → G => feistel f) ∧
      Ψ₅ (Multiplicative G) (Multiplicative G) = (law fun f : Fin 5 → G → G => feistel f) ∧
      Ψ₇ (Multiplicative G) (Multiplicative G) = law fun f : Fin 7 → G → G => feistel f := by
  have none : law (feistel (G := G) (r := 0)) = Law.pure (Equiv.refl _) := law_const (Ω := Fin 0 → G → G) (Equiv.refl (G × G))
  simp only [Ψ₇, Ψ₆, Ψ₅, Ψ₄, randomRound_eq]
  refine ⟨?_, ?_, ?_⟩ <;> symm <;> (iterate 7 try rw [law_feistel_first_round]) <;> rw [none] <;> rfl

/-- Theorem 1.1 for the usual network is a special case of the theorem for two groups. -/
theorem six_rounds_abelian : SixRoundsAbelian := by
  intro G _ _ q few
  have size : halfSize (Multiplicative G) (Multiplicative G) = Fintype.card G := by simp [halfSize]
  have bound := six_rounds (Multiplicative G) (Multiplicative G) q (size ▸ few)
  rw [size, Ψ₆_eq_feistel] at bound
  exact bound

/-- In the range of the theorem, its bound is smaller than the earlier one. -/
theorem earlier_bound : EarlierBound := by
  intro G _ _ q few
  have pos : (0 : ℝ) < Fintype.card G := Nat.cast_pos.2 Fintype.card_pos
  have small : 24 * (q / Fintype.card G : ℝ) ≤ 1 := by rw [← mul_div_assoc, div_le_one pos]; exact_mod_cast few
  refine (six_rounds_abelian G q few).mono le_rfl ?_
  rw [mul_div_assoc, mul_div_assoc, ← div_pow]
  nlinarith only [small, div_nonneg (Nat.cast_nonneg q) pos.le]

end LubyRackoffSix
