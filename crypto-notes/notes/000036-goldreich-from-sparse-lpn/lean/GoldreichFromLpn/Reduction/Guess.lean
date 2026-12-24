import GoldreichFromLpn.Reduction.Errors

/-!
# The distribution of the guess (Lemma 5.1)

The errors of a trial depend on its guess. The guess is drawn from the distribution that becomes exactly uniform once
the errors are added.
-/

noncomputable section
namespace GoldreichFromLpn
open Complexity Cryptography Finset Matrix

section
variable {α : Type} [Fintype α] [DecidableEq α] {Q : α → Law α} {ε : ℝ}

/-- The stochastic matrix of a random step. -/
def transition (Q : α → Law α) : Matrix α α ℝ := of fun c z => (Q c).mass z

omit [DecidableEq α] in
theorem mass_vecMul_transition (μ : Law α) : μ.mass ᵥ* transition Q = (μ.bind Q).mass :=
  funext fun z => (μ.ex_eq_sum_mass fun c => (Q c).mass z).symm

/-- A step that rarely moves changes each entry of a vector only a little. -/
theorem abs_vecMul_transition_sub_le (lazy : ∀ c, (Q c).pr (· ≠ c) ≤ ε) (v : α → ℝ) (z : α) :
    |(v ᵥ* transition Q) z - v z| ≤ (∑ c, |v c|) * ε := by
  have entry (c : α) : |(Q c).mass z - if c = z then 1 else 0| ≤ ε := by
    have := (close_map_map (Q c) (fun z => z) fun _ => c).mono (lazy c) (· = z)
    rwa [Law.map_id, Law.map_const, Law.pr_pure] at this
  calc _ = |∑ c, v c * ((Q c).mass z - if c = z then 1 else 0)| := by simp [mul_sub, vecMul, dotProduct, transition]
    _ ≤ ∑ c, |v c| * ε := (abs_sum_le_sum_abs ..).trans <| sum_le_sum fun c _ =>
        (abs_mul ..).trans_le (mul_le_mul_of_nonneg_left (entry c) (abs_nonneg _))
    _ = _ := (sum_mul ..).symm

/-- **Lemma 5.1.** The matrix of a step that rarely moves is invertible, and the vector that it maps to the uniform
distribution is itself a distribution. -/
theorem exists_guess [Nonempty α] (lazy : ∀ c, (Q c).pr (· ≠ c) ≤ 1 / (2 * Fintype.card α)) :
    (transition Q).det ≠ 0 ∧ ∃ μ : Law α, μ.bind Q = unif α := by
  have pos : (0 : ℝ) < Fintype.card α := Nat.cast_pos.2 Fintype.card_pos
  have moves := abs_vecMul_transition_sub_le lazy
  have norm (v : α → ℝ) : ∑ c, |v c| ≤ 2 * ∑ z, |(v ᵥ* transition Q) z| := by
    have := sum_le_sum (s := univ) fun z _ =>
      (abs_sub_abs_le_abs_sub (v z) _).trans ((abs_sub_comm ..).trans_le (moves v z))
    rw [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul,
      show ∀ S : ℝ, Fintype.card α * (S * (1 / (2 * Fintype.card α))) = S / 2 from fun S => by field_simp] at this
    linarith
  have invertible : (transition Q).det ≠ 0 := fun singular => by
    obtain ⟨v, ne, zero⟩ := exists_vecMul_eq_zero_iff.2 singular
    refine ne (funext fun c => abs_nonpos_iff.1 ((single_le_sum (fun c _ => abs_nonneg (v c)) (mem_univ c)).trans ?_))
    simpa [zero] using norm v
  obtain ⟨v, solves⟩ : ∃ v, v ᵥ* transition Q = fun _ => 1 / (Fintype.card α : ℝ) :=
    vecMul_surjective_iff_isUnit.2 ((isUnit_iff_isUnit_det _).2 invertible.isUnit) _
  have nonneg (z : α) : 0 ≤ v z := by
    have short : ∑ c, |v c| ≤ 2 := by simpa [solves, abs_inv] using norm v
    have := ((le_abs_self _).trans (moves v z)).trans
      (mul_le_mul_of_nonneg_right short (one_div_nonneg.2 (by linarith)))
    rw [solves, show 2 * (1 / (2 * Fintype.card α : ℝ)) = 1 / Fintype.card α by field_simp] at this
    linarith
  have total : ∑ c, v c = 1 :=
    calc ∑ c, v c = ∑ z, (v ᵥ* transition Q) z := by
          simp only [vecMul, dotProduct, transition, of_apply]
          rw [sum_comm]
          simp [← mul_sum]
      _ = 1 := by simp [solves]
  refine ⟨invertible, .ofMass v nonneg total, Law.ext_mass fun z => ?_⟩
  rw [← mass_vecMul_transition, funext (Law.mass_ofMass v nonneg total), solves, mass_unif]

end

/-- All that the reduction needs from Section 4: a balanced function of `t` coordinates that has, at every input, a
reuse map which tolerates `r` errors. -/
structure Tolerant (t s r : ℕ) where
  g : Str t → F2
  balanced : Balanced g
  reuse : Str t → ReuseMap t s
  tolerates : ∀ c, (reuse c).Tolerates r g c

/-- The reduction works for noise rates up to the inverse of this constant. -/
def noiseLimit (t s : ℕ) : ℕ := 2 * 2 ^ t * Fintype.card (Drawn t s) + 1

theorem le_one_of_noiseLimit {t s : ℕ} {η : ℝ} (small : η ≤ 1 / noiseLimit t s) : η ≤ 1 :=
  small.trans (div_le_self zero_le_one (Nat.one_le_cast.2 (Nat.le_add_left ..)))

namespace Tolerant
variable {t s r : ℕ} [NeZero s] (F : Tolerant t s r) {η : ℝ}

/-- The paper's `Q_θ`: a guess, plus the errors of a trial that is arranged for this guess. -/
def noisy (θ : ℝ) (c : Str t) : Law (Str t) := (F.reuse c).noisy θ c

/-- The paper's distribution `μ`. -/
def guess (η : ℝ) : Law (Str t) := Classical.epsilon fun μ => μ.bind (F.noisy η) = unif (Str t)

theorem guess_spec (nonneg : 0 ≤ η) (small : η ≤ 1 / noiseLimit t s) :
    (transition (F.noisy η)).det ≠ 0 ∧ (F.guess η).bind (F.noisy η) = unif (Str t) := by
  refine (exists_guess fun c => ((F.reuse c).pr_noisy_ne_le nonneg (le_one_of_noiseLimit small)).trans ?_).imp_right
    Classical.epsilon_spec
  rw [noiseLimit, le_div_iff₀ (Nat.cast_pos.2 (Nat.succ_pos _))] at small
  rw [show Fintype.card (Str t) = 2 ^ t by simp, le_div_iff₀ (by positivity)]
  push_cast at small ⊢
  linarith

end Tolerant
end GoldreichFromLpn
