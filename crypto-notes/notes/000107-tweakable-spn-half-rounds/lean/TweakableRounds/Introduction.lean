import TweakableRounds.Model

/-! # What Theorem 1.1 says about large and about realistic parameters (Section 1) -/

noncomputable section
namespace TweakableRounds
open Equiv Statements

variable {X Tw M K : Type} {w r q p : ℕ} {δ δ' : ℝ}

theorem SuperUniversal.mono {layer : Law (Layer Tw X w)} (h : SuperUniversal δ layer) (le : δ ≤ δ') : SuperUniversal δ' layer :=
  have mono {layer : Law (Layer Tw X w)} (h : Universal δ layer) : Universal δ' layer :=
    universal_iff.2 fun P hP => (universal_iff.1 h P hP).trans le
  ⟨mono h.1, mono h.2⟩

variable [Finite X] [Finite Tw] [Finite M]

theorem Secure.mono {keys : Law K} {C : K → (Fin r → Perm X) → Tweakable Tw M} {bound bound' : ℝ} (h : Secure keys C q p bound)
    (le : bound ≤ bound') : Secure keys C q p bound' := fun users D budget => (h users D budget).trans le

/-- Theorem 1.1 without its condition on ε, at the price of a factor that depends only on `r` and `w`. Where the condition fails,
this bound exceeds 1. -/
theorem secure_of_superUniversal {layer : Fin (r + 1) → Law (Layer Tw X w)} (one_le_w : 1 ≤ w) (one_le_r : 1 ≤ r)
    (nonneg : 0 ≤ δ) (universal : ∀ i, SuperUniversal δ (layer i)) (q : ℕ) :
    Secure (Law.pi layer) network q q (64 * r * q * (4 * ((r + 1) ^ 2 * w * (w * (q + w * q) * δ))) ^ r) := by
  rcases le_or_gt ((r + 1) ^ 2 * w * (w * (q + w * q) * δ)) (1 / 4) with small | large
  · refine (main X Tw w r q q δ layer one_le_w one_le_r nonneg universal small).mono ?_
    have factor : (1 : ℝ) ≤ (r + 1) ^ 2 * w := by exact_mod_cast Nat.mul_pos (Nat.pow_pos r.succ_pos (n := 2)) one_le_w
    gcongr 64 * r * q * (4 * ?_) ^ r
    exact le_mul_of_one_le_left (by positivity) factor
  · have one_le_q : 1 ≤ q := Nat.pos_of_ne_zero fun zero => by norm_num [zero] at large
    have factor : (1 : ℝ) ≤ 64 * r * q := by exact_mod_cast Nat.mul_pos (Nat.mul_pos (by decide : 0 < 64) one_le_r) one_le_q
    exact fun _ D _ => (D.advantage_le_one _ _).trans (one_le_mul_of_one_le_of_one_le factor (one_le_pow₀ (by linarith)))

/-- **Cogliati and Lee's conjecture.** -/
theorem conjecture : Conjecture := by
  refine fun w r c one_le_w one_le_r => ⟨64 * r * (4 * (r + 1) ^ 2 * w ^ 2 * (1 + w) * |c|) ^ r, ?_⟩
  intro X Tw _ _ _ layer q universal
  generalize Nat.card X = N at universal ⊢
  refine (secure_of_superUniversal (δ := |c| / N) one_le_w one_le_r (by positivity)
    (fun i => (universal i).mono (div_le_div_of_nonneg_right (le_abs_self c) N.cast_nonneg)) q).mono (le_of_eq ?_)
  rw [show 4 * ((r + 1) ^ 2 * w * (w * (q + w * q) * (|c| / N))) = 4 * (r + 1) ^ 2 * w ^ 2 * (1 + w) * |c| * (q / N) by ring,
    mul_pow _ (q / N : ℝ), div_pow]
  ring

/-- **Four rounds for a 4 kB sector.** -/
theorem four_rounds : FourRounds := fun X Tw _ _ layer _ universal =>
  (main X Tw 256 4 (2 ^ 79) (2 ^ 79) _ layer (by decide) (by decide) (by norm_num) universal (by norm_num)).mono (by norm_num)

end TweakableRounds
