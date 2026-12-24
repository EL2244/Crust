import Shared.Cryptography.Ensembles

/-!
# Hardness at all polynomially related sizes at once

The three objects of Theorem 17.1 are indexed by the logarithms of their sizes, and are wanted for a whole range of
sizes.
-/

noncomputable section
namespace BeyondAlekhnovich.MinRank
open Cryptography Filter

/-- Polynomial hardness in terms of the logarithm `N` of the security parameter. -/
def OnLogScale : Level := fun P => ∀ c, ∀ᶠ N in atTop, ∀ S ε, S ≤ 2 ^ (c * N) → 1 / 2 ^ (c * N) ≤ ε → P N S ε

variable {P Q : ℕ → ℕ → ℝ → Prop}

/-- What holds for all large `ℓ` holds for all `ℓ = Ω(N)`. -/
theorem eventually_comparable {p : ℕ → Prop} (h : ∀ᶠ ℓ in atTop, p ℓ) (A : ℕ) : ∀ᶠ N in atTop, ∀ ℓ, N ≤ A * (ℓ + 1) → p ℓ :=
  let ⟨ℓ₀, h⟩ := eventually_atTop.1 h
  (eventually_gt_atTop (A * ℓ₀)).mono fun _ large ℓ le =>
    h ℓ (Nat.le_of_lt_succ (Nat.lt_of_mul_lt_mul_left (large.trans_le le)))

namespace OnLogScale

theorem of_polynomially (h : Polynomially P) (mono : Monotonic P) (imp : ∀ᶠ n in atTop, ∀ S ε, P n S ε → Q n S ε) :
    OnLogScale fun ℓ => Q (2 ^ ℓ) := fun c => by
  obtain ⟨n₀, h⟩ := eventually_atTop.1 (Eventually.and (h c) imp)
  filter_upwards [eventually_ge_atTop n₀] with ℓ large S ε hS hε
  rw [mul_comm, pow_mul] at hS hε
  obtain ⟨h, imp⟩ := h (2 ^ ℓ) (large.trans Nat.lt_two_pow_self.le)
  exact imp S ε (mono h hS (by simpa using hε))

theorem polynomially (h : OnLogScale P) : Polynomially fun t => P (Nat.log 2 t) := fun c => by
  obtain ⟨N₀, h⟩ := eventually_atTop.1 (h (2 * c))
  refine (eventually_ge_atTop (2 ^ (N₀ + 1))).mono fun t large => ?_
  have log : N₀ + 1 ≤ Nat.log 2 t := Nat.le_log_of_pow_le one_lt_two large
  have pos : 0 < t := lt_of_lt_of_le (by positivity) large
  have small : t ^ c ≤ 2 ^ (2 * c * Nat.log 2 t) :=
    (Nat.pow_le_pow_left (Nat.lt_pow_succ_log_self one_lt_two t).le c).trans <| (pow_mul ..).ge.trans <|
      Nat.pow_le_pow_right two_pos
        (by have := Nat.mul_le_mul_left c (show 1 ≤ Nat.log 2 t by omega); rw [Nat.succ_mul]; linarith)
  exact h _ (by omega) _ _ small (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast small))

theorem imp (h : OnLogScale P) (imp : ∀ᶠ N in atTop, ∀ S ε, P N S ε → Q N S ε) : OnLogScale Q := fun c =>
  ((h c).and imp).mono fun _ h S ε hS hε => h.2 S ε (h.1 S ε hS hε)

theorem and (h : OnLogScale P) (h' : OnLogScale Q) : OnLogScale fun N S ε => P N S ε ∧ Q N S ε := fun c =>
  ((h c).and (h' c)).mono fun _ h S ε hS hε => ⟨h.1 S ε hS hε, h.2 S ε hS hε⟩

/-- A bounded number of claims hold together. -/
theorem forall_le {P : ℕ → ℕ → ℕ → ℝ → Prop} (h : ∀ i, OnLogScale (P i)) (b : ℕ) :
    OnLogScale fun N S ε => ∀ i ≤ b, P i N S ε := fun c =>
  (eventually_all.2 fun i : Fin (b + 1) => h i c).mono fun _ h S ε hS hε i le => h ⟨i, Nat.lt_succ_of_le le⟩ S ε hS hε

theorem of_imp {p : Prop} (h : p → OnLogScale P) : OnLogScale fun N S ε => p → P N S ε := by
  by_cases hp : p
  · exact (h hp).imp (.of_forall fun _ _ _ h _ => h)
  · exact fun _ => .of_forall fun _ _ _ _ _ h => (hp h).elim

/-- Hardness that is polynomial in `2 ^ ℓ` is polynomial in `2 ^ N`, for all `ℓ = Ω(N)` together. -/
theorem comparable (h : OnLogScale P) (A : ℕ) : OnLogScale fun N S ε => ∀ ℓ, N ≤ A * (ℓ + 1) → P ℓ S ε := fun c => by
  filter_upwards [eventually_comparable ((h (2 * A * c)).and (eventually_ge_atTop 1)) A] with N h S ε hS hε ℓ le
  obtain ⟨h, pos⟩ := h ℓ le
  have : c * N ≤ 2 * A * c * ℓ :=
    (Nat.mul_le_mul_left c (le.trans (Nat.mul_le_mul_left A (show ℓ + 1 ≤ 2 * ℓ by omega)))).trans_eq (by ring)
  exact h S ε (hS.trans (Nat.pow_le_pow_right two_pos this)) ((one_div_pow_le_one_div_pow_of_le one_le_two this).trans hε)

end OnLogScale

end BeyondAlekhnovich.MinRank
