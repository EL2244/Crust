import BeyondAlekhnovich.UniformNoise.Hides
import BeyondAlekhnovich.Conventions.Assumption
import BeyondAlekhnovich.Conventions.Families

/-!
# Thin noise that is independent of a uniform list (Proposition 10.4)
-/

noncomputable section
namespace BeyondAlekhnovich.MinRank
open Complexity Cryptography Filter Shared

/-- Some noise of width `w`, with `J` members of side `N`, hides a secret of `K` bits for a uniform list. -/
def ThinNoiseHides (K J N : ℕ → ℕ) (w : ℕ → ℝ) : Prop :=
  ∃ noise : ∀ n, Law (Fam (Fin (J n)) (Fin (N n)) (Fin (N n))),
    (LooksUniform fun n => noisy (unif (Fin (K n) → Fam (Fin (J n)) (Fin (N n)) (Fin (N n)))) (noise n)) ∧
    ∀ᶠ n in atTop, ∀ E ∈ (noise n).support, Thin (w n) E

/-- The security parameter may be replaced by a power of it. -/
theorem ThinNoiseHides.at_power {a d m e : ℕ} {w : ℕ → ℝ} (h : ThinNoiseHides (· ^ a) (· ^ d) (· ^ m) w) (pos : 0 < e) :
    ThinNoiseHides (· ^ (e * a)) (· ^ (e * d)) (· ^ (e * m)) fun n => w (n ^ e) := by
  obtain ⟨noise, hides, thin⟩ := h
  have large : ∀ᶠ n : ℕ in atTop, n ≤ (n ^ e) ^ 1 := .of_forall fun n => (Nat.le_self_pow pos.ne' n).trans (pow_one _).ge
  simp only [pow_mul]
  exact ⟨fun n => noise (n ^ e), Indistinguishable.comp hides (· ^ e) large, (tendsto_of_le_pow large).eventually thin⟩

theorem thin_of_mem_uniformBorder {J N u : ℕ} {w : ℝ} {E : Fin J → Mat N} (h : E ∈ (uniformBorder J N u u).support)
    (le : u ≤ w * N) : Thin w fun j r c => E j r c := by
  simp only [uniformBorder, Law.bind_eq, Law.pure_eq, Law.mem_support_bind, Law.support_pure, Finset.mem_singleton] at h
  obtain ⟨P₁, -, P₂, -, Q₁, -, Q₂, -, rfl⟩ := h
  exact ⟨fun r p => ∑ k, P₁ r k * Q₁ p.1 k p.2, fun c p => ∑ k, Q₂ p.1 p.2 k * P₂ k c,
    RankLE.of_factors (fun r k => P₁ r k) (fun k p => Q₁ p.1 k p.2) (by simpa using le) fun _ _ => rfl,
    RankLE.of_factors (fun c k => P₂ k c) (fun k p => Q₂ p.1 p.2 k) (by simpa using le)
      fun _ _ => Finset.sum_congr rfl fun _ _ => mul_comm .., fun _ _ _ => rfl⟩

/-- **Proposition 10.4,** as Section 17 uses it. The length of the secret depends on neither the number of members nor
their size. -/
theorem independent_noise (hard : Assumption) (θ : ℕ) :
    ∃ a, ∀ d, ∀ᶠ m in atTop, ThinNoiseHides (· ^ (a : ℕ)) (· ^ (d : ℕ)) (· ^ (m : ℕ)) fun n => 1 / (n : ℝ) ^ θ := by
  obtain ⟨δ, pos, hard⟩ := hard
  obtain ⟨a, hides⟩ := border_noise_hides δ pos hard θ
  refine ⟨a, fun d => ?_⟩
  obtain ⟨m₀, hides⟩ := eventually_atTop.1 (hides d)
  filter_upwards [eventually_ge_atTop (m₀ + θ)] with m large
  obtain ⟨m, rfl⟩ : ∃ m', m = m' + θ := ⟨m - θ, by omega⟩
  refine ⟨fun n => uniformBorder (n ^ d) (n ^ (m + θ)) (n ^ m) (n ^ m), hides m (by omega), ?_⟩
  filter_upwards [eventually_gt_atTop 0] with n hn E hE
  refine thin_of_mem_uniformBorder (E := E) hE ?_
  rw [Nat.cast_pow, Nat.cast_pow, pow_add, one_div_mul_eq_div, mul_div_cancel_right₀ _ (by positivity)]

end BeyondAlekhnovich.MinRank
