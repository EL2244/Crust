import PlainMinRank.Relations.Flooding
import PlainMinRank.Decomposition

/-!
# The sizes in Lemmas 11.2 to 11.4

All sizes are given by their logarithms.
-/

noncomputable section
namespace PlainMinRank.Relations
open Exponents

/-- The conclusion of Lemma 11.2(a), for middles of up to `N` bits. The lengths lose a few factors `2 ^ e`, and the inner
dimensions gain a factor `2 ^ t`. -/
def Contracts (𝒟 : Tests) (ε : ℝ) (N e t : ℕ) : Prop :=
  ∀ g m b p w, g + (m + (b + p)) ≤ N → e ≤ g → e ≤ p → e ≤ w → 2 * e + m ≤ g + w → 2 * e + b ≤ p + w →
    𝒟.HomogeneousRelation (V := Fin (2 ^ g) → Fin (2 ^ b) → Mat (2 ^ p) (2 ^ m)) ε (2 ^ (4 * e))
      (contracted (2 ^ (g - t)) (2 ^ (p - t)) (2 ^ (w - t)))

variable {𝒟 : Tests} {ε : ℝ} {N e t : ℕ}

/-- The decomposition has matrices of side `2 ^ h`, and `e` more bits join their rows and columns. The planted solution has rank
at most `2 ^ (d + 1)`. -/
theorem contracts {μ γ : ℝ} {ρ lam c M F ν z h d : ℕ} (can : 𝒟.CanDecompose ε ρ lam c M F ν z)
    (system : 𝒟.PlantedSystem ε μ γ (h + e)) (ends : ν ≤ h) (moved : h + d + t = e) (fits : N + 2 * e + 2 * ν ≤ F * ν)
    (equations : ((3 * ν + (e + e) : ℕ) : ℝ) ≤ (h + e : ℕ) * μ) (rank : (μ - 1 - 2 * γ) * (h + e : ℕ) ≤ (d + 1 : ℕ)) :
    Contracts 𝒟 (ε + (2 ^ (3 * h) : ℕ) * ε) N e t := by
  intro g m b p w width hg hp hw columns members
  have hz := can.z_large
  have := can.z_le
  have cuts : e + (g + (m + (b + p)) + e) + 1 ≤ 2 ^ (z - 1) := by
    have := (Nat.le_self_pow two_ne_zero _).trans can.width_small
    have := Nat.two_pow_pred_mul_two (show 0 < z by omega)
    omega
  have relation := contraction (e := e) (g := g) (m := m) (b := b) (p := p) (w := w - e) (r₀ := 2 ^ (d + 1)) (r₁ := 2 ^ (h - 1))
    (can.decomposition (by omega) ends (by omega)) (Tests.Mimics.weaken system fun H ⟨W, solves, ne, low⟩ =>
      ⟨W, solves, ne, Nat.cast_le.1 (low.trans (rpow_le rank))⟩) ?_ ?_ ?_ hg hp (by omega) (by omega)
  · simp only [← pow_add] at relation
    rw [show d + 1 + (g - e + (h - 1)) = g - t by omega, show d + 1 + (p - e + (h - 1)) = p - t by omega,
      show d + 1 + (w - e + (h - 1)) = w - t by omega] at relation
    exact relation.mono le_rfl (Nat.pow_le_pow_right two_pos (by omega)) fun _ h => h
  · rw [← pow_add, ← pow_add, power_eq]
    exact Nat.cast_le.1 ((le_rpow equations).trans (Nat.le_ceil _))
  · rw [← pow_add, ← pow_add, show e + (h - 1) = h + e - 1 by omega]
    exact (Nat.two_pow_pred_add_two_pow_pred (by omega)).le
  · exact mul_le cuts le_rfl (by omega)

/-- **Lemma 11.4.** The length is `m / w`, up to the factor `2 ^ (11 e)`. -/
theorem Contracts.floodedRelation (h : Contracts 𝒟 ε N e t) (three : 3 ≤ t) (gain : t ≤ e) (rare : 1 / 2 ^ 2 ^ (e - 1) ≤ ε)
    {p m b w K : ℕ} {ε' : ℝ} (fits : 7 * e + 2 * m + b + p ≤ N) (hp : e ≤ p) (hw : e ≤ w) (hm : w ≤ m)
    (members : 2 * e + b ≤ p + w) (length : 11 * e + m ≤ K + w) (loss : (2 ^ (e + 1) : ℕ) * ε ≤ ε') :
    𝒟.FloodedRelation ε' (2 ^ p) (2 ^ m) (2 ^ b) (2 ^ K) (2 ^ (p - t)) (2 ^ w) := by
  obtain ⟨g, hg⟩ : ∃ g, g + w = 2 * e + m := ⟨2 * e + m - w, by omega⟩
  -- Lemma 11.2 is used twice: for a list of `w × m` matrices, and for the families to which they are attached.
  have thin := lowRank (h g m 0 w w (by omega) (by omega) hw hw (by omega) (by omega)) 0
    (by simpa using Nat.pow_lt_pow_right one_lt_two (show g - t < g by omega))
  have both := attach_factor (n := 2 ^ (e - 1)) (h (4 * e + g + 1) m b p w (by omega) (by omega) hp hw (by omega) members) thin
    (by have := le (show 4 * e + g + 1 - t ≤ 4 * e + g by omega); simp only [Fintype.card_fin, ← pow_add]; omega)
    (by have := mul_le le_rfl le_rfl (show w - t + 3 ≤ w by omega); have := le (show e - 1 + 1 ≤ w by omega); omega)
  refine flood (Tests.Mimics.mono (both.noisyRelation ⟨0, 0, 0, funext fun _ => by simp⟩ (2 ^ (e - 1)) ?_) (le_trans ?_ loss))
  · simp only [Fintype.card_fin, ← pow_add]
    exact le (by omega)
  · have hybrids : 1 + 2 ^ (e - 1) * 3 ≤ 2 ^ (e + 1) := by
      have := mul_le le_rfl le_rfl (show e - 1 + 2 ≤ e + 1 by omega)
      have := (e - 1).two_pow_pos
      omega
    calc _ ≤ ε + (2 ^ (e - 1) : ℕ) * (ε + ε + ε) := by gcongr
      _ ≤ _ := loss_le (le_trans (by positivity) rare) hybrids (by generalize 2 ^ (e - 1) = n; push_cast; ring)

end PlainMinRank.Relations
