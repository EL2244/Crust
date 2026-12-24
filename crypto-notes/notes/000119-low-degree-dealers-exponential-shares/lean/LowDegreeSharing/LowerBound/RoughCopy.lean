import LowDegreeSharing.Definitions
import Shared.Probability.Basic
import Shared.LinearAlgebra.Logb

/-!
# A rough copy is enough (Section 2.2)

An observer who can recover the secret has an advantage of at least `τ + γ/2` in telling two secrets apart, and one from
whom it is hidden has at most `τ - γ/2`. A copy with an error below `γ/2` leaves them on opposite sides of `τ`.
-/

noncomputable section

namespace LowDegreeSharing

open Real

variable {δ ε : ℝ}

/-- `τ`: the middle of the gap. -/
def threshold (δ ε : ℝ) : ℝ := ε + gap δ ε / 2

theorem SmallErrors.gap_pos (h : SmallErrors δ ε) : 0 < gap δ ε := by
  rw [gap]; linarith [h.2.2]

theorem SmallErrors.logb_nonneg (h : SmallErrors δ ε) : 0 ≤ logb 2 (1 / gap δ ε) :=
  Real.logb_nonneg one_lt_two ((one_le_div h.gap_pos).2 (by rw [gap]; linarith [h.1, h.2.1]))

theorem SmallErrors.extraBits_lt (h : SmallErrors δ ε) : extraBits δ ε < 6 + 2 * logb 2 (1 / gap δ ε) + 1 :=
  Nat.ceil_lt_add_one (by linarith [h.logb_nonneg])

theorem SmallErrors.le_two_pow_extraBits (h : SmallErrors δ ε) : 64 / gap δ ε ^ 2 ≤ 2 ^ extraBits δ ε :=
  calc 64 / gap δ ε ^ 2 = 2 ^ ((6 : ℕ) + logb 2 (1 / gap δ ε) + logb 2 (1 / gap δ ε)) := by
        rw [rpow_add two_pos, rpow_add two_pos, rpow_natCast, rpow_logb two_pos (by norm_num) (one_div_pos.2 h.gap_pos)]
        ring
    _ ≤ 2 ^ (extraBits δ ε : ℝ) :=
      rpow_le_rpow_of_exponent_le one_le_two (le_trans (by push_cast; linarith) (Nat.le_ceil _))
    _ = _ := rpow_natCast _ _

theorem SmallErrors.six_le_extraBits (h : SmallErrors δ ε) : 6 ≤ extraBits δ ε :=
  (Nat.cast_le (α := ℝ)).1 (le_trans (by push_cast; linarith [h.logb_nonneg]) (Nat.le_ceil _))

/-- Shares or messages of `B` bits in total take at most `2 ^ B` values. -/
theorem card_le_of_size_le {n B : ℕ} {H : Fin n → Type} (h : ∑ i, logb 2 (Nat.card (H i)) ≤ B) :
    Nat.card (∀ i, H i) ≤ 2 ^ B := by
  rw [Nat.card_pi, ← Nat.cast_le (α := ℝ)]
  push_cast
  calc ∏ i, (Nat.card (H i) : ℝ) ≤ ∏ i, 2 ^ logb 2 (Nat.card (H i)) :=
        Finset.prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) fun i _ => le_rpow_logb one_lt_two _
    _ ≤ 2 ^ B := by
      rw [← rpow_sum_of_pos two_pos, ← rpow_natCast]
      exact rpow_le_rpow_of_exponent_le one_le_two h

variable {S G U V Y : Type} [Finite G] [Nonempty G] [Finite U] [Nonempty U]

/-- The error that comes of feeding `g` with `ρ u`, for a uniform seed `u`, in place of uniform randomness. -/
def copyError (g : G → Y) (ρ : U → G) : ℝ := statDist (law fun u => g (ρ u)) (law g)

/-- The substitution `ρ` gives a rough copy of the two maps: this is inequality (4.3). -/
def IsRoughCopy (δ ε : ℝ) (g₀ g₁ : G → Y) (ρ : U → G) : Prop := copyError g₀ ρ + copyError g₁ ρ < gap δ ε / 2

/-- One good approximation of the whole is good for every part. -/
theorem IsRoughCopy.part {g₀ g₁ : G → Y} {ρ : U → G} (h : IsRoughCopy δ ε g₀ g₁ ρ) (part : Y → V) :
    IsRoughCopy δ ε (fun r => part (g₀ r)) (fun r => part (g₁ r)) ρ :=
  lt_of_le_of_lt (add_le_add (statDist_map_le (law fun u => g₀ (ρ u)) (law g₀) part)
    (statDist_map_le (law fun u => g₁ (ρ u)) (law g₁) part)) h

/-- Whoever can recover the secret can tell two secrets apart. -/
theorem Reveals.le_statDist {view : S → G → V} (h : Reveals view δ) {s₀ s₁ : S} (distinct : s₀ ≠ s₁) :
    1 - 2 * δ ≤ statDist (law (view s₀)) (law (view s₁)) := by
  obtain ⟨recover, right⟩ := h
  have test := (close_statDist (law (view s₀)) (law (view s₁))).pr_le (recover · = s₀)
  have wrong : ((unif G).pr fun r => recover (view s₁ r) = s₀) ≤ (unif G).pr fun r => ¬recover (view s₁ r) = s₁ :=
    Law.pr_mono _ fun r h => h ▸ distinct
  simp only [pr_law, Law.pr_not] at test wrong
  linarith [right s₀, right s₁]

/-- **A rough copy shows who was allowed to learn the secret.** -/
theorem IsRoughCopy.allowed_iff {view : S → G → V} {s₀ s₁ : S} {ρ : U → G}
    (rough : IsRoughCopy δ ε (view s₀) (view s₁) ρ) (distinct : s₀ ≠ s₁) {allowed : Prop}
    (reveals : allowed → Reveals view δ) (hides : ¬allowed → Hides view ε) :
    allowed ↔ threshold δ ε < statDist (law fun u => view s₀ (ρ u)) (law fun u => view s₁ (ρ u)) := by
  have close (s : S) : Close (copyError (view s) ρ) (law fun u => view s (ρ u)) (law (view s)) := close_statDist _ _
  have up := (((close s₀).trans (close_statDist _ _)).trans (close s₁).symm).statDist_le
  have down := (((close s₀).symm.trans (close_statDist _ _)).trans (close s₁)).statDist_le
  simp only [IsRoughCopy, threshold, gap] at rough ⊢
  refine ⟨fun h => ?_, fun far => by_contra fun h => ?_⟩
  · linarith [(reveals h).le_statDist distinct]
  · linarith [hides h s₀ s₁]

end LowDegreeSharing
