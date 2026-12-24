import PolyhedronDiameter.Dichotomy

/-!
# Sharing uses up the quota (the proof of Lemma 8.2, at one level)

Let `W` be a level with scale `q * h`, so that the next lower scale is `h`. Its elements begin a round with weight
`q * h`. Whenever the two windows fail to split `W`, they share many faces. Then some weight is given up, and in the
link of a shared face Φ is lower by half of that weight. Since Φ starts low and cannot become negative, this happens only a
few times.
-/

noncomputable section
namespace PolyhedronDiameter
open Finset Real

variable {V : Type*} [Fintype V] [DecidableEq V] {K L R : Family V} {W : Finset V} {w : V → ℝ} {ρ ε q h : ℝ} {k : ℕ}

local notation "n" => (Fintype.card V : ℝ)

/-- The state of a level after `k` steps have been made at it. The union of the current minor is `K`, the remaining
weights are `w`, and so the weight given up is `q * h * #W - ∑ x, w x`. -/
structure AfterSteps (ρ ε q h : ℝ) (W : Finset V) (k : ℕ) (K : Family V) (w : V → ℝ) : Prop where
  nonneg : 0 ≤ w
  le_start : w ≤ weightOn W (q * h)
  /-- Equation (8.2): Φ has fallen by half of the weight given up. -/
  fallen : Φ K w + (q * h * #W - ∑ x, w x) / 2 ≤ ε * (q * h) * n
  /-- Equation (8.3): each step has given up a fixed amount. -/
  spent : k * (lowerScale ρ h * (ρ ^ 2 * n / 4)) ≤ q * h * #W - ∑ x, w x

/-- The goal at each level: `L` and `R` split all of `W` but a small set `Y`. -/
def AlmostSplit (ρ ε h : ℝ) (L R : Family V) (W : Finset V) : Prop :=
  ∃ Y ⊆ W, #Y ≤ 4 * ε * n ∧ Split ρ h L R (W \ Y)

theorem SmallInside.afterSteps (small : SmallInside ε (q * h) K W) (scale : 0 ≤ q * h) :
    AfterSteps ρ ε q h W 0 K (weightOn W (q * h)) :=
  ⟨weightOn_nonneg W scale, le_rfl, by simpa [sum_weightOn, SmallInside] using small, by simp [sum_weightOn]⟩

namespace AfterSteps

/-- A step at another level does no harm. -/
theorem mono (state : AfterSteps ρ ε q h W k K w) (hL : IsComplex L) (le : L ⊆ K) : AfterSteps ρ ε q h W k L w :=
  { state with fallen := by linarith [state.fallen, hL.Φ_mono le state.nonneg] }

/-- Equation (8.4): little weight is ever given up. -/
theorem given_up_le (state : AfterSteps ρ ε q h W k K w) (hK : IsComplex K) :
    q * h * #W - ∑ x, w x ≤ 2 * ε * (q * h) * n := by
  linarith [state.fallen, hK.Φ_nonneg state.nonneg]

/-- So few elements have lost more than half of their weight. -/
theorem few_light (state : AfterSteps ρ ε q h W k K w) (hK : IsComplex K) (scale : 0 < q * h) :
    #{x ∈ W | w x < q * h / 2} ≤ 4 * ε * n := by
  have lost : ∑ x, weightOn {x ∈ W | w x < q * h / 2} (q * h / 2) x ≤ ∑ x, (weightOn W (q * h) x - w x) := by
    refine sum_le_sum fun x _ => ?_
    by_cases hx : x ∈ {x ∈ W | w x < q * h / 2}
    · rw [weightOn_apply, weightOn_apply, ite_eq_left hx, ite_eq_left (mem_filter.1 hx).1]
      linarith [(mem_filter.1 hx).2]
    · exact (weightOn_of_notMem hx).trans_le (sub_nonneg.2 (state.le_start x))
  rw [sum_sub_distrib, sum_weightOn, sum_weightOn] at lost
  exact le_of_mul_le_mul_left (by linarith [state.given_up_le hK]) scale

variable [Nonempty V]

/-- And there have been few steps. -/
theorem steps_le (state : AfterSteps ρ ε q h W k K w) (hK : IsComplex K) (pos : 0 < ρ) (le : ρ ≤ 1) (hh : 0 < h) :
    k ≤ 256 * ε * ℓ ρ * q / ρ ^ 4 := by
  have hn : 0 < n := Nat.cast_pos.2 Fintype.card_pos
  have hℓ := one_pos.trans_le (one_le_ℓ pos le)
  have total := state.spent.trans (state.given_up_le hK)
  unfold lowerScale at total
  generalize n = m at hn total
  refine ((le_div_iff₀ (by positivity)).2 total).trans_eq ?_
  field_simp
  ring

/-- **A step.** Either the windows `L` and `R` almost split the level, or the link of one of their common faces is a step
further on. -/
theorem step (state : AfterSteps ρ ε q h W k K w) (hK : IsComplex K) (hL : IsComplex L) (hR : IsComplex R) (sub : L ⊆ K)
    (pos : 0 < ρ) (le : ρ ≤ 1) (hq : 1 ≤ q) (hh : 0 < h) :
    AlmostSplit ρ ε h L R W ∨ ∃ T ∈ L ∩ R, ∃ w', AfterSteps ρ ε q h W (k + 1) (link K T) w' := by
  -- Set aside the elements that are short of weight, and apply the dichotomy to the others.
  obtain ⟨D, heavy, share⟩ | split := share_or_split hL hR pos le hh (W \ {x ∈ W | w x < q * h / 2})
  swap
  · exact .inl ⟨_, filter_subset _ _, state.few_light hK (mul_pos (one_pos.trans_le hq) hh), split⟩
  -- The elements of `D` give up the weight `σ` at which the shared faces were counted.
  have hb := (lowerScale_pos pos le hh).le
  have hσ := weightOn_nonneg D hb
  have afford : weightOn D (lowerScale ρ h) ≤ w := fun x => by
    by_cases hx : x ∈ D
    · have enough : ¬w x < q * h / 2 := fun light =>
        (mem_sdiff.1 (heavy hx)).2 (mem_filter.2 ⟨(mem_sdiff.1 (heavy hx)).1, light⟩)
      rw [weightOn_apply, ite_eq_left hx]
      linarith [lowerScale_le pos le hh, le_mul_of_one_le_left hh.le hq]
    · exact (weightOn_of_notMem hx).trans_le (state.nonneg x)
  obtain ⟨T, hT, falls⟩ := hK.exists_small_link (hL.inter hR) (inter_subset_left.trans sub) hσ (sub_nonneg.2 afford)
  rw [add_sub_cancel] at falls
  have remaining : ∑ x, (w - weightOn D (lowerScale ρ h)) x = ∑ x, w x - lowerScale ρ h * #D := by
    simp only [Pi.sub_apply, sum_sub_distrib, sum_weightOn]
  refine .inr ⟨T, hT, _, sub_nonneg.2 afford, (sub_le_self w hσ).trans state.le_start, ?_, ?_⟩
  · linarith [state.fallen, share.many]
  · rw [Nat.cast_succ]
    linarith [state.spent, mul_le_mul_of_nonneg_left share.large hb]

end AfterSteps
end PolyhedronDiameter
