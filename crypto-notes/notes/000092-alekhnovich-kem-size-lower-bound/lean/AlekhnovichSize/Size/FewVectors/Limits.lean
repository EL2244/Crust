import AlekhnovichSize.Size.FewVectors.Orders
import AlekhnovichSize.Size.FewVectors.Channel

/-! # Limits that follow from the orders of the parameters -/

noncomputable section
namespace AlekhnovichSize.FewVectors
open Filter Real Topology

variable {l : Filter ℕ} {P : ℕ → Exchange} {c : ℕ} {φ α τA τB κA κB : ℝ}

/-- Inequality (A.3) in the limit. -/
theorem prange_limit {n r t : ℕ → ℕ} {ν κ τ : ℝ} [l.NeBot] (large : l ≤ atTop) (ν0 : 0 < ν) (κ0 : 0 < κ)
    (hn : Tendsto (fun lam : ℕ => (n lam / lam ^ 2 : ℝ)) l (𝓝 ν)) (hr : Tendsto (fun lam : ℕ => (r lam / lam ^ 2 : ℝ)) l (𝓝 κ))
    (ht : Tendsto (fun lam : ℕ => (t lam / lam : ℝ)) l (𝓝 τ))
    (resists : ∀ᶠ lam in l, ResistsPrange (n lam) (r lam) (t lam) (nearly lam)) : 1 ≤ τ * logb 2 (ν / κ) := by
  have sparse := ht.div_atTop (tendsto_natCast_atTop_atTop.mono_left large)
  have hn := hn.sub sparse
  have hr := hr.sub sparse
  simp only [div_div, ← sq, ← sub_div, sub_zero] at hn hr
  have loss : Tendsto (fun lam : ℕ => logb 2 lam ^ 2 / lam) atTop (𝓝 0) := by growth
  have limit := (ht.mul (((hn.div hr κ0.ne').log (by positivity)).div_const (log 2))).add (loss.mono_left large)
  refine (ge_of_tendsto limit ?_).trans_eq (add_zero _)
  filter_upwards [resists, hr.eventually_const_lt κ0, large (eventually_gt_atTop 0)] with lam resists light (pos : 0 < lam)
  have := resists.weight (by exact_mod_cast sub_pos.1 ((div_pos_iff_of_pos_right (by positivity)).1 light))
  rw [Pi.div_apply, div_div_div_cancel_right₀ (by positivity), div_mul_eq_mul_div, ← add_div, one_le_div (by positivity)]
  exact sub_le_iff_le_add.1 this

namespace Scales
variable (s : Scales l P α τA τB κA κB) (h : Family l P c φ)
include s

theorem length : Tendsto (fun lam : ℕ => ((P lam).n / lam ^ 2 : ℝ)) l (𝓝 (κA + κB)) := by
  simpa only [Exchange.n, Nat.cast_add, add_div] using s.kA.add s.kB

theorem product :
    Tendsto (fun lam : ℕ => ((P lam).ℓA * (P lam).ℓB * ((P lam).kA * (P lam).kB) / lam ^ 5 : ℝ)) l (𝓝 (α * (κA * κB))) :=
  (s.table.mul (s.kA.mul s.kB)).congr fun _ => by ring

include h

theorem table_mul_le {a b : ℝ} (lt : α * a < b) : ∀ᶠ lam : ℕ in l, (P lam).ℓA * (P lam).ℓB * a ≤ b * lam := by
  filter_upwards [(s.table.mul_const a).eventually_lt_const lt, h.large (eventually_gt_atTop 0)] with lam lt (pos : 0 < lam)
  rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)] at lt
  exact lt.le

theorem table_grows : Tendsto (fun lam => (P lam).ℓA * (P lam).ℓB) l atTop := by
  refine (tendsto_natCast_atTop_iff (R := ℝ)).1
    ((s.table.pos_mul_atTop s.positive.1 (tendsto_natCast_atTop_atTop.mono_left h.large)).congr' ?_)
  filter_upwards [h.large (eventually_gt_atTop 0)] with lam (pos : 0 < lam)
  rw [div_mul_cancel₀ _ (by positivity), Nat.cast_mul]

/-- The hypotheses of Lemma A.10 hold. -/
theorem regime : Regime (l.map P) (τA * τB / (κA + κB)) := by
  obtain ⟨-, τA0, τB0, κA0, κB0⟩ := s.positive
  have pos : ∀ᶠ lam in l, 0 < lam := h.large (eventually_gt_atTop 0)
  have few : Tendsto (fun lam : ℕ => ((P lam).ℓA / lam : ℝ)) l (𝓝 0) := by
    refine squeeze_zero' (.of_forall fun _ => by positivity) ?_
      (Tendsto.mono_left (show Tendsto (fun lam : ℕ => 1 / logb 2 lam ^ 2) atTop (𝓝 0) by growth) h.large)
    filter_upwards [h.few, pos] with lam few pos
    rwa [div_le_iff₀ (by positivity), one_div_mul_eq_div]
  have fewer {t : ℕ → ℕ} {τ : ℝ} (τ0 : 0 < τ) (ht : Tendsto (fun lam : ℕ => (t lam / lam : ℝ)) l (𝓝 τ)) :
      Tendsto (fun lam => ((P lam).ℓA / t lam : ℝ)) l (𝓝 0) :=
    (zero_div τ ▸ few.div ht τ0.ne').congr' (pos.mono fun lam pos => div_div_div_cancel_right₀ (by positivity) ..)
  refine ⟨by positivity, h.sound.mono fun _ h => h.toAdmissible, tendsto_map'_iff.2 ?_, tendsto_map'_iff.2 (fewer τA0 s.tA),
    tendsto_map'_iff.2 (fewer τB0 s.tB)⟩
  refine ((s.tA.mul s.tB).div s.length (by positivity)).congr' (pos.mono fun lam pos => ?_)
  simp only [Pi.div_apply, div_mul_div_comm, ← sq]
  exact div_div_div_cancel_right₀ (by positivity) ..

end Scales
end AlekhnovichSize.FewVectors
