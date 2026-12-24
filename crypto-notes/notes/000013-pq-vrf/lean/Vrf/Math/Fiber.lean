import Vrf.Core.Statement.Work
/-! # Masses of events, and fibres of additive maps under the uniform law -/
noncomputable section
namespace Vrf.Core
open Classical Common
open scoped ENNReal
variable {α β : Type} (p : PMF α)

theorem outer_le_one (s : Set α) : p.toOuterMeasure s ≤ 1 := by
  rw [PMF.toOuterMeasure_apply, ← p.tsum_coe]; exact ENNReal.tsum_le_tsum fun a => Set.indicator_le_self _ _ a
theorem outer_ne_top (s : Set α) : p.toOuterMeasure s ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (outer_le_one p s)
theorem mass_nonneg' (s : Set α) : 0 ≤ mass p s := ENNReal.toReal_nonneg
theorem mass_mono' {s t : Set α} (h : s ⊆ t) : mass p s ≤ mass p t := ENNReal.toReal_mono (outer_ne_top p t) (p.toOuterMeasure.mono h)
theorem mass_empty' : mass p ∅ = 0 := by simp [mass]
theorem mass_union' (s t : Set α) : mass p (s ∪ t) ≤ mass p s + mass p t := by
  rw [mass, mass, mass, ← ENNReal.toReal_add (outer_ne_top p s) (outer_ne_top p t)]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨outer_ne_top p s, outer_ne_top p t⟩) (MeasureTheory.measure_union_le s t)
/-- Outside the bad first draws, the event has mass at most ε. -/
theorem mass_bind_le {f : α → PMF β} {s : Set β} (B : Set α) {ε : ℝ} (hε : 0 ≤ ε) (h : ∀ a ∉ B, mass (f a) s ≤ ε) :
    mass (p.bind f) s ≤ mass p B + ε := by
  have : (p.bind f).toOuterMeasure s ≤ p.toOuterMeasure B + .ofReal ε := by
    rw [PMF.toOuterMeasure_bind_apply, PMF.toOuterMeasure_apply]
    calc _ ≤ ∑' a, (B.indicator p a + p a * .ofReal ε) := ENNReal.tsum_le_tsum fun a => by
          by_cases ha : a ∈ B
          · rw [Set.indicator_of_mem ha]
            exact le_add_right ((mul_le_mul_right (outer_le_one _ s) _).trans_eq (mul_one _))
          · exact le_add_left (mul_le_mul_right ((ENNReal.le_ofReal_iff_toReal_le (outer_ne_top _ s) hε).2 (h a ha)) _)
      _ = _ := by rw [ENNReal.tsum_add, ENNReal.tsum_mul_right, p.tsum_coe, one_mul]
  refine (ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨outer_ne_top p B, ENNReal.ofReal_ne_top⟩) this).trans_eq ?_
  rw [ENNReal.toReal_add (outer_ne_top p B) ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hε, mass]
theorem mass_prop (E : α → Prop) : mass (p.bind fun a => pure (E a)) {True} = mass p {a | E a} := by
  rw [mass, mass, show (p.bind fun a => pure (E a)) = p.map E from rfl, PMF.toOuterMeasure_map_apply]
  congr 2; ext a; simp
/-- A fibre of an additive map has mass at most one over the size of any set inside its range. -/
theorem mass_fiber {A B ι : Type} [AddCommGroup A] [Fintype A] [AddCommGroup B] [Fintype ι] [Nonempty ι] (φ : A →+ B) (b : B)
    (f : ι → A) (hf : Function.Injective (φ ∘ f)) : mass (unif A) {a | φ a = b} ≤ 1 / Fintype.card ι := by
  obtain ⟨i0⟩ := ‹Nonempty ι›
  have : Fintype.card {a | φ a = b} * Fintype.card ι ≤ Fintype.card A := by
    rw [← Fintype.card_prod]
    refine Fintype.card_le_of_injective (fun x => x.1.1 + f x.2) ?_
    rintro ⟨⟨a, ha⟩, i⟩ ⟨⟨a', ha'⟩, j⟩ e
    have e' := congrArg φ e
    simp only [map_add, show φ a = b from ha, show φ a' = b from ha', add_right_inj] at e'
    obtain rfl : i = j := hf e'
    obtain rfl : a = a' := add_right_cancel e
    rfl
  rw [mass, PMF.toOuterMeasure_uniformOfFintype_apply, ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast,
    div_le_div_iff₀ (by exact_mod_cast Fintype.card_pos) (by exact_mod_cast Fintype.card_pos), one_mul]
  exact_mod_cast this
end Vrf.Core
