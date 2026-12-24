import VrfRefine.Rotatable.Statement.Games
import VrfRefine.Rotatable.Proof.Model
import Vrf.Transparency.Proof.Bytes.Ok
/-! # Few tables stall -/
noncomputable section
namespace VrfRefine.Rotatable
open Classical Vrf.Transparency.Bytes Vrf.Vole Vrf.Math Common MeasureTheory Finset
variable {cap : ℕ}

theorem tries (a b : ℕ) (T : Fin (2 ^ cap) → Prop) :
    (uniform cap).real {g | ∃ h < a, ∀ i < b, ¬ T (g (.last h i))} ≤ a * (1 - frac T) ^ b := by
  have : IsProbabilityMeasure (uniform cap) := by unfold uniform; infer_instance
  have one : ((unif (Fin (2 ^ cap))).toMeasure {v | ¬ T v}).toReal = 1 - frac T := by
    rw [unif, PMF.toMeasure_uniformOfFintype_apply _ .of_discrete, frac_eq_card, ENNReal.toReal_div, eq_sub_iff_add_eq,
      ENNReal.toReal_natCast, ENNReal.toReal_natCast, ← add_div, div_eq_one_iff_eq (by simp), ← Nat.cast_add, Fintype.card_subtype,
      add_comm]
    exact congrArg _ (by convert card_filter_add_card_filter_not (s := univ) T; rfl)
  have row (h) : (uniform cap).real {g | ∀ i < b, ¬ T (g (.last h i))} = (1 - frac T) ^ b := by
    have inj : Function.Injective (Pt.last h) := fun _ _ e => (Pt.last.inj e).2
    rw [show {g : Table cap | ∀ i < b, ¬ T (g (.last h i))} = Set.pi ((range b).map ⟨_, inj⟩ : Finset Pt) fun _ => {v | ¬ T v} from
      Set.ext fun g => by simp, Measure.real, uniform, Measure.infinitePi_pi _ fun _ _ => .of_discrete, prod_map, ← one,
      ← ENNReal.toReal_pow]
    exact congrArg _ ((prod_const ((unif (Fin (2 ^ cap))).toMeasure {v | ¬ T v})).trans (congrArg _ (card_range b)))
  rw [show {g : Table cap | ∃ h < a, ∀ i < b, ¬ T (g (.last h i))} = ⋃ h ∈ range a, {g | ∀ i < b, ¬ T (g (.last h i))} from
    Set.ext fun g => by simp]
  exact (measureReal_biUnion_finset_le ..).trans_eq (by simp [row])
theorem seldom_all : Seldom := fun cap hc => by
  have := tries (cap := cap) (2 ^ 256) (2 ^ 32) fun v => let x := field v.val 0 137
    field x 128 9 = 0 ∧ x % 2 ^ 121 ≠ 0 ∧ (copath (bits spotNo x)).length ≤ 106
  rw [Nat.cast_pow, Nat.cast_ofNat, show frac _ = passes from ?_] at this
  · exact this
  refine .trans (frac_congr fun v => ?_) ((frac_last hc fun c => c ≠ 0 ∧ (copath c).length ≤ 106).trans ?_)
  · have e : (bits spotNo (field v.val 0 137) : G.Chal) = bits spotNo v.val := by
      rw [field, pow_zero, Nat.div_one]; exact bits_mod (fun k => (spotNo_lt k).trans (by omega)) _
    simp only [ne_eq, ← chal_zero, e]
    exact and_congr_left' (by simp only [field]; omega)
  · rw [passes, frac_eq_card, card_chal, Nat.card_eq_fintype_card, Fintype.card_subtype, Nat.cast_pow, Nat.cast_ofNat]
end VrfRefine.Rotatable
