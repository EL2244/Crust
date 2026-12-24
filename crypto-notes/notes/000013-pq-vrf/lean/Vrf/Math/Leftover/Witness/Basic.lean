import Vrf.Math.Leftover.Main
/-! # Witnesses and controls -/
namespace Vrf.Leftover
open Classical Common
open scoped ENNReal

/-- A uniform difference is flat for every subgroup; a zero difference is flat only for the trivial one. -/
theorem flat_pins (G : Type) [AddCommGroup G] [Fintype G] (K : AddSubgroup G) :
    Flat K (unif G) ∧ (Flat K (.pure 0) ↔ K = ⊥) := by
  refine ⟨(characters G K _).2 fun k _ => unif_map_equiv (Equiv.addRight k), ?_⟩
  simp only [Flat, PMF.pure_apply_self, mul_one, PMF.toOuterMeasure_pure_apply, SetLike.mem_coe, zero_mem, if_true, Nat.cast_le_one]
  rw [← Nat.card_eq_fintype_card, AddSubgroup.card_le_one_iff_eq_bot]
/-- Control: a constant map into two values is not universal. -/
theorem constant_fails : ¬ Universal (PMF.pure ()) fun _ (_ : Bool) => true := fun h => by
  simpa using h true false (by simp)
/-- Control: a fixed state is as lumpy as can be, so the term for bad pairs is needed. -/
theorem point_lumps : lump (⊤ : AddSubgroup (ZMod 2)) (PMF.pure ()) 1 (fun _ => 0) ≠ 0 := fun h => by
  have := (tests _ _ _ (⊤ : AddSubgroup (ZMod 2)) (PMF.pure ()) 1 (fun _ => ()) (fun _ => 0) (fun _ g => ind (g = 1))
    fun _ _ => ind_le_one _).2.1
  simp only [lump] at h
  simp only [h, mean_pure, Pi.one_apply, one_mul, add_zero, zero_add, ind_neg (zero_ne_one (α := ZMod 2)), nonpos_iff_eq_zero,
    mean_ind_eq_zero] at this
  exact this ⟨1, trivial⟩ (by simp) rfl
/-- Pin: from 6 to 4 (g/q = 2/3), with both coins. -/
theorem rescale_pin : (List.range 6).map (fun a => (rescale 3 4 (0 : Fin 2) (a : ZMod 6), rescale 3 4 (1 : Fin 2) (a : ZMod 6))) =
    [(3, 0), (0, 0), (1, 1), (1, 2), (2, 2), (3, 3)] := by decide
end Vrf.Leftover
