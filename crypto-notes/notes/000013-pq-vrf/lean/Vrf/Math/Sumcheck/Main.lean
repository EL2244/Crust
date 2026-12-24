import Vrf.Math.Sumcheck.Witness.Pins
/-! # Multilinear extensions and sumcheck rounds: the theorems -/
namespace Vrf.Math.Sumcheck
open Function Finset
theorem extends_hold : Extends := fun K ι _ _ _ => by
  refine ⟨⟨fun f => ⟨mle_vertex f, degEach_mle f⟩, fun F h => funext fun x => ?_⟩, fun F x => ⟨fun r => part_univ_eq r F x,
    part_univ_one F x, fun a => ⟨part_empty a F x, fun S j hj => ⟨part_insert a F x hj, fun _ h => h.round a x hj⟩⟩⟩,
    fun d g t => ⟨fun h r => eqStepD_honest h r t, fun h => plainStepD_honest h t⟩, fun _ r c c₁ c₂ t => ?_⟩
  · rw [← part_univ_eq x F x]
    induction (univ : Finset ι) using Finset.induction with
    | empty => exact (part_empty _ F x).symm
    | insert j S hj ih =>
      rw [part_insert _ F x hj, ih]
      simpa [round, eqW] using (h.round (eqW x) x hj).eval_one (x j)
  · have : (2 : K) = 0 := CharTwo.two_eq_zero
    simp only [eqStep, eqStepD, plainStep, plainStepD, smul_eq_mul, Fin.sum_univ_succ]
    constructor <;> simp
    · linear_combination (r * (c₁ + c₂)) * this
    · linear_combination (t * (c₁ + c₂)) * this
theorem sound : Sound := fun _ _ _ _ _ =>
  ⟨fun _ _ _ x _ hj _ => ⟨fun h => ⟨fun a _ hg f n => round_sound h a x hj hg f n, fun r m n => eqStepD_sound h r x hj n m⟩,
    fun h c₀ m n => plainStepD_sound h x hj n c₀ m⟩,
  fun _ _ x h => alive_empty h x, fun _ x => ⟨⟨Alive.univ, fun h => ⟨x, fun _ _ => rfl, h⟩⟩, fun _ _ _ hj h al => al.fix h hj⟩,
  fun _ _ _ _ _ _ => combine_allBut⟩
theorem pins : Witness.Pins := Witness.pins
theorem reached : Witness.Reached := Witness.reached
end Vrf.Math.Sumcheck
