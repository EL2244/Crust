import Vrf.Ring.Statement.Maps
namespace Vrf.Ring
open Vrf.Ascon

theorem inMap_injective : Function.Injective inMap := (injective_iff_map_eq_zero inMap).2 fun k h => by
  have h' : inLanes k.1 k.2.1 (half k.2.2) = 0 := h
  refine Prod.ext (congrFun h' 0) (Prod.ext (congrFun h' 4) (funext fun j => ?_))
  have hj : ((j.val : ℕ) : ZMod 64).val = j.val := ZMod.val_cast_of_lt (by have := j.2; omega)
  have := congrFun (congrFun h' 2) (j.val : ZMod 64)
  simpa [inLanes, half, hj] using this
theorem mem_ker_outMap (k : KeyBits) : k ∈ outMap.ker ↔ k.1 = 0 ∧ k.2.1 = 0 := by
  constructor
  · intro h
    have h' : lin (outLanes k.1 k.2.1 0) = 0 := h
    have := congrArg unlin h'
    rw [unlin_lin, show unlin (0 : State (ZMod 2)) = 0 by
      have := unlin_add (0 : State (ZMod 2)) 0; simpa using this] at this
    exact ⟨congrFun this 3, congrFun this 4⟩
  · rintro ⟨h1, h2⟩
    show lin (outLanes k.1 k.2.1 0) = 0
    rw [h1, h2]; ext i j; fin_cases i <;> simp [lin, spread, outLanes]
theorem mapsFit : MapsFit := by
  refine ⟨by simp [ZMod.card], by simp only [Fintype.card_fun, ZMod.card, Fintype.card_fin, ← pow_mul], inMap_injective, ?_, fun _ _ => rfl⟩
  have e : outMap.ker ≃ (Fin 32 → ZMod 2) :=
    ⟨fun k => k.1.2.2, fun x => ⟨(0, 0, x), (mem_ker_outMap _).2 ⟨rfl, rfl⟩⟩, fun k => Subtype.ext (by
      obtain ⟨h1, h2⟩ := (mem_ker_outMap _).1 k.2
      exact Prod.ext h1.symm (Prod.ext h2.symm rfl)), fun _ => rfl⟩
  rw [Nat.card_congr e]; simp

end Vrf.Ring
