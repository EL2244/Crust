import SailArm.Ends
import SailArm.Inhabit
import Compose.Met
/-! # The premises of Ends can hold -/
noncomputable section
namespace SailArm
open Sail Armv9 Armv9.Functions Register Isa Isa.Core Isa.A64 Isa.A64.Decode

open Compose

/-- The premises of Ends on the first state -/
def Ready (p : Program) (I : Image) (base : W) (dat : Nat → W) (fs : List Need) (s : State) (may : May) : Prop :=
  ∃ T σ, I.loaded p T (I.sym base dat) base σ ∧ Rel T s σ ∧ (∀ f ∈ fs, f.holds T σ) ∧ ∀ st a, may st a → T.can (if st then (·.w) else (·.r)) a
theorem Ends.use {base : W} (h : Ends p I base dat fs s may Q) (b : ∀ t, Q t → Away I base t.rip) (r : Ready p I base dat fs s may) : ∃ T σ τ s' code, Rel T s σ ∧ Walk T code may σ τ ∧ Rel T s' τ ∧ Q s' :=
  let ⟨T, σ, l, R, F, M⟩ := r; let ⟨τ, s', x⟩ := h b T σ l R F M; ⟨T, σ, τ, s', _, R, x⟩

def flags : List (Loc × Nat) := [nLoc, zLoc, cLoc, vLoc, ditLoc].map (·, 2)
theorem placed (data) {may : May} (small : 4 * I.words.length ≤ 2 ^ 21) (res : resolved I data p.code = true) (low : Low may) (M : ∀ a : W, a.toNat < 4 * I.words.length → s.mem a = (I.words.getD (a.toNat / 4) 0).extractLsb' (8 * (a.toNat % 4)) 8)
    (R : Rel twoBlocks s σ) : I.loaded p twoBlocks (I.sym 0 fun j => .ofNat 64 (data.getD j 0)) 0 σ ∧ ∀ st a, may st a → twoBlocks.can (if st then (·.w) else (·.r)) a := by
  have pg (va : W) (h : va.toNat < 2 ^ 21) : twoBlocks.at va = some ⟨0x40000000 + 4096 * (va.toNat / 4096), true, false, true⟩ := if_pos (by omega)
  have pg' (va : W) (h : 2 ^ 21 ≤ va.toNat) (h' : va.toNat < 2 ^ 22) : twoBlocks.at va = some ⟨0x40000000 + 4096 * (va.toNat / 4096), true, true, false⟩ := (if_neg (by omega)).trans (if_pos (by omega))
  refine ⟨⟨by simp; omega, fun _ => rfl, fun k => I.words.getD k 0, fun k l => ?_, fun k w h _ => by simp [h], fun i x d l disp hx mn ho => ?_⟩, fun st a m => ?_⟩
  · have t (j) (hj : j < 4) : (0 + BitVec.ofNat 64 (4 * k) + BitVec.ofNat 64 j : W).toNat = 4 * k + j := by simp; omega
    have t0 := t 0 (by omega); rw [BitVec.add_zero] at t0
    refine ⟨by omega, ⟨_, pg _ (by omega), rfl⟩, fun j hj => ?_⟩
    rw [← pa_add _ _ _ (by omega), R.mem _ ⟨_, pg _ (by rw [t j hj]; omega), rfl⟩, M _ (by rw [t j hj]; omega)]
    simp only [t j hj, show (4 * k + j) / 4 = k by omega, show (4 * k + j) % 4 = j by omega]
  · have := List.all_eq_true.1 res (x, i) (List.mem_zipIdx_iff_getElem?.2 hx)
    simp only [mn, ho, Option.all_some, decide_eq_true_eq] at this; cases l <;> exact this
  · have := low st a m
    by_cases c : a.toNat < 2 ^ 21
    · cases st; (exact ⟨_, pg a c, rfl⟩); (have := this.2 rfl; omega)
    · cases st <;> exact ⟨_, pg' a (by omega) this.1, rfl⟩

theorem admits (data) (small : 4 * I.words.length ≤ 2 ^ 21) (res : resolved I data p.code = true) :
    Admits (Ready p I 0 (fun j => .ofNat 64 (data.getD j 0)) fs) (4 * I.words.length) (fun a => (I.words.getD (a.toNat / 4) 0).extractLsb' (8 * (a.toNat % 4)) 8) flags := fun s _ low M bits =>
  let ⟨σ, R, N⟩ := witness s fun l h => bits (l, 2) (List.mem_map_of_mem (f := (·, 2)) h); let z := placed data small res low M R; ⟨twoBlocks, σ, z.1, R, fun f _ => N f, z.2⟩

end SailArm
