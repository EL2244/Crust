import Vrf.Math.Sumcheck.Main
/-! # A false claim about a product of two extensions -/
noncomputable section
namespace Vrf.Math.Sumcheck.Witness
open Classical Function Finset
instance : Fact (Nat.Prime 7) := ⟨by decide⟩
/-- F(x) = x² in one variable modulo 7. -/
def sq (x : Unit → ZMod 7) : ZMod 7 := x () * x ()
/-- F has degree 2. Its sum over the bit is 1 with plain weights, and 3 with the weights of eq at 3. The message 5t + 1 meets
the check for the false claims 0 and 2 of these two rounds, and it passes at exactly two challenges. In the second round no message passes at more. -/
def Rounds : Prop := DegEach 2 sq ∧ part oneW {()} sq 0 = 1 ∧ part (eqW fun _ => 3) {()} sq 0 = 3 ∧
  (∀ t, part oneW ∅ sq (update 0 () t) = t * t) ∧
  (let g : ZMod 7 → ZMod 7 := fun t => 5 * t + 1
   IsPoly 2 g ∧ oneW () false * g 0 + oneW () true * g 1 = 0 ∧ (univ.filter fun t => g t = t * t) = {2, 3}) ∧
  (univ.filter fun t => eqStepD (3 : ZMod 7) 2 ![5, 0] t = t * t) = {2, 3} ∧
  ∀ m : Fin 2 → ZMod 7, AllBut 2 fun t => eqStepD (3 : ZMod 7) 2 m t ≠ t * t
theorem rounds : Rounds := by
  have p : ∀ a, part a {()} sq 0 = a () true := fun a => by
    have := part_insert a sq 0 (notMem_empty ())
    simpa [round, part_empty, sq] using this
  have d : DegEach 2 sq := fun x j => by simpa [sq] using IsPoly.id.mul IsPoly.id
  refine ⟨d, p _, p _, fun t => by simp [part_empty, sq],
    ⟨⟨Polynomial.C 5 * Polynomial.X + 1, by compute_degree!, by simp⟩, by decide, by decide⟩, by decide, fun m => ?_⟩
  simpa [part_empty, sq] using (((sound (ZMod 7) Unit).1 2 sq ∅ 0 () (notMem_empty _) 2).1 d).2 (fun _ => 3) m
    fun h => absurd (h.trans (p _)) (by decide)
end Vrf.Math.Sumcheck.Witness
