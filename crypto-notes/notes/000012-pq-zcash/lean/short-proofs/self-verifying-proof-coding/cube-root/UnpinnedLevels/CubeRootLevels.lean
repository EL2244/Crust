import RecursiveGate.Shape
import ServiceChild.Mca
/-! The levels of the four circuit shapes and the two inner proofs at the cube-root radius meet Cube.Cert, and the mechanical check passes no seeded shape, that is, none that uses the polynomial-multiplier test. This folder is built at the cube-root radius, where rung(True, P) stands for P. -/
open Finset Classical
namespace Cube
/-- the words of the four circuit shapes (11 levels); `levels` adds the six levels of the two inner proofs -/
def outer : List (Array ℕ) := [#[13, 52, 1, 1, 8, 1, 1 * 2 ^ 32 + 206, 3, 6, 14, 63, 21, 4, 13, 44, 18, 3, 13, 33, 18], #[12, 50, 1, 0, 0, 1, 3 * 2 ^ 32 + 204, 3, 6, 14, 55, 21, 3, 12, 49, 19, 3, 12, 36, 18],
  #[17, 106, 1, 0, 0, 1, 2 * 2 ^ 32 + 400, 3, 7, 11, 252, 20, 4, 13, 64, 18, 5, 11, 44, 18], #[14, 106, 1, 0, 0, 1, 4 * 2 ^ 32 + 640, 2, 7, 10, 128, 18, 5, 10, 55, 14]]
def levels : List (ℕ × ℕ × ℕ × ℕ) := (outer.flatMap fun e => (RecursiveGate.shU e).s.lv.map fun x => (x.t * 2 ^ x.d, x.k, x.a, x.B)) ++ ([TowerProofs.HiddenFolds.s0, TowerProofs.HiddenFolds.s1, TowerProofs.HiddenFolds.s2].map fun x => (x.t * 2 ^ x.d, x.k, x.a, x.B)) ++ [TowerProofs.AgreeCount.u0, TowerProofs.AgreeCount.u1, TowerProofs.AgreeCount.s2].map fun x => (x.t * 2 ^ x.d, x.k, x.a, x.B)
theorem levels_ok : rung(True, levels.length = 17 ∧ (∀ e ∈ outer, RecursiveGate.shB e = true) ∧ ∀ x ∈ levels, Cert x.1 (x.2.1 - 1) x.2.2.1 x.2.2.2) := by decide +kernel
/-- the test lets no seeded shape pass -/
theorem unseeded {e} (h : RecursiveGate.shB e = true) : rung(True, ¬ e[3]! / 2 % 2 = 1) := rung(trivial, fun p => by
  have o := (RecursiveGate.shB_ok h).2.1; rw [RecursiveVerifier.Sx.Ok, RecursiveVerifier.Sx.pin (RecursiveGate.shOf_p p)] at o; unfold RecursiveGate.shOf at o; rw [if_pos p] at o
  have z : ∀ n D a, ¬ CorrAgreeCount.Cert n D a 0 0 0 := fun _ _ _ c => by simpa using c.2.2.2
  have u : (RecursiveGate.shP e).l0.cm = 0 ∧ (RecursiveGate.shP e).l0.cb = 0 ∧ (RecursiveGate.shP e).l0.cH = 0 := by unfold RecursiveGate.shP; cases RecursiveGate.lqOf e <;> exact ⟨rfl, rfl, rfl⟩
  dsimp only at o; split at o
  · have : ∃ q, (RecursiveGate.shP e).l0.ok q := by have := o.2.1; unfold RecursiveVerifier.chain at this; split at this <;> exact ⟨_, this.1⟩
    obtain ⟨_, y⟩ := this; have := y.2.2.2.2.2.2.1; rw [u.1, u.2.1, u.2.2] at this; exact z _ _ _ this
  · have : CorrAgreeCount.Cert _ _ _ (RecursiveGate.shP e).l0.cm (RecursiveGate.shP e).l0.cb (RecursiveGate.shP e).l0.cH := o.2.2.2.2.2.2.2.2.2.2.1
    rw [u.1, u.2.1, u.2.2] at this; exact z _ _ _ this)
#print axioms levels_ok
#print axioms unseeded
end Cube
