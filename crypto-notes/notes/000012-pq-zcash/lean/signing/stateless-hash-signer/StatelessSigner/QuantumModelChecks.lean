import StatelessSigner.QuantumForgeryBound
import StatelessSigner.ParameterSet
/-! Checks that the quantum model is the usual one. -/
open Finset BigOperators Classical
namespace HashSigs
open QuantumForgery RandomFunctionGame

namespace QuantumForgery
variable {Q A O : Type}
/-- The usual registers: point, answer register over a group, work space. -/
def stdReg (X Y W : Type) [Fintype X] [Fintype Y] [Fintype W] [AddGroup Y] (pt : X → Q) (rd : X → A → Y) :
    Reg Q A where
  X := X
  Z := Y × W
  pt := pt
  act x a := Equiv.prodCongr (Equiv.subRight (rd x a)) (Equiv.refl W)
/-- The query sends the basis state (x, y, w) to (x, y + F x, w). -/
theorem orc_std {X Y W : Type} [Fintype X] [Fintype Y] [Fintype W] [AddGroup Y] (pt : X → Q) (rd : X → A → Y)
    (F : Q → A) (x : X) (y : Y) (w : W) :
    orc (R := stdReg X Y W pt rd) F (EuclideanSpace.single (x, y, w) 1 : EuclideanSpace ℂ (X × Y × W)) =
      (EuclideanSpace.single (x, y + rd x (F (pt x)), w) 1 : EuclideanSpace ℂ (X × Y × W)) := by
  ext ⟨x', y', w'⟩
  show (EuclideanSpace.single (x, y, w) 1 : EuclideanSpace ℂ (X × Y × W)) (x', y' - rd x' (F (pt x')), w') =
    (EuclideanSpace.single (x, y + rd x (F (pt x)), w) 1 : EuclideanSpace ℂ (X × Y × W)) (x', y', w')
  rw [EuclideanSpace.single_apply, EuclideanSpace.single_apply]
  refine if_congr ?_ rfl rfl
  constructor
  · intro h
    obtain ⟨rfl, h1⟩ := Prod.mk.inj h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h1
    simp
  · intro h
    obtain ⟨rfl, h1⟩ := Prod.mk.inj h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h1
    simp
variable {R : Reg Q A}
/-- All measurements are complete. -/
def full : Prog R O → Prop
  | .done _ => True
  | .meas _ K _ nx => (∀ ψ, ∑ i, ‖K i ψ‖ ^ 2 = ‖ψ‖ ^ 2) ∧ ∀ i, full (nx i)
  | .qry p => full p
  | .ask _ nx => ∀ a, full (nx a)
/-- Chances add up to ‖ψ‖ ^ 2, so to 1 for a unit state, when all measurements are complete. -/
theorem prob_total (ans : Hs Q A → Q → A) (p : Prog R O) (h : full p) (θ ψ) :
    prob ans (fun _ _ => True) p θ ψ = ‖ψ‖ ^ 2 := by
  induction p generalizing θ ψ with
  | done o => simp [prob, tot, ind]
  | meas n K hK nx ih => exact (sum_congr (s₁ := univ) rfl fun i _ => ih i (h.2 i) θ (K i ψ)).trans (h.1 ψ)
  | qry p ih =>
    have := ih h θ (orc (ans θ) ψ)
    rw [norm_orc] at this
    simpa only [prob, tot, mass, Pi.zero_apply, zero_mul, sum_const_zero, zero_add] using this
  | ask q nx ih => simpa only [prob, tot, Pi.zero_apply, zero_mul, zero_add] using ih _ (h _) _ ψ
end QuantumForgery
end HashSigs
