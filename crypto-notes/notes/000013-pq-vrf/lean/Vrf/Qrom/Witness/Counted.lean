import Vrf.Qrom.Counted
import Quantum.Lift.Witness.Lift
/-! # Witnesses and controls for Counted -/
noncomputable section
namespace Vrf.Qrom.Witness
open Classical Common Quantum

/-- Deutsch's algorithm is counted at one slot in one layer and always gives the sum of two bits. With no layer and one
classical call the chance is 1/2, so d and h bound what they name. -/
def OneQuery : Prop := Counted all all 1 1 1 0 (Wit.deutsch.shadow ()) ∧ Wit.sums (Wit.deutsch.shadow ()) = 1 ∧
  ∀ p j q, Counted all all j q 0 1 p → Wit.sums p = 1 / 2
/-- A call of a counted oracle is not free, and a call of another oracle is. -/
def CallsCount : Prop := let p : Prog Unit (fun _ => Bool) Bool := call ()
  (∀ j q, ¬ Counted all all j q 0 0 p) ∧ Counted all all 0 0 0 1 p ∧ Counted all (fun _ => false) 0 0 0 0 p
/-- Code that draws a bit, programs it at the point 0 and runs Deutsch's algorithm meets the premises of Enters. The
whole run makes one query and learns the value at 1. -/
def Entered : Prop :=
  let c : Code Unit (fun _ : Fin 2 => ZMod 2) (ZMod 2) Unit (fun _ : Fin 2 => ZMod 2) (ZMod 2) :=
    ⟨ZMod 2, fun _ => ((), ·) <$> sample (unif (ZMod 2)), LiftWitness.programs, fun a b => pure (a - b)⟩
  (∀ x s, ∃ f, Reads all all f 1 ∧ c.host x s = (·, s) <$> f) ∧
    Law.Spends all (c.first ()) 0 (fun y _ => Law.Own all all c.host (Wit.deutsch.shadow y.1) y.2 0) ∧
    Counted all all 1 1 1 0 (c.run Wit.deutsch.shadow ()) ∧ ∀ g, fixed g (c.run Wit.deutsch.shadow ()) = .pure (g 1)
/-- A layer on an oracle that does not count has the budget 0, and on one that counts it fits one slot in one layer, and needs the layer. -/
def FreeLayer : Prop := Budget all (fun _ => false) 0 (Wit.deutsch.tree ()) 0 0 0 ∧ Budget all all 1 (Wit.deutsch.tree ()) 1 1 0 ∧
  ∀ j q h, ¬ Budget all all j (Wit.deutsch.tree ()) q 0 h
/-- Works add up exactly for classical calls and for slots at one depth, and the bound on depth is needed. -/
def AddsTight : Prop := Core.work 0 0 1 + Core.work 0 0 1 = Core.work 0 0 2 ∧ Core.work 1 1 0 + Core.work 1 1 0 = Core.work 2 1 0 ∧
  Core.work 1 1 0 < Core.work 1 2 0
def CountedClaim : Prop := OneQuery ∧ CallsCount ∧ Entered ∧ FreeLayer ∧ AddsTight

theorem no_layer {Q α : Type} {R : Q → Type} {a o j q h} {p : Prog Q R α} (c : Counted a o j q 0 h p) :
    ∃ p', Law.Calls o p' h ∧ Same p p' := let ⟨B, m, e⟩ := c; ⟨_, LiftWitness.calls_none (m.2 ()) B.start, e⟩
theorem deutsch_caps : Wit.deutsch.Caps all 1 1 1 0 := usualCaps _ _ _ _ _ _ _ _ _ _ Wit.deutsch_holds.1
theorem oneQuery : OneQuery := by
  refine ⟨(enters _ _ _ _ _ _ _ _ _ _ deutsch_caps).1 () _ _ (fun _ u => u) fun _ u => u, Wit.deutsch_holds.2.1, fun p j q c => ?_⟩
  obtain ⟨p', u, e⟩ := no_layer c
  rw [← Wit.deutsch_holds.2.2 p' u]
  exact congrArg (· true) ((e.bind fun _ => .refl _).lazy_eq _ _)
theorem callsCount : CallsCount := by
  refine ⟨fun j q c => ?_, .classical ⟨le_rfl, fun _ => trivial⟩, .classical ⟨le_rfl, fun _ => trivial⟩⟩
  obtain ⟨p', u, e⟩ := no_layer c
  have blind (p : Prog Unit (fun _ => Bool) Bool) (u : Law.Calls all p 0) : fixed (fun _ => true) p = fixed (fun _ => false) p := by
    induction p with
    | ret a => rfl
    | draw q k ih => exact bind_congr_support q fun b hb => ih b (u b hb)
    | ask x k ih => exact absurd u.1 (by simp)
  have : PMF.pure true = PMF.pure false := (e.fixed_eq fun _ => true).trans ((blind p' u).trans (e.fixed_eq _).symm)
  simpa using congrArg (· true) this
theorem entered : Entered := by
  unfold Entered
  intro c
  have own {α : Type} (p : Prog (Fin 2) (fun _ => ZMod 2) α) (b) : Law.Own all all LiftWitness.programs p b 0 := by
    induction p with
    | ret a => trivial
    | draw q k ih => exact fun c _ => ih c
    | ask x k ih => exact (if_pos rfl).mpr ih
  have pw (x s) : ∃ f, Reads all all f 1 ∧ c.host x s = (·, s) <$> f := by
    show ∃ f, _ ∧ LiftWitness.programs x s = _
    unfold LiftWitness.programs
    split
    · exact ⟨.ret s, trivial, rfl⟩
    · exact ⟨call x, ⟨rfl, le_rfl, fun _ => trivial⟩, rfl⟩
  exact ⟨pw, fun _ _ => own _ _, (enters _ _ _ _ _ _ _ _ _ _ deutsch_caps).2 _ _ _ _ c all all 1 0 0 0 () (fun x s _ => pw x s)
    (fun _ _ => own _ _) fun _ _ => trivial, LiftWitness.programmed.2.2⟩
theorem freeLayer : FreeLayer := by
  have keep := (deutsch_caps.2 ()).2.2.2.1
  refine ⟨.inl ⟨fun _ => ⟨rfl, le_rfl, fun _ => trivial⟩, keep, fun _ => trivial⟩,
    .inr ⟨fun _ => ⟨rfl, le_rfl, fun _ => trivial⟩, (Finset.card_singleton _).le, le_rfl, keep, fun _ => trivial⟩, ?_⟩
  rintro j q h (u | u)
  · exact absurd (u.1 (0 : Fin 2)).2.1 (by simp)
  · exact absurd u.2.2.1 (by simp)
theorem addsTight : AddsTight := by
  simp only [AddsTight, Core.work, mul_zero, mul_one, one_mul, Real.sqrt_zero, Real.sqrt_one, add_zero, zero_add, mul_pow]
  rw [Real.sq_sqrt (by norm_num)]
  norm_num
theorem countedClaim : CountedClaim := ⟨oneQuery, callsCount, entered, freeLayer, addsTight⟩
end Vrf.Qrom.Witness
