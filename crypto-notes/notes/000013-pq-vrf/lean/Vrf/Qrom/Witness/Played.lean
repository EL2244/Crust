import Vrf.Qrom.Witness.Needs
import Quantum.Witness.ReprogramGain
/-! # Witnesses and controls for Around, Reprograms and Fits -/
noncomputable section
namespace Vrf.Qrom.Witness
open Classical Common Quantum

/-- A request (none) that the code answers by one call of the second oracle, and then Deutsch's query on the first. -/
def asks : Attacker Unit (Option (Fin 2)) (fun _ => ZMod 2) (ZMod 2 × ZMod 2) := ⟨Wit.deutsch.S, Wit.deutsch.start, fun _ =>
  .ask none fun r => (Wit.deutsch.tree ()).serve (fun x s => (·, s) <$> call (some x)) (fun y _ => .ret (r, y)) ()⟩
def answers : Code Unit (fun _ : Option (Fin 2) => ZMod 2) (ZMod 2 × ZMod 2) Unit (fun _ : Fin 2 ⊕ Unit => ZMod 2) (ZMod 2 × ZMod 2) :=
  ⟨Unit, fun _ => pure ((), ()), fun x s => (·, s) <$> call (x.elim (.inr ()) .inl), fun y _ => pure y⟩
/-- A budget for one oracle passes through a game with a request. The run costs one query on the first oracle, and one
classical call with no query on the second, which is not free. -/
def Requested : Prop := let p := answers.run asks.shadow
  Played all Sum.isLeft 1 1 1 0 p ∧ Played all Sum.isRight 0 0 0 1 p ∧ ∀ j q, ¬ Played all Sum.isRight j q 0 0 p
/-- Two quantum queries meet the premises of Reprograms and gain 10/101, above the classical bound 2/101. -/
def Reprogrammed : Prop :=
  (∃ D : Reprogram.Player (Fin 101) Unit (ZMod 2) Bool, Counted (· matches .ask _) (· matches .ask _) 1 2 2 0 D ∧
    Law.Calls (· matches .set _) D 1 ∧ Reprogram.masses D (fun _ => none) = .ofReal (1 / 101) ∧ Reprogram.gap D = 10 / 101) ∧
  ∃ D : ReprogramMany.Player (Fin 101) Unit (ZMod 2) Bool, Counted (· matches .ask _) (· matches .ask _) 1 2 2 0 D ∧
    ReprogramMany.Sets (.ofReal (1 / 101)) D 1 ∧ ReprogramMany.chance false D = 1 / 2 + 10 / 101 ∧ ReprogramMany.chance true D = 1 / 2
/-- On one bit, Fits leaves out the answer of chance 0, and no other. -/
def FitsPin : Prop := ∀ g : Unit → Bool, (Fits (fun _ => .pure false) g ↔ g () = false) ∧ Fits (fun _ => unif Bool) g
def PlayedClaim : Prop := Requested ∧ Reprogrammed ∧ FitsPin

theorem requested : Requested := by
  have keep := (deutsch_caps.2 ()).2.2.2.1
  have own {α : Type} (m : Fin 2 ⊕ Unit → Bool) (p : Prog (Option (Fin 2)) (fun _ => ZMod 2) α) {n}
      (u : Law.Calls Option.isNone p n) : Law.Own Option.isSome m answers.host p () (n * (m (.inr ())).toNat) := by
    induction p generalizing n with
    | ret a => trivial
    | draw q k ih => exact fun c hc => ih c (u c hc)
    | ask x k ih =>
      rcases x with _ | x
      · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' u.1
        refine (if_neg nofun).mpr ⟨by simp [Nat.add_mul], fun r => ?_⟩
        exact cast (congrArg (Law.Own Option.isSome m answers.host (k r) ()) (by simp [Nat.add_mul])) (ih r (u.2 r))
      · exact (if_pos rfl).mpr fun r => ih r (u.2 r)
  have once : Law.Calls Option.isNone (asks.shadow ()) 1 := ⟨le_rfl, fun _ => calls_bind_add (a := 0) (b := 0)
    ((mul_zero _).subst (calls_every (j := 0) fun _ => ⟨le_rfl, fun _ => trivial⟩)) fun _ _ _ => trivial⟩
  refine ⟨?_, ?_, fun j q c => ?_⟩
  · exact around _ _ _ _ _ _ _ _ _ answers _ Option.isSome all Sum.isLeft 1 1 1 0 1 0 0 0 ((plays _ _ _ _ _ _ _ _ _ _).2.1 asks deutsch_caps.1
      fun _ => ⟨le_rfl, fun _ => .inr ⟨fun _ => ⟨rfl, le_rfl, fun _ => trivial⟩, (Finset.card_singleton _).le, le_rfl, keep, fun _ => trivial⟩⟩)
      (by rintro (_ | x) s h; cases h; exact ⟨call (.inl x), ⟨rfl, le_rfl, fun _ => trivial⟩, rfl⟩) (fun _ => own _ _ once) fun _ _ => trivial
  · exact around _ _ _ _ _ _ _ _ _ answers _ (fun _ => false) all Sum.isRight 0 0 0 0 0 0 1 0 ((plays _ _ _ _ _ _ _ _ _ _).2.1 asks deutsch_caps.1
      fun _ => ⟨le_rfl, fun _ => .inl ⟨fun _ => ⟨rfl, le_rfl, fun _ => trivial⟩, keep, fun _ => trivial⟩⟩)
      (by rintro (_ | x) s h; cases h; exact ⟨call (.inl x), ⟨rfl, le_rfl, fun _ => trivial⟩, rfl⟩) (fun _ => own _ _ once) fun _ _ => trivial
  · obtain ⟨p', u, e⟩ := no_layer (((plays _ _ _ _ _ _ _ _ _ _).2.2.2.2 _ c).1 ())
    exact absurd (calls_same e.symm u).1 (by decide)
attribute [local irreducible] ReprogramWit.setter ReprogramWit.fresher ReprogramMany.Sets in
theorem reprogrammed : Reprogrammed :=
  ⟨⟨_, (enters _ _ _ _ _ _ _ _ _ _ (ReprogramWit.setter_caps _ (fun _ => rfl) fun _ => rfl)).1 () _ _ (fun _ u => u) fun _ u => u,
    ReprogramWit.setter_sets _ fun _ => rfl, ReprogramWit.setter_gap.2, ReprogramWit.setter_gap.1⟩,
  _, (enters _ _ _ _ _ _ _ _ _ _ (ReprogramWit.fresher_caps _ (fun _ => rfl) fun _ => rfl)).1 () _ _ (fun _ u => u) fun _ u => u,
    ReprogramWit.fresher_sets, ReprogramWit.fresher_chances⟩
theorem fitsPin : FitsPin := fun g => ⟨by simp [Fits, Unique.forall_iff], fun _ => by simp⟩
theorem playedClaim : PlayedClaim := ⟨requested, reprogrammed, fitsPin⟩
end Vrf.Qrom.Witness
