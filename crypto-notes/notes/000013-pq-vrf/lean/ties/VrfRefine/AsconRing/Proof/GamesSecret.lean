import VrfRefine.AsconRing.Proof.GamesHonest
import VrfRefine.AsconRing.Proof.GamesSides
/-! # Secrecy with anonymity, for the crate -/
noncomputable section
namespace VrfRefine.AsconRing
open Aeneas.Std Classical Common Function Vrf.Ring Vrf.Ring.Code Vrf.Nizk MeasureTheory
open Vrf.Core hiding table
open Vrf.Vole (val val_via)
set_option exponentiation.threshold 1100
variable {ω : setup.Outputs lanes In Bytes} {U a h q n : ℕ}
theorem side_asks (C : strings.Code) (b) {A : _ → Prog _ ((C.ring (Calls ω)).Sides U) Prop} (p : Asks A a h q n) :
    Asks (((C.ring (Calls ω)).side U b).run A) a h q n := fun pk =>
  ⟨Wire.side_calls C b (p pk).1 (by rintro ((_ | _) | _) <;> rfl) nofun, Wire.side_calls C b (p pk).2.1 (by rintro ((_ | _) | _) <;> rfl) nofun,
    Wire.side_calls C b (p pk).2.2.1 (by rintro ((_ | _) | _) <;> rfl) nofun, Wire.side_calls C b (p pk).2.2.2 (fun _ => rfl) fun _ _ _ => rfl⟩
theorem answers_asks (C : strings.Code) (b) {A : ((C.ring (Calls ω)).system U false).Tester} (p : Asks A a h q n) :
    Asks ((((C.ring (Calls ω)).system U false).answers (fun _ => unif Out) b).run A) a h q n := fun pk =>
  ⟨Wire.answers_calls C b _ (p pk).1 (by rintro ((_ | _) | _) <;> rfl) nofun,
    Wire.answers_calls C b _ (p pk).2.1 (by rintro ((_ | _) | _) <;> rfl) nofun,
    Wire.answers_calls C b _ (p pk).2.2.1 (by rintro ((_ | _) | _) <;> rfl) nofun,
    Wire.answers_calls C b _ (p pk).2.2.2 (fun _ => rfl) fun _ _ _ => rfl⟩
def ideal (c : strings.Code) (A : strings.Player (Calls ω) U Prop) : ℝ := (design.hashes Out).Pr
  (((strings.blind (rings.blind Out U) c).game (unif Out)).run (fun pk => turn (A pk)) ())
theorem ideal_carried (c) (A : strings.Player (Calls ω) U Prop) :
    ideal c A = (design.hashes Out).Pr (((rings.blind Out U).game (unif Out)).run (carried id A) ()) :=
  congrArg (design.hashes Out).Pr (Wire.ideal_run strings_exact (rings.blind Out U) c (unif Out) fun pk => turn (A pk))
theorem ideal_mean (c) (A : strings.Player (Calls ω) U Prop) : ideal c A = ∫ t, (Env.fixed (under t)).Pr
    (((strings.blind (rings.blind Out U) c).game (unif Out)).run (fun pk => (A pk).via (lift (backAt (spare t)))) ()) ∂uniform ω :=
  (mean_turn (keeps_layer _ (P := fun x pk => (A pk).via (lift (backAt x))) (fun _ => keeps_turn _) ())).2.symm
theorem ideal_sides (c) (A : _ → Prog _ ((c.ring (Calls ω)).Sides U) Prop) :
    ideal c (((c.ring (Calls ω)).side U true).run A) = ideal c (((c.ring (Calls ω)).side U false).run A) := by
  rw [ideal_mean, ideal_mean]
  exact congrArg _ (funext fun t => Wire.side_ideal ..)
theorem ideal_worlds (c) (A : ((c.ring (Calls ω)).system U false).Tester) :
    ideal c ((((c.ring (Calls ω)).system U false).answers (fun _ => unif Out) true).run A) =
      ideal c ((((c.ring (Calls ω)).system U false).answers (fun _ => unif Out) false).run A) := by
  rw [ideal_mean, ideal_mean]
  exact congrArg _ (funext fun t => Wire.answers_ideal c (unif Out) (rings.blind Out U) (0 : Out) _ _ A)
theorem real_mean (s : Single) {u F} (hF : Family ω u F) (A : strings.Player (Calls ω) U Prop) :
    let f t := (((code (F t) u).ring (Calls ω)).system U false).real (.fixed t) A
    Integrable f (uniform ω) ∧ ∫ t, f t ∂uniform ω = (model.system U false).real (design.hashes Out) (carried id A) := by
  intro f
  have e : f = fun t => (Env.fixed (under t)).Pr ((model.system U false).bare.run
      ((strings.relay U false id).run fun pk => (A pk).via (lift (backAt (spare t)))) ()) :=
    funext fun t => Wire.real_eq (g := under t) false strings_exact (code_fits s (hF t)) (fixed_backAt t) A
  have m := mean_turn (keeps_game (model.system U false).bare id A)
  dsimp only at m
  rw [← e] at m
  exact ⟨m.1, m.2⟩
theorem delta_le (hn : n ≤ 2 ^ 94) (c) {A : strings.Player (Calls ω) U Prop} (p : Asks A a h q n) :
    |(model.system U false).real (design.hashes Out) (carried id A) - ideal c A| ≤ zk (2 * h + (nv + 16) * n) n
      + max (Vrf.Ring.prf design.F (design.prfR (rings.toValues (carried id A))))
        (Vrf.Ring.prf design.F (design.prfR (design.flip (rings.toValues (carried id A)))))
      + U / 2 ^ 160 + (q + n) * U / 2 ^ 320 + n * U / 2 ^ 256 := by
  have k := (((shared (a + 2 * n) (2 * h + (nv + 16) * n) q n).2 U).2 hn).2.2 _ (plays_carried id p)
  simp only [nv_eq, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Vrf.Core.Ring.Blind.delta] at k
  rw [ideal_carried]
  refine k.trans ?_
  iterate 4 refine add_le_add ?_ le_rfl
  exact zk_le ..
theorem secret_of (s : Single) : Secret := fun ω u F hF U a h q n hn => by
  intro S ε
  have one (c A) (p : Asks A a h q n) : Integrable (fun t => ((S t).system U false).real (.fixed t) A) (uniform ω) ∧
      |∫ t, ((S t).system U false).real (.fixed t) A ∂uniform ω - ideal c A| ≤ ε A :=
    ⟨(real_mean s hF A).1, (congrArg (|· - ideal c A|) (real_mean s hF A).2).trans_le (delta_le hn c p)⟩
  have two (c) {A A' : strings.Player (Calls ω) U Prop} {f : Tabs ω → ℝ} (p : Asks A a h q n) (p' : Asks A' a h q n) (j : ideal c A = ideal c A')
      (e : ∀ t, f t = ((S t).system U false).real (.fixed t) A - ((S t).system U false).real (.fixed t) A') :
      Integrable f (uniform ω) ∧ |∫ t, f t ∂uniform ω| ≤ ε A + ε A' := by
    have h₁ := one c A p
    have h₂ := one c A' p'
    rw [funext e, integral_sub h₁.1 h₂.1]
    refine ⟨h₁.1.sub h₂.1, (abs_sub_le _ (ideal c A) _).trans (add_le_add h₁.2 ?_)⟩
    rw [j, abs_sub_comm]; exact h₂.2
  exact ⟨one, fun c A p => ⟨(side_asks c · p), two c (side_asks c true p) (side_asks c false p) (ideal_sides c A) fun t =>
    Wire.anonymous_eq c (code (F t) u) (.fixed t) A⟩, fun c A p => ⟨(answers_asks c · p), two c (answers_asks c true p) (answers_asks c false p) (ideal_worlds c A)
      fun t => Wire.pseudorandom_eq c (code (F t) u) (unif Out) (.fixed t) A⟩⟩
end VrfRefine.AsconRing
