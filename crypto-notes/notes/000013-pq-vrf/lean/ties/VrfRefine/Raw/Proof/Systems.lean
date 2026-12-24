import VrfRefine.Raw.Proof.Ideals
/-! # Honest parties and rings over a bridge -/
noncomputable section
namespace VrfRefine.Raw.Proof.Parties
open Classical Common Vrf.Core Vrf.Core.Proof Vrf.Core.System
variable {S Q α β : Type} {B : S → Type} {R : Q → Type} {b : Bridge B R} {E : Env S B} {F : Env Q R}

theorem chance_eq (e : b.Exact E F) (T : System Q R) (win : T.Goal α) (A) :
    (system b.read T).chance E (fun a s => (win a s).via b.read) A = T.chance F win (b.turn A) := by
  rw [chance, game_system]; exact pr_game e (fun _ _ => rfl) A
theorem real_eq (e : b.Exact E F) (T : System Q R) (A) : (system b.read T).real E A = T.real F (b.turn A) := by
  rw [System.real, bare_system]; exact pr_game e (fun _ _ => rfl) A
theorem test_eq (e : b.Exact E F) (T : System Q R) (μ y A) :
    E.Pr (((system b.read T).test μ y).run A ()) = F.Pr ((T.test μ y).run (b.turn A) ()) := by
  rw [test_system]; exact pr_game e (fun _ _ => rfl) A
theorem _root_.VrfRefine.Raw.Proof.systems : Systems := fun S Q B R b E F e T => ⟨fun _ => chance_eq e T, fun n A => by
    refine .trans (congrArg ((system b.read T).chance E · A) (funext fun a => funext fun s => ?_)) (chance_eq e T (T.predicts n) A)
    simp only [predicts, via_anyOf, via_map, fresh_system],
  real_eq e T, fun μ A => congrArg₂ (· - ·) (test_eq e T μ true A) (test_eq e T μ false A), fun M μ =>
  ⟨fun A => by rw [Sim.delta, Sim.delta, real_eq e, sim_run, pr_read e], fun _ _ _ _ => sim_still b M μ⟩⟩

/-! ## Rings -/
variable {T : Ring Q R} {n : ℕ}
theorem chance_cast {P P' : System S B} (e : P = P') {win : P.Goal α} {win' : P'.Goal α} {A A'} (hw : HEq win win') (hA : HEq A A') :
    P.chance E win A = P'.chance E win' A' := by subst e; cases hw; cases hA; rfl
theorem real_cast {P P' : System S B} (e : P = P') {A A'} (hA : HEq A A') : P.real E A = P'.real E A' := by subst e; cases hA; rfl
theorem ring_chance (e : b.Exact E F) {y} {win : (T.system n y).Goal α} {win' : ((ring b.read T).system n y).Goal α}
    (h : ∀ a s, win' a s = (win a s).via b.read) (A) :
    ((ring b.read T).system n y).chance E win' A = (T.system n y).chance F win (b.turn A) :=
  (chance_cast (win' := fun a s => (win a s).via b.read) (A' := A) (system_ring _ T n y) (heq_of_eq (funext₂ h)) HEq.rfl).trans (chance_eq e _ win A)
theorem ring_real (e : b.Exact E F) {y} (A) : ((ring b.read T).system n y).real E A = (T.system n y).real F (b.turn A) :=
  (real_cast (A' := A) (system_ring _ T n y) HEq.rfl).trans (real_eq e (T.system n y) A)
theorem ring_acts {y} (l : (T.system n y).Log) : acts (S := (ring b.read T).system n y) l = acts l :=
  congrArg (List.filterMap · l) (funext fun c => by rcases c with ⟨_ | (_ | _) | _, _⟩ <;> rfl)
theorem via_mapM (h : (x : Q) → Prog S B (R x)) (f : α → Prog Q R β) (l : List α) : (l.mapM f).via h = l.mapM fun a => (f a).via h := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.mapM_cons, via_bind, via_pure, ih]
theorem side_eq (e : b.Exact E F) (y A) : ((ring b.read T).system n false).real E (((ring b.read T).side n y).run A) =
    (T.system n false).real F ((T.side n y).run (b.turn A)) := by
  rw [show (T.side n y).run (b.turn A) = _ from funext (side_turn (b := b) (T := T) y A)]; exact ring_real e _
theorem _root_.VrfRefine.Raw.Proof.rings : Rings := fun S Q B R b E F e T => by
  refine ⟨fun A => ?_, fun W A => ?_, fun pl t A => ?_, fun n => ⟨fun y => ⟨ring_chance e ?_, ring_chance e ?_, ring_chance e ?_⟩,
    fun A => congrArg₂ (· - ·) (side_eq e true A) (side_eq e false A),
    fun M μ A => by rw [Ring.Blind.delta, Ring.Blind.delta, ring_real e, blind_run, pr_read e]⟩⟩
  · rw [Ring.exceeds, Ring.exceeds, ← pr_judge e]
    simp only [via_bind, via_pure, via_mapM]; rfl
  · rw [Ring.hits, Ring.hits, ← pr_judge e]
    simp only [via_bind, via_pure]; rfl
  · rw [Ring.wrong, Ring.wrong, ← pr_judge e]
    simp only [via_anyOf, via_bind, via_pure, via_map]; rfl
  · rintro ⟨i, l, x, m, a⟩ s
    simp only [Ring.gaps, via_bind, via_pure]
    refine bind_congr fun _ => bind_congr fun ⟨p, _⟩ => ?_
    cases p <;> rfl
  · intro g s
    simp only [Ring.forges, via_bind, via_pure]; erw [ring_acts]; rfl
  · rintro ⟨i, x, g⟩ s
    simp only [Ring.frames, via_bind, via_pure]; erw [ring_acts]; rfl
end VrfRefine.Raw.Proof.Parties
