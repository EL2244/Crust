import VrfRefine.Raw.Proof.Run
/-! # The games of Vrf.Core over a bridge -/
noncomputable section
namespace VrfRefine.Raw.Proof
open Classical Vrf.Core Vrf.Core.Proof Vrf.Core.System
open Common hiding right
open Quantum (Code)
variable {S Q C I J α β : Type} {B : S → Type} {R : Q → Type} {RC : C → Type} (h : (x : Q) → Prog S B (R x))

theorem through_ext (c : Code I (Two R RC) α J R β) {f k l} (e₁ : ∀ j, f j = (c.first j).via h)
    (e₀ : ∀ s t, k (.inl s) t = (·, t) <$> call s) (e₂ : ∀ m t, k (.inr m) t = (c.host (.inr m) t).via h)
    (e₃ : ∀ a t, l a t = (c.last a t).via h) : (⟨c.σ, f, k, l⟩ : Code I (Two B RC) α J B β) = through h c := by
  unfold through; congr 1
  · exact funext e₁
  · funext x t; cases x
    exacts [e₀ _ t, e₂ _ t]
  · exact funext fun a => funext (e₃ a)
theorem host_system (T : System Q R) (c s) : (system h T).host (.inr c) s = (T.host (.inr c) s).via h := by
  cases c <;> exact (via_map _ _ _).symm
theorem acts_system (T : System Q R) : acts (S := system h T) = acts (S := T) := funext fun l =>
  congrArg (List.filterMap · l) (funext fun c => by rcases c with ⟨_ | _ | _, _⟩ <;> rfl)
theorem fresh_system (T : System Q R) : Fresh (S := system h T) = Fresh (S := T) := funext fun l => funext fun e => by
  unfold Fresh; rw [acts_system]; rfl
theorem game_system (T : System Q R) (win : T.Goal α) : (system h T).game (fun a s => (win a s).via h) = through h (T.game win) :=
  through_ext h (T.game win) (fun _ => (via_map _ _ _).symm) (fun _ _ => rfl) (host_system h T) fun _ _ => rfl
theorem test_system (T : System Q R) (μ y) : (system h T).test μ y = through h (T.test μ y) := by
  refine through_ext h (T.test μ y) (fun _ => (via_map _ _ _).symm) (fun _ _ => rfl) (fun x s => ?_) fun a s => ?_
  · rcases x with c | e
    · exact (congrArg _ (host_system h T c s.1)).trans (via_map _ _ _).symm
    · refine .trans (bind_congr fun v => ?_) (via_bind _ (T.output s.1.1 e s.1.2.1) _).symm
      by_cases u : y = true ∨ v = none
      · rw [if_pos u, if_pos u]; rfl
      · refine (if_neg u).trans (.trans ?_ (congrArg (Prog.via h) (if_neg u)).symm)
        cases s.2.2 e <;> rfl
  · rw [fresh_system]; rfl
theorem bare_system (T : System Q R) : (system h T).bare = through h T.bare :=
  through_ext h T.bare (fun _ => (via_map _ _ _).symm) (fun _ _ => rfl) (fun x s => by cases x <;> exact (via_map _ _ _).symm)
    fun _ _ => rfl
theorem judged_tag (T : Tag Q R) (win) : (tag h T).judged (fun s => (win s).via h) = through h (T.judged win) := by
  refine through_ext h (T.judged win) (fun _ => rfl) (fun _ _ => rfl) (fun x s => ?_) fun _ _ => rfl
  rcases x with k | ⟨j, r⟩ | ⟨j, x, p⟩
  · exact (via_map _ _ _).symm
  all_goals
    simp only [Tag.judged, Tag.desk]
    rcases s.1[j]? with _ | ⟨k, _ | _ | _⟩ <;> first | rfl | exact (via_map _ _ _).symm
theorem system_scheme (T : Scheme Q R) (U) : (T.via h).system U = system h (T.system U) := by
  simp only [Scheme.system, system]
  congr 1
  · simp only [via_map, via_each]
  · funext pk a k; cases a
    exacts [(via_map _ _ _).symm, rfl]
  · funext a; cases a <;> rfl
  · funext _ p; exact p.elim
theorem system_tag (T : Tag Q R) (n y) : (tag h T).system n y = system h (T.system n y) := by
  simp only [Tag.system, system]
  congr 1
  · simp only [via_map, via_each]
  · funext pk a k; rcases a with _ | ⟨i, j, x, a⟩
    · exact (via_map _ _ _).symm
    · dsimp only; cases (k i).2.2[j]?
      exacts [rfl, (via_map _ _ _).symm]
  · funext a; cases a <;> rfl
  · funext _ p; exact p.elim
theorem system_ring (T : Ring Q R) (n y) : (ring h T).system n y = system h (T.system n y) := by
  simp only [Ring.system, system]
  congr 1
  · simp only [via_map, via_each]
  · funext pk a k; cases a
    · simp only [via_ite, via_map, via_pure]
    · rfl
  · funext a; cases a <;> rfl
  · funext _ p; exact p.elim
theorem shapes : Shapes := fun _ _ _ _ _ h =>
  ⟨fun T => ⟨fun win => ⟨fun _ _ => rfl, game_system h T win⟩, fun μ y => ⟨fun _ _ => rfl, test_system h T μ y⟩, fun _ _ => rfl,
    bare_system h T⟩, fun T win => ⟨fun _ _ => rfl, judged_tag h T win⟩, system_scheme h, system_tag h, system_ring h⟩

/-! ## Values -/
variable {h} {b : Bridge B R} {E : Env S B} {F : Env Q R} (ex : b.Exact E F)
include ex
theorem chance_system (T : System Q R) (win : T.Goal α) {win' : (system b.read T).Goal α} (e : ∀ a s, win' a s = (win a s).via b.read) (A) :
    (system b.read T).chance E win' A = T.chance F win (b.turn A) := by
  rw [show win' = _ from funext fun a => funext (e a), chance, game_system]; exact pr_game ex (fun _ _ => rfl) A
theorem judge_eq (A : Unit → Prog S B α) (f : α → Prog Q R Prop) {f' : α → Prog S B Prop} (e : ∀ a, f' a = (f a).via b.read) :
    E.Pr (A () >>= f') = F.Pr (b.layer.run A () >>= f) := by rw [show f' = _ from funext e]; exact pr_judge ex A f
theorem late_eq (T : Verifier Q R) {m N} (χ last) {last'} (e : ∀ f p, last' f p = (last f p).via b.read) (A : (T.via b.read).Owner m N) :
    E.Pr (((T.via b.read).late χ last').run A ()) = F.Pr ((T.late χ last).run (b.turn A) ()) := by
  refine .trans (congrArg (fun c => E.Pr (Code.run c A ())) ?_) (pr_game ex (c := T.late χ last) (fun _ _ => rfl) A)
  refine through_ext _ (T.late χ last) (fun _ => rfl) (fun _ _ => rfl) (fun _ t => by cases t <;> rfl) fun a t => ?_
  rcases t with _ | t
  · rfl
  · simp only [Verifier.late, Option.elim, via_ite, via_pure, e]
theorem judged_eq (T : Tag Q R) (win) {win'} (e : ∀ s, win' s = (win s).via b.read) (A : (tag b.read T).Owner) :
    E.Pr (((tag b.read T).judged win').run A ()) = F.Pr ((T.judged win).run (b.turn A) ()) := by
  rw [show win' = _ from funext e, judged_tag]; exact pr_game ex (fun _ _ => rfl) A
omit ex

theorem verifiers : Verifiers := by
  intro S Q B R b E F ex T
  refine ⟨fun A => ?_, fun A => ?_, fun W A => ?_, fun w A => ?_, fun m N χ w A => ⟨?_, fun μ => ?_⟩,
    fun Y list A => ?_, fun plain => ⟨fun t A => ?_, fun Y list M A => ?_⟩⟩
  · unfold Verifier.forks; exact judge_eq ex A _ fun a => by simp only [via_bind, via_pure]
  · unfold Verifier.collides; exact judge_eq ex A _ fun a => by simp only [via_bind, via_pure]
  · unfold Verifier.hits; exact judge_eq ex A _ fun a => by simp only [via_bind, via_pure]
  · unfold Verifier.displays; refine judge_eq ex A _ fun l => ?_
    rw [via_map]; congr 1
    induction l with
    | nil => rfl
    | cons c l ih => simp only [List.foldr_cons, via_bind, via_pure, ← ih]
  · unfold Verifier.steers; refine late_eq ex T χ _ (fun f p => ?_) A
    simp only [via_map, via_each]; congr 2; funext i; cases p i <;> rfl
  · unfold Verifier.allowed; exact late_eq ex T χ _ (fun f p => by rw [via_map, via_sample]) A
  · unfold Verifier.splits; exact judge_eq ex A _ fun a => by simp only [via_bind, via_pure]; rfl
  · unfold Verifier.wrong; exact judge_eq ex A _ fun l => by simp only [via_anyOf, via_bind, via_pure, truth]
  · unfold Verifier.escapes; exact judge_eq ex A _ fun l => by simp only [via_anyOf, via_bind, via_pure, menu]; rfl
theorem fails_via (T : Scheme Q R) (y pk k x a) : (T.via h).fails y pk k x a = (T.fails y pk k x a).via h := by
  simp only [Scheme.fails, via_bind]
  refine bind_congr fun v => bind_congr fun r => ?_
  cases r.1.1
  exacts [rfl, (via_map _ _ _).symm]
theorem schemes : Schemes := by
  intro S Q B R b E F ex T
  have key (U : T.Users) {α : Type} (win : (T.system U).Goal α) (win' : ((T.via b.read).system U).Goal α)
      (e : ∀ a s, win' a s = (win a s).via b.read) (A) :
      ((T.via b.read).system U).chance E win' A = (T.system U).chance F win (b.turn A) := by
    refine .trans (congrArg (fun c => E.Pr (Code.run c A ())) ?_) (pr_game ex (c := (T.system U).game win) (fun _ _ => rfl) A)
    refine through_ext _ ((T.system U).game win) (fun _ => ?_) (fun _ _ => rfl) (fun c s => ?_) e
    · simp only [game, via_map, via_each]
    · rcases c with _ | (_ | _) | p
      exacts [(via_map _ _ _).symm, by simp only [game, host, via_map], rfl, p.elim]
  refine ⟨fun x a => .trans (congrArg E.Pr ?_) (pr_read ex _), fun U => ⟨fun due => key U _ _ fun a s => ?_,
    key U _ _ fun a s => fails_via .., key U _ _ fun a s => ?_, key U _ _ fun a s => ?_⟩⟩
  · simp only [via_bind, fails_via]
  · simp only [Scheme.gaps, via_map, fails_via]
  · simp only [Scheme.lies, via_bind, via_pure]
  · have : acts (S := (T.via b.read).system U) s.2.2 = acts (S := T.system U) s.2.2 :=
      congrArg (List.filterMap · _) (funext fun c => by rcases c with ⟨_ | (_ | _) | _, _⟩ <;> rfl)
    simp only [Scheme.mauls, via_bind, via_pure, this]
theorem tags : Tags := by
  intro S Q B R b E F ex T
  refine ⟨fun xs => .trans (congrArg E.Pr ?_) (pr_read ex _), judged_eq ex T _ fun _ => rfl, fun W => judged_eq ex T _ fun _ => rfl,
    fun plain t => judged_eq ex T _ fun s => ?_⟩
  · simp only [via_bind]
    refine bind_congr fun k => bind_congr fun r => bind_congr fun y => ?_
    rcases y.1.1 with _ | l
    · rfl
    simp only [Option.elim, via_bind]
    refine bind_congr fun c => ?_
    rcases c.1 with _ | v
    · rfl
    dsimp only
    generalize (y.2, l.2) = s; generalize some v = o
    induction xs generalizing s o with
    | nil => rfl
    | cons x xs ih =>
      rcases o with _ | v
      · rfl
      simp only [List.foldr_cons, via_bind]
      refine bind_congr fun o => bind_congr fun p => ?_
      rcases p.1.1 with _ | u
      · rfl
      simp only [via_bind, via_ite, via_pure, ← ih]
  · simp only [via_anyOf, via_map, truth]
end VrfRefine.Raw.Proof
