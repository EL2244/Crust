import VrfRefine.Raw.Statement.More
import VrfRefine.Raw.Proof.Games
/-! # Committees and honest programs -/
noncomputable section
namespace VrfRefine.Raw.Proof
open Classical Vrf.Core Vrf.Core.Proof Vrf.Core.System
open Common hiding right
open Quantum (Code)
variable {S Q C I J α β : Type} {B : S → Type} {R : Q → Type} {RC : C → Type} {h : (x : Q) → Prog S B (R x)}

/-- Code runs as the code whose state is an image of its own. -/
theorem run_image {σ : Type} (c : Code I RC α J B β) (f : σ → c.σ) {first host last} (e₁ : ∀ j, Prod.map id f <$> first j = c.first j)
    (e₂ : ∀ x s, Prod.map id f <$> host x s = c.host x (f s)) (e₃ : ∀ a s, last a s = c.last a (f s)) (A j) :
    Code.run ⟨σ, first, host, last⟩ A j = c.run A j := by
  have serve (p : Prog C RC α) (s) : p.serve c.host (f s) = Prod.map id f <$> p.serve host s := by
    induction p using Prog.induction_do generalizing s with
    | hp a => rfl
    | hs β l k ih => simp only [serve_seq, serve_sample, bind_map_left, _root_.map_bind, ih]
    | hc x k ih => simp only [serve_seq, serve_call, ← e₂, bind_map_left, _root_.map_bind, Prod.map, ih, id]
  simp only [Code.run, ← e₁, bind_map_left, Prod.map, serve, e₃, id]

/-- A system on strings whose states have images among those of T, and whose code at a state is that of T at the image. -/
structure Image (h : (x : Q) → Prog S B (R x)) (T : System Q R) where
  (σ : Type) (f : σ → T.σ) (start : Prog S B (T.Pub × σ)) (output : T.Pub → T.Entry → σ → Prog S B (Option T.Out))
  (act : T.Pub → (a : T.Act) → σ → Prog S B (T.Ans a × σ)) (peek : T.Pub → (p : T.Peek) → σ → Prog S B (T.Seen p))
  (done : (a : T.Act) → T.Ans a → Bool)
  (start_eq : Prod.map id f <$> start = T.start.via h) (output_eq : ∀ k e s, output k e s = (T.output k e (f s)).via h)
  (act_eq : ∀ k a s, Prod.map id f <$> act k a s = (T.act k a (f s)).via h)
  (peek_eq : ∀ k p s, peek k p s = (T.peek k p (f s)).via h) (done_eq : ∀ a r, done a r = T.done a r)
namespace Image
variable {b : Bridge B R} {E : Env S B} {F : Env Q R} {T : System Q R} (M : Image b.read T)
@[reducible] def system : System S B :=
  { T with σ := M.σ, start := M.start, output := M.output, act := M.act, peek := M.peek, done := M.done }
def states (s : M.system.State) : T.State := (s.1, M.f s.2.1, s.2.2)
theorem host_eq (c s) : Prod.map id M.states <$> M.system.host (.inr c) s = (T.host (.inr c) (M.states s)).via b.read := by
  rcases c with e | a | p
  · simp only [host, via_map, M.output_eq, Functor.map_map]; rfl
  · simp only [host, via_map, states, ← M.act_eq, Functor.map_map]; rfl
  · simp only [host, via_map, M.peek_eq, Functor.map_map]; rfl
theorem fresh : Fresh (S := M.system) = Fresh (S := T) := funext fun l => funext fun e => by
  have : acts (S := M.system) l = acts (S := T) l := congrArg (List.filterMap · l) (funext fun c => by
    rcases c with ⟨_ | a | _, r⟩
    exacts [rfl, congrArg (fun y => some (a, y)) (M.done_eq a r), rfl])
  unfold Fresh; rw [this]; rfl
variable (ex : b.Exact E F)
include ex
theorem chance (win : T.Goal α) (win' : M.system.Goal α) (e : ∀ a s, win' a s = (win a (M.states s)).via b.read) (A) :
    M.system.chance E win' A = T.chance F win (b.turn A) := by
  refine .trans (congrArg E.Pr ?_) (pr_game ex (c := T.game win) (fun _ _ => rfl) A)
  refine run_image (through b.read (T.game win)) M.states (fun _ => ?_) (fun x s => ?_) e A ()
  · simp only [through, game, via_map, ← M.start_eq, Functor.map_map]; rfl
  · cases x
    exacts [rfl, M.host_eq _ s]
theorem test (μ y A) : E.Pr ((M.system.test μ y).run A ()) = F.Pr ((T.test μ y).run (b.turn A) ()) := by
  refine .trans (congrArg E.Pr ?_) (pr_game ex (c := T.test μ y) (fun _ _ => rfl) A)
  refine run_image (through b.read (T.test μ y)) (Prod.map M.states id) (fun _ => ?_) (fun x s => ?_) (fun a s => ?_) A ()
  · simp only [through, System.test, via_map, ← M.start_eq, Functor.map_map]; rfl
  · rcases x with x | c | e
    · rfl
    · simp only [through, System.test, tested, via_map, Prod.map, ← M.host_eq, Functor.map_map, id]
    · simp only [through, System.test, tested, via_bind, M.output_eq, _root_.map_bind]
      refine bind_congr fun v => ?_
      split
      · rfl
      · simp only [Prod.map, id]; cases s.2.2 e <;> rfl
  · rw [M.fresh]; rfl
theorem real (A) : M.system.real E A = T.real F (b.turn A) := by
  refine .trans (congrArg E.Pr ?_) (pr_game ex (c := T.bare) (fun _ _ => rfl) A)
  refine run_image (through b.read T.bare) (Prod.map id M.f) (fun _ => ?_) (fun x s => ?_) (fun _ _ => rfl) A ()
  · simp only [through, bare, via_map, ← M.start_eq, Functor.map_map]; rfl
  · rcases x with x | e | a | p
    · rfl
    · simp only [through, bare, via_map, M.output_eq, Functor.map_map]; rfl
    · simp only [through, bare, via_map, Prod.map, ← M.act_eq, Functor.map_map]; rfl
    · simp only [through, bare, via_map, M.peek_eq, Functor.map_map]; rfl
theorem predicts (m A) : M.system.chance E (M.system.predicts m) A = T.chance F (T.predicts m) (b.turn A) :=
  M.chance ex _ _ (fun g s => by simp only [System.predicts, via_anyOf, via_map, M.output_eq, M.fresh]; rfl) A
theorem pseudorandom (μ A) : M.system.pseudorandom E μ A = T.pseudorandom F μ (b.turn A) := by
  unfold System.pseudorandom; rw [M.test ex, M.test ex]
end Image

def committee {n : ℕ} {T : Threshold Q R n} (ρ : T.Rules) : Image h (Threshold.system ρ) where
  σ := (threshold h T).State; f := state h
  start := (Threshold.system (rules h ρ)).start; output := (Threshold.system (rules h ρ)).output
  act := (Threshold.system (rules h ρ)).act; peek := (Threshold.system (rules h ρ)).peek
  done := (Threshold.system (rules h ρ)).done
  start_eq := (Functor.map_map _ _ _).trans (via_map _ _ _).symm
  output_eq k e s := by
    refine .symm (.trans (via_ite h _ _ _) rfl)
  act_eq k a s := by
    cases a
    · exact (Functor.map_map _ _ _).trans (via_map _ _ _).symm
    · exact (Functor.map_map _ _ _).trans (via_map _ _ _).symm
    · exact (Functor.map_map _ _ _).trans (via_map _ _ _).symm
    · exact congrArg Prog.ret (apply_ite (Prod.map id (state h)) _ _ _)
  peek_eq _ p := p.elim
  done_eq a _ := by cases a <;> rfl
theorem thresholds : Thresholds := by
  intro S Q B R b E F ex n T ρ
  have key {α : Type} := (committee ρ).chance (α := α) ex
  refine ⟨fun due => key _ _ fun _ _ => rfl, key _ _ fun _ _ => rfl, fun due => key _ _ fun g s => ?_, fun e => key _ _ fun g s => ?_,
    key _ _ fun g s => ?_, key _ _ fun g s => ?_, (committee ρ).predicts ex, (committee ρ).real ex,
    (committee ρ).pseudorandom ex⟩
  · simp only [Threshold.mutes, Image.states, committee, state]
    cases T.key (s.2.1.st g.1)
    · rfl
    simp only [Option.elim, via_bind]
    refine bind_congr fun v => ?_
    cases v.1.1 <;> rfl
  · simp only [Threshold.stalls, via_bind, via_each, via_pure]
    congr 1
    · congr 1; funext i; cases g.2.2 i <;> rfl
    · funext ok
      simp only [LawfulMonad.bind_assoc]
      refine bind_congr fun p => ?_
      cases p <;> rfl
  · simp only [Threshold.lies, via_bind, via_pure]; rfl
  · simp only [Threshold.parts, via_bind, via_pure]; rfl

theorem honest : Honest := by
  intro S Q B R b E F ex
  have guess (T : System Q R) : (system b.read T).guessing = system b.read T.guessing := by
    simp only [guessing, system]
    congr 1
    · funext k a s; cases a <;> rfl
    · funext a; cases a <;> rfl
  refine ⟨fun _ => law_read ex, fun T => ⟨?_, guess T, fun A => ?_⟩, fun T plain => ⟨fun u _ _ _ _ => leaves_via (u _ _ _ _) _,
    fun M δ u => ⟨fun k x => leaves_via (u.1 k x) _, fun x a => ((schemes _ _ _ _ b E F ex T).1 x a).trans_le (u.2 x a)⟩,
    fun Y list M η δ L u => ⟨u.1, fun k x => leaves_via (u.2.1 k x) _, fun k x p => leaves_via (u.2.2.1 k x p) _, fun x a =>
      ⟨((schemes _ _ _ _ b E F ex T).1 x a).trans_le (u.2.2.2 x a).1, .trans (le_of_eq (.trans (congrArg E.Pr ?_) (pr_read ex _))) (u.2.2.2 x a).2⟩⟩⟩⟩
  · simp only [checked, system, via_map]
  · let M : Image b.read T.guessing := ⟨_, id, _, _, (system b.read T).guessing.act, _, (system b.read T).guessing.done, id_map' _,
      fun _ _ _ => rfl, fun _ a _ => by cases a; exacts [id_map' _, rfl], fun _ _ _ => rfl, fun a _ => by cases a <;> rfl⟩
    refine M.chance ex _ _ (fun _ s => ?_) A
    simp only [foretells, via_anyOf]
    congr 1; funext l
    rcases l with _ | ⟨⟨_ | (_ | g) | _, r⟩, l⟩
    any_goals rfl
    exact (congrArg (fun G : _ → _ → Prop => (fun y => G l g.1 ∧ y = some g.2) <$> _) M.fresh).trans (via_map _ _ _).symm
  · simp only [via_bind, via_map]; rfl
end VrfRefine.Raw.Proof
