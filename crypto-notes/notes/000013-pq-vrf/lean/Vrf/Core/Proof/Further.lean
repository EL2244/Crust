import Vrf.Core.Proof.Tied
import Vrf.Core.Proof.Lifts
import Vrf.Core.Proof.Recode
/-! # Further random oracles -/
noncomputable section
namespace Vrf.Core.Proof
open Classical Common Vrf.Core.System
variable {Q Z C I J σ α β : Type} {R : Q → Type} {V : Z → Type} {RC : C → Type} (ν : (z : Z) → PMF (V z))

theorem keeps_left (p : Prog Q R α) (T) : (left p).serve (keeps ν) T = (·, T) <$> p := by
  simp only [left, serve_via, serve_call, keeps, serve_still, via_self]
def shuffle : (x : (Q ⊕ Z) ⊕ C) → Prog ((Q ⊕ C) ⊕ Z) (Two (Two R RC) V) (Two (Two R V) RC x)
  | .inl (.inl x) => call (R := Two (Two R RC) V) (.inl (.inl x))
  | .inl (.inr z) => call (R := Two (Two R RC) V) (.inr z)
  | .inr c => call (R := Two (Two R RC) V) (.inl (.inr c))
theorem privately_run (A : I → Prog _ (Two (Two R V) RC) α) (i) : (privately ν).run A i = aside ν ((A i).via shuffle) := by
  refine congrArg (aside ν) ?_
  show (A i).serve (privately (I := I) (α := α) ν).host () >>= _ = _
  rw [show (privately (I := I) (α := α) ν).host = fun x s => (·, s) <$> shuffle x from funext fun x => by rcases x with (_ | _) | _ <;> rfl]
  erw [serve_still, bind_map_left]; exact bind_pure _
/-- Code that does not call the further oracles, around an attacker that does. -/
theorem wide_run (c : Quantum.Code I (Two R RC) α J R β) (h : (x : (Q ⊕ Z) ⊕ C) → c.σ → Prog _ (Two R V) (Two (Two R V) RC x × c.σ))
    (h₁ : ∀ x s, h (.inl (.inl x)) s = left (c.host (.inl x) s)) (h₂ : ∀ z s, h (.inl (.inr z)) s = (·, s) <$> call (R := Two R V) (.inr z))
    (h₃ : ∀ x s, h (.inr x) s = left (c.host (.inr x) s)) (A j) :
    aside ν (left (c.first j) >>= fun y => (A y.1).serve h y.2 >>= fun r => left (c.last r.1 r.2)) = c.run ((privately ν).run A) j := by
  simp only [Quantum.Code.run, privately_run, aside, serve_seq, keeps_left, bind_map_left, _root_.map_bind, serve_map, serve_serve_pair,
    serve_via, Functor.map_map, id_map']
  refine bind_congr fun y => (abs_bind Prod.swap _ _ (fun x u => ?_) (A y.1) (y.2, fun _ => none) fun r => c.last r.1 r.2.2).symm
  rcases x with (x | z) | x
  · simp only [h₁, keeps_left, shuffle, serve_call, keeps, serve_map, Functor.map_map]; rfl
  · simp only [h₂, shuffle, serve_call, keeps, serve_map, Functor.map_map, Prod.fst_swap]
    cases u.2 z <;> rfl
  · simp only [h₃, keeps_left, shuffle, serve_call, keeps, serve_map, Functor.map_map]; rfl
theorem pr_wide (E : Env Q R) (p) : (beside E (.random ν)).Pr p = E.Pr (aside ν p) := by rw [Env.Pr, Env.Pr, law_aside]
theorem via_anyOf {Q' : Type} {R' : Q' → Type} (h : (x : Q) → Prog Q' R' (R x)) (l : List α) (f : α → Prog Q R Prop) :
    (anyOf l f).via h = anyOf l fun a => (f a).via h := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [anyOf, List.foldr_cons, via_bind, via_pure] at ih ⊢; rw [ih]
theorem aside_then (p : Prog _ (Two R V) α) (f : α → Prog Q R β) : aside ν (p >>= fun a => left (f a)) = aside ν p >>= f := by
  simp only [aside, serve_seq, keeps_left, _root_.map_bind, Functor.map_map, id_map', bind_map_left]
theorem host_wider (S : System Q R) (c s) : (S.wider V).host (.inr c) s = left (S.host (.inr c) s) := by
  cases c <;> exact (left_map _ _).symm
theorem fresh_wider (S : System Q R) : Fresh (S := S.wider V) = Fresh (S := S) := funext fun l => funext fun e => by
  have : acts (S := S.wider V) l = acts (S := S) l :=
    congrArg (List.filterMap · l) (funext fun c => by rcases c with ⟨_ | _ | _, _⟩ <;> rfl)
  unfold Fresh; rw [this]; rfl
theorem chance_wider (E : Env Q R) (S : System Q R) (win : S.Goal α) (A : (S.wider V).Player α) :
    (S.wider V).chance (beside E (.random ν)) (fun a s => left (win a s)) A = S.chance E win ((privately ν).run A) := by
  refine (pr_wide ν E _).trans (congrArg E.Pr (.trans ?_
    (wide_run ν (S.game win) (S.wider V).host (fun _ _ => rfl) (fun _ _ => rfl) (host_wider S) A ())))
  exact congrArg (fun p => aside ν (p >>= _)) (left_map _ _).symm
theorem test_wider (E : Env Q R) (S : System Q R) (μ b) (A : (S.wider V).Tester) : (beside E (.random ν)).Pr (((S.wider V).test μ b).run A ()) =
    E.Pr ((S.test μ b).run ((privately ν).run A) ()) := by
  refine (pr_wide ν E _).trans (congrArg E.Pr (.trans ?_
    (wide_run ν (S.test μ b) ((S.wider V).tested μ b) (fun _ _ => rfl) (fun _ _ => rfl) (fun x s => ?_) A ())))
  · simp only [Quantum.Code.run, test, fresh_wider, left_map]; rfl
  · rcases x with c | e
    · exact (congrArg _ (host_wider S c s.1)).trans (left_map _ _).symm
    · refine .trans (bind_congr fun y => ?_) (via_bind _ (S.output s.1.1 e s.1.2.1) _).symm
      by_cases h : b = true ∨ y = none
      · rw [if_pos h, if_pos h]; rfl
      · refine (if_neg h).trans (.trans ?_ (congrArg left (if_neg h)).symm)
        cases s.2.2 e <;> rfl
theorem real_wider (E : Env Q R) (S : System Q R) (A : (S.wider V).Player Prop) :
    (S.wider V).real (beside E (.random ν)) A = S.real E ((privately ν).run A) := by
  refine (pr_wide ν E _).trans (congrArg E.Pr (.trans ?_
    (wide_run ν S.bare (S.wider V).bare.host (fun _ _ => rfl) (fun _ _ => rfl) (fun x s => ?_) A ())))
  · exact congrArg (fun p => aside ν (p >>= _)) (left_map _ _).symm
  · cases x <;> exact (left_map _ _).symm
theorem further : Laws.Further := by
  intro Q Z α R V ν E E' up
  refine ⟨fun S => ⟨chance_wider ν E S, fun n A => .trans ?_ (chance_wider ν E S (S.predicts n) A), real_wider ν E S, fun μ A => congrArg₂ (· - ·) (test_wider ν E S μ true A) (test_wider ν E S μ false A)⟩,
    fun S U => ?_, fun S => ⟨fun T A => ?_, fun A => ?_, fun A => ?_, fun T A => ?_⟩, fun I C RC => ⟨?_, fun A i => ?_⟩⟩
  · refine congrArg ((S.wider V).chance E' · A) (funext fun a => funext fun s => ?_)
    simp only [predicts, left, via_anyOf, via_map, fresh_wider]
  · simp only [Scheme.system, wider]
    congr 1
    · simp only [left, via_map, via_each]; rfl
    · funext pk a k; cases a
      exacts [(left_map _ _).symm, rfl]
    · funext a; cases a <;> rfl
    · funext _ p; exact p.elim
  · rw [Verifier.wrong, Verifier.wrong, pr_wide, ← aside_then]
    simp only [left, via_anyOf, via_bind, via_pure]; rfl
  · rw [Verifier.forks, Verifier.forks, pr_wide, ← aside_then]
    simp only [left, via_bind, via_pure]; rfl
  · rw [Verifier.collides, Verifier.collides, pr_wide, ← aside_then]
    simp only [left, via_bind, via_pure]; rfl
  · rw [Verifier.hits, Verifier.hits, pr_wide, ← aside_then]
    simp only [left, via_bind, via_pure]; rfl
  · rintro ((x | z) | c) s h
    exacts [⟨call (R := Two (Two R RC) V) (.inl (.inl x)), plain_call rfl le_rfl, rfl⟩,
      ⟨call (R := Two (Two R RC) V) (.inr z), plain_call rfl le_rfl, rfl⟩, (nomatch h)]
  · show Layer.Mine (privately (I := I) ν) _ _ (A i) () 0
    induction A i with
    | ret a => trivial
    | draw l k ih => exact fun b _ => ih b
    | ask x k ih =>
      rcases x with x | c
      exacts [(if_pos rfl).mpr ih, (if_neg nofun).mpr ⟨le_rfl, ih⟩]
end Vrf.Core.Proof
