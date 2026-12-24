import OneWayHelp.Remarks.Statements
import OneWayHelp.Separation.FullyBlackBox
import OneWayHelp.Separation.SemiBlackBox

/-!
# The helper gives no one-way function of any output length

The two separations solve any efficient puzzle, so the length of the values plays no part in them.
-/

noncomputable section
namespace OneWayHelp
open Complexity Cryptography Filter

/-- The puzzle of inverting a function whose values are arbitrary strings. -/
abbrev Puzzle.anyLength {C : (∀ κ, Helper κ) → ∀ ℓ, Str ℓ → List Bool} (h : BlackBox C) : Puzzle where
  Y _ := List Bool
  K := Str
  blank _ := 0
  draw Z ℓ := law fun v => (C Z ℓ v, v)
  efficient :=
    have length : PTime (fun p : (∀ κ, Helper κ) × ℕ => enc p.2) fun p => p.2 := PTree.self
    OPPT.law (X := fun p : (∀ κ, Helper κ) × ℕ => Str p.2) (f := fun p v => (C p.1 p.2 v, v)) (by polytime) <|
      OTime.pair ((h.offers (shortAnswers_helper.offers _ Prod.fst)).apply length) PTime.var.oTime

theorem separationsHoldForAnyOutputLength : SeparationsHoldForAnyOutputLength := by
  refine ⟨fun s ⟨C, ⟨efficient, _⟩, proof⟩ => ?_, fun reduction => ?_⟩
  · obtain ⟨S, hS, reduces⟩ := proof 1
    obtain ⟨Z, E, valid, solves, secure⟩ := (Puzzle.anyLength efficient).exists_harmless_solver 1
    obtain ⟨d', broken⟩ := reduces Z E valid <| s.violated_of_eventually <|
      (eventually_inverts.and solves).mono fun _ h => h.1 h.2
    exact secure S hS d' broken
  · have := countable_blackBox (Ω := ∀ κ, Helper κ) (Ω' := ∀ ℓ, Str ℓ → List Bool)
      (ask_injective_family fun _ => Function.injective_id)
    obtain ⟨Z, valid, secure, solved⟩ := exists_hiding_world
      fun C : {C : (∀ κ, Helper κ) → ∀ ℓ, Str ℓ → List Bool // BlackBox C} => Puzzle.anyLength C.2
    obtain ⟨C, efficient, -, preserves⟩ := reduction Z valid
    obtain ⟨K, time, solves⟩ := solved ⟨C, efficient⟩ 1
    exact preserves secure _ ((Puzzle.anyLength efficient).lookUp_efficient time (by dsimp only; polytime)
      ⟨⟨0, (0 : Str 0)⟩, .nat, presentable_functions.answer⟩) 1 <|
      (solves.and_eventually eventually_inverts).mono fun _ h => h.2 h.1

end OneWayHelp
