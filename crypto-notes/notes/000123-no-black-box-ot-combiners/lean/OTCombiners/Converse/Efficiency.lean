import OTCombiners.Converse.Nonadaptive
import OTCombiners.Converse.Execution
/-! # The protocol of a scheme takes polynomial time, and so does putting a view together -/
noncomputable section
namespace OTCombiners.Converse.Scheme
open Complexity

@[polytime] theorem polyTime_pad : PolyTime fun x : ℕ × Bitstring => pad x.1 x.2 := by
  simp only [pad_eq_take]
  polytime

variable {m K : ℕ} {X Y : Type} (S : Scheme m K X Y) {s : Shape} (hs : s.IsPolyTime)
include hs

theorem polyTime_viewOfRun (p : Party) (r : Fin K) : PolyTime (S.viewOfRun s p r) := by
  obtain ⟨_, _, _⟩ := hs
  polytime

theorem nonadaptive_knownOfRuns (p : Party) : Nonadaptive fun O V => S.knownOfRuns s O p V := .pi fun r =>
  have := S.polyTime_viewOfRun hs p r
  (Nonadaptive.ask (q := fun V => ((S.candidate r, .inr (S.viewOfRun s p r V)) : Call m)) (by polytime)).map
    (fun V output => firstTwo ((S.viewOfRun s p r V).input ++ output)) (by polytime)

theorem nonadaptive_messageOfRun (p : Party) : Nonadaptive fun O V => S.messageOfRun s O p V := .pi fun r =>
  have := S.polyTime_viewOfRun hs p r
  have := hs.messages
  (Nonadaptive.ask (q := fun V => ((S.candidate r, .inl (S.viewOfRun s p r V)) : Call m)) (by polytime)).map
    (fun V next => if S.start r ≤ V.messages.length ∧ V.messages.length < S.start r + s.messages V.κ then next else [])
    (by polytime)

variable [Fintype X] [Fintype Y]

/-- Put the view of one run among the views of the others. -/
theorem polyTime_assemble (input : Bitstring) (spare : Fin K → Bool) (last : X × Y) (r : Fin K) :
    PolyTime fun x : (Fin K → View) × View =>
      S.assemble s x.2.κ input spare last (Function.update x.1 r x.2) (rounds s x.2.κ + 2) := by
  obtain ⟨_, _, _⟩ := hs
  have := polyTime_of_finite spare
  have := polyTime_of_finite S.start
  polytime

variable [Nonempty X] [Nonempty Y]

omit [Nonempty Y] in
theorem nonadaptive_message (p : Party) : Nonadaptive fun O V => S.message s O p V := by
  have asked := (S.nonadaptive_messageOfRun hs p).pair (S.nonadaptive_knownOfRuns hs p)
  obtain ⟨_, _, _⟩ := hs
  let last (x : (Bool × Bool) × (Fin K → Bool × Bool) × Tape (Fintype.card X)) : Bitstring := match p with
    | .bob => write (S.request x.1.1 x.2.1)
    | .alice => write (S.reply x.1 x.2.1 (Function.invFun marker x.2.2))
  have (last : _ → Bitstring) (_ : PolyTime last) := asked.map
    (fun V x => if V.messages.length < rounds s V.κ then join (s.length V.κ) x.1
      else last (firstTwo V.input, x.2, (fit (V.messages.getD (rounds s V.κ) []) : Tape (Fintype.card X))))
    (by polytime)
  cases p <;> exact this last (polyTime_of_finite _)

theorem nonadaptive_output : Nonadaptive fun O V => (S.protocol s O).output V := by
  have := hs.messages
  have (last : _ → Bool) (_ : PolyTime last) := (S.nonadaptive_knownOfRuns hs .bob).map
    (fun V x => last (V.input.getD 0 false, x, (fit (V.messages.getD (rounds s V.κ + 1) []) : Tape (Fintype.card Y))))
    (by polytime)
  exact this (fun x => S.output x.1 x.2.1 (Function.invFun marker x.2.2)) (polyTime_of_finite _)

/-- **The protocol of a scheme is a polynomial-time construction.** -/
theorem exists_construction [Nonempty (Fin m)] : ∃ next output,
    let C : Construction (Call m) := ⟨combinedShape K X Y s, next, output⟩
    C.IsPolyTime ∧ ∀ O, C.run O = S.protocol s O := by
  obtain ⟨next, fast, runs⟩ := (((S.nonadaptive_message hs .bob).pair (S.nonadaptive_message hs .alice)).map
    (fun V x => if V.messages.length % 2 = 0 then x.1 else x.2) (by polytime)).exists_algorithm
  obtain ⟨output, fast', runs'⟩ := (S.nonadaptive_output hs).exists_algorithm
  obtain ⟨_, _, _⟩ := hs
  refine ⟨next, output, ⟨by constructor <;> dsimp only [combinedShape] <;> polytime, fast, fast'⟩, fun O => ?_⟩
  refine congrArg₂ OT.mk (funext fun V => congrArg fit ?_) (congrFun runs' O)
  simp only [runs, speaker]
  split_ifs <;> rfl

end OTCombiners.Converse.Scheme
