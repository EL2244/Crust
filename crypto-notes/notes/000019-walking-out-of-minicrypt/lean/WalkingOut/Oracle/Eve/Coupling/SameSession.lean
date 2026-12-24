import WalkingOut.Oracle.Eve.Coupling.Calm
import WalkingOut.Oracle.Eve.RealEve
import WalkingOut.Oracle.Eve.Coupling.TrueAnswers

/-!
# The ideal experiment is a real session (Section 10.5, step 5)

If the experiment is calm and the configuration `x` merges the two tapes, then the experiment is, step by step, the real
session with the oracle `x`. The made-up answers are true as long as the table and the notes are, and true answers keep
them so.
-/

noncomputable section
namespace WalkingOut.Oracle.Ideal
open Cryptography Forest
variable {W : Forest} {Cn M : Type} {b : Table W} {x y' : W.Config} {D D' : Notes W} {R : W.Cell → Prop} {a e γ j θ : ℕ}

/-! ## The table stays true -/

/-- With a new turn the cut-off falls by `γ`. Whatever was published as too high is above the earlier cut-off. -/
theorem TableIsTrue.new_turn (table : TableIsTrue b x (θ + γ) a D) (D' : Notes W) : TableIsTrue b x θ (θ + γ) D' :=
  { table with
    now := fun h listed => (table.now h listed).imp_right (mt fun low => low.mono le_self_add)
    old := fun _ _ listed => table.now _ listed }

/-- Eve may publish the true answer for a label, unless it is an unpublished entry of the other party. -/
theorem TableIsTrue.publish (table : TableIsTrue b x θ a D') {i : Item W} {h : W.Label}
    (is_child : ∀ c, i = .inl c → h = child x c) (not_hidden : ∀ c ∈ D'.entries, child x c = h → b.listed h) :
    TableIsTrue (b.publish (.found i (answer x (.inr (h, θ))) : Result W M)) x θ a D' where
  fix := table.fix
  cells c h' published := by
    simp only [Table.publish, answer, answerWith] at published
    split_ifs at published with probed
    exacts [Option.some.inj published ▸ is_child c probed, table.cells c h' published]
  exact := table.exact.or (exact_answer x h θ)
  now := by
    rintro h' (listed | rfl)
    · exact (table.now h' listed).imp_left (Exists.imp fun _ => .inl)
    · exact (em _).imp_left fun low => ⟨θ, .inr ⟨rfl, le_rfl, low⟩⟩
  old c entry listed := by
    refine (table.old c entry (listed.elim id fun (same : child x c = h) => ?_)).imp_left (Exists.imp fun _ => .inl)
    exact same ▸ not_hidden c entry same

/-- So a probe that makes no intersection query keeps the table true. -/
theorem TableIsTrue.after_probe (table : TableIsTrue b x θ a D') (other : Matches x R γ y' D') (item : Option (Item W))
    (safe : ∀ q ∈ (probe M θ item).asked (answer x), ¬Intersects b (items y' D') q) :
    TableIsTrue (b.publish ((probe M θ item).run (answer x))) x θ a D' := by
  have not_hidden (h) (asked : .inr (h, θ) ∈ (probe M θ item).asked (answer x)) (c) (entry : c ∈ D'.entries)
      (same : child x c = h) : b.listed h :=
    by_contra fun hidden => safe (.inr (h, θ)) asked <|
      .inl ⟨inr_mem_items.2 ⟨c, entry, (other.child_eq entry).symm.trans same⟩, hidden⟩
  obtain _ | c | h := item
  · exact table
  · exact table.publish (i := .inl c) (h := child x c) (by rintro _ ⟨⟩; rfl) (not_hidden _ (.tail _ (.head _)))
  · exact table.publish (i := .inr h) (h := h) nofun (not_hidden _ (.head _))

namespace Attack
variable {T : Attack W Cn M} {s : View W Cn M} {ω : Bool → Cn × W.Config}

/-- A probe has no output. -/
@[simp] theorem output?_probe (O : W.Query → W.Answer) (item : Option (Item W)) :
    ((probe M θ item).run O).output? = none := by
  rcases item with _ | _ | _ <;> rfl

/-- Eve sees all of its result. -/
@[simp] theorem visible_probe (O : W.Query → W.Answer) (item : Option (Item W)) :
    T.visible e ((probe M θ item).run O) = (probe M θ item).run O := by
  rcases item with _ | _ | _ <;> rfl

/-! ## One step -/

/-- After `t` turns the table and the notes are true, and the messages and outputs are those of the real session. -/
structure InStep (T : Attack W Cn M) (x : W.Config) (R : W.Cell → Prop) (γ : ℕ) (ω : Bool → Cn × W.Config) (t : ℕ)
    (s : View W Cn M) : Prop where
  apart : BothApart s ω
  table : TableIsTrue s.table x (T.cutOff t) (T.cutOff t + γ) (s.notes (!T.speaker (t - 1)) (ω (!T.speaker (t - 1))))
  notes : ∀ S, NotesAreTrue x R (T.cutOff t + γ) (s.notes S (ω S))
  session : T.play (answer x) (fun S => (ω S).1) t = (s.messages, fun S => s.output S (ω S))

theorem inStep_start (agree : ∀ j : W.Cell × Bool, Fixed T.U j.1 → x j = T.x₀ j) : T.InStep x R γ ω 0 T.start where
  apart _ := .of_empty
  table := { fix := agree, cells := nofun, exact := .empty, now := nofun, old := fun _ _ => False.elim }
  notes _ := ⟨.empty, by simp [start]⟩
  session := rfl

variable [Finite Cn] [Nonempty Cn]

/-- **A safe turn** has the output of the real turn. -/
theorem InStep.after_turn (inStep : T.InStep x R γ ω e s) (shallow : T.Within (T.cutOff (e + 1)))
    (falls : T.cutOff e = T.cutOff (e + 1) + γ) (safe : T.SafeAt s e 0 ω)
    (merges : BothMerge x R γ (T.next s e 0 ω) ω) :
    (T.idealStep s e 0 (ω (T.speaker e))).1 = .output ((T.program e (ω (T.speaker e)).1 s.messages).run (answer x)) ∧
      T.InStep x R γ ω (e + 1) (T.next s e 0 ω) := by
  have table := TableIsTrue.new_turn (falls ▸ inStep.table) (s.notes (!T.speaker e) (ω (!T.speaker e)))
  have notes (S) : NotesAreTrue x R (T.cutOff (e + 1) + γ) (s.notes S (ω S)) := (inStep.notes S).mono (by omega)
  obtain ⟨real, new_notes, -⟩ := idealRun_is_real (p := T.algorithm s e 0 (ω (T.speaker e)).1) table (notes _)
    (inStep.apart _) ((shallow ..).map _) (merges_idealStep merges) safe
  have result : (T.idealStep s e 0 (ω (T.speaker e))).1 = _ := real.trans (QueryAlg.run_map ..)
  refine ⟨result, safe.apart inStep.apart, ?table, (Bool.forall_bool' (T.speaker e)).2 ⟨?speaker, ?other⟩, ?session⟩
  case table => simpa [observe, result, visible, Table.publish] using table
  case speaker => rwa [notes_speaker]
  case other => simpa using notes _
  case session =>
    rw [Turns.play, inStep.session]
    refine Prod.ext (by simp [observe, result, visible, Result.output?]) (funext ?_)
    simp [Bool.forall_bool' (T.speaker e), -Bool.forall_bool, observe, result, Result.output?]

/-- **A safe probe** has the result of the real probe. -/
theorem InStep.after_probe (inStep : T.InStep x R γ ω (e + 1) s) (safe : T.SafeAt s e (j + 1) ω)
    (merges : BothMerge x R γ (T.next s e (j + 1) ω) ω) :
    (T.idealStep s e (j + 1) (ω (T.speaker e))).1 = (probe M (T.cutOff (e + 1)) (T.heavyItem s e)).run (answer x) ∧
      T.InStep x R γ ω (e + 1) (T.next s e (j + 1) ω) := by
  obtain ⟨real, new_notes, no_intersection⟩ := idealRun_is_real (p := T.algorithm s e (j + 1) (ω (T.speaker e)).1)
    inStep.table (inStep.notes (T.speaker e)) (inStep.apart _) (within_probe ..) (merges_idealStep merges) safe
  have result : (T.idealStep s e (j + 1) (ω (T.speaker e))).1 = (probe M _ (T.heavyItem s e)).run (answer x) := real
  have table := inStep.table.after_probe (merges_idealStep merges).other _ no_intersection
  refine ⟨result, safe.apart inStep.apart, ?table, (Bool.forall_bool' (T.speaker e)).2 ⟨?speaker, ?other⟩, ?session⟩
  case table => simpa [observe, result] using table
  case speaker => rwa [notes_speaker]
  case other => simpa using inStep.notes _
  case session => simp +contextual [inStep.session, observe, result, funext_iff]

/-! ## The whole experiment -/

/-- **Step (5).** Let Eve's cut-off fall by `γ` with each turn, and stay above the parties' cut-off `θ`. Then the real
Eve and the real parties have the outputs of the ideal experiment. -/
theorem Calm.real_eq_ideal (calm : T.Calm ω) (shallow : T.Within θ) (above : ∀ e, θ ≤ T.cutOff e)
    (falls : ∀ e < T.count, T.cutOff e = T.cutOff (e + 1) + γ)
    (agree : ∀ j : W.Cell × Bool, Fixed T.U j.1 → x j = T.x₀ j) (merges : T.MergesInto x R γ ω) :
    let session := T.play (answer x) (fun S => (ω S).1) T.count
    (T.eve session.1).run (answer x) = (T.finalView ω).bestGuess ∧ session.2 = T.finalOutput ω := by
  intro session
  -- That `x` merges the entries is known at the end and passes backwards, so the invariant has it as a hypothesis.
  let Same (e j : ℕ) : Prop := BothMerge x R γ (T.view ω e j) ω →
    (T.realView session.1 e j).run (answer x) = T.view ω e j ∧ T.InStep x R γ ω (e + min j 1) (T.view ω e j)
  suffices Same T.count 0 by
    obtain ⟨same_view, inStep⟩ := this (by simpa only [BothMerge, MergesInto, finalNotes, view_U, view_Z] using merges)
    exact ⟨by simp [eve, same_view], congrArg Prod.snd inStep.session⟩
  refine calm.at_end Same ?start (fun e => ?epoch) fun e lt j safe ih => ?step
  case start => simp [Same, realView, view_start, inStep_start agree]
  case epoch => simp only [Same]; rw [realView.eq_2, view_epoch]; simp
  case step =>
    simp only [Same, view_step]
    intro merges
    obtain ⟨same_view, inStep⟩ := ih (safe.merged_before merges)
    rw [realView, QueryAlg.run_bind, same_view]
    obtain _ | j := j
    · obtain ⟨result, after⟩ := InStep.after_turn (e := e) inStep
        (fun _ _ _ => (shallow ..).mono fun _ low => low.mono (above _)) (falls e lt) safe merges
      have messages : (T.play (answer x) (fun S => (ω S).1) e).1 = _ := congrArg Prod.fst inStep.session
      exact ⟨by simp [realStep, session, Turns.getElem?_play _ _ _ lt, messages, next, result, visible], after⟩
    · obtain ⟨result, after⟩ := InStep.after_probe (by simpa using inStep) safe merges
      exact ⟨by simp [realStep, next, result], by simpa using after⟩

end Attack
end WalkingOut.Oracle.Ideal
