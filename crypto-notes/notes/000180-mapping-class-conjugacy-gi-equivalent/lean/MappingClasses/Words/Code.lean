import Shared.Complexity.Classes.RecognizedNumbers
import MappingClasses.Words.Defs
import MappingClasses.Words.Recompression

/-!
# The code of a word

The code of a word is its canonical straight-line program. So equal words have equal codes, and a word can be computed
as soon as any program for it can. This file has the two basic operations: multiplying two words, and taking a word
apart.
-/

noncomputable section

namespace MappingClasses

open Complexity

open StraightLine

variable {α : Type*} {e : α → Tree} {β : Type} [Coded β]

namespace Word

open Classical in
/-- The canonical program. -/
@[irreducible] def program (w : Word β) : Program Register β := canonical w.toList

@[simp] theorem word_program (w : Word β) : word w.program = w.toList := by
  classical
  rw [program, word_canonical]

/-- An algorithm stores a word as its canonical program. -/
instance : Coded (Word β) :=
  ⟨fun w => enc w.program, fun u v h => Word.ext (by simpa using congrArg word (enc_injective h))⟩

variable {u v w : α → Word β}

theorem ptime_program (hw : PTime e w) : PTime e fun a => (w a).program := hw

/-- A word can be computed from any program for it. -/
theorem ptime_of_program {ι : Type} [Coded ι] [DecidableEq ι] {P : α → Program ι β} (hP : PTime e P)
    (eq : ∀ a, word (P a) = (w a).toList) : PTime e w := by
  classical
  exact (ptime_canonical hP).congr (g := fun a => (w a).program) fun a => by rw [program, eq]

/-- The codes of words can be told from other strings. -/
@[ptime] theorem recognized (h : Recognized e fun _ => β) : Recognized e fun _ => Word β :=
  have register : Recognized e fun _ => Register := .prod .nat (.prod .nat .nat)
  have phrase := (register.sum h).list
  ((register.prod phrase).list.prod phrase).of_retraction (fun _ => program) (fun _ P => ⟨word P⟩) (fun _ _ => rfl)
    (ptime_of_program .var fun _ => rfl) (by simp)

/-- A list can be compressed. -/
@[ptime] theorem ptime_mk {l : α → List β} (hl : PTime e l) : PTime e fun a => Word.mk (l a) :=
  ptime_of_program (ι := Unit) (P := fun a => ([], (l a).map .inr)) (by polytime) (by simp [word])

/-- Compressed words can be multiplied. -/
@[ptime] theorem ptime_append (hu : PTime e u) (hv : PTime e v) : PTime e fun a => u a ++ v a :=
  ptime_of_program (P := fun a => concat (u a).program (v a).program)
    (by have := ptime_program hu; have := ptime_program hv; polytime [Sum.map])
    (by simp [word_concat])

/-! ## Taking a word apart -/

/-- The words of all factors of all phrases of the program, at all stages of its execution. -/
def stages (w : Word β) : List (Word β) :=
  w.program.1.tails.flatMap fun R => (w.program.2 :: w.program.1.map (·.2)).flatMap fun r =>
    r.tails.flatMap fun s => (List.range (s.length + 1)).map fun k => ⟨word (R, s.take k)⟩

theorem mem_stages {w x : Word β} : x ∈ w.stages ↔ ∃ P : Program Register β,
    (P.1 <:+ w.program.1 ∧ ∃ r ∈ w.program.2 :: w.program.1.map (·.2), P.2 <:+: r) ∧ ⟨word P⟩ = x := by
  simp only [stages, List.mem_flatMap, List.mem_map, List.mem_tails, List.mem_range]
  constructor
  · rintro ⟨R, hR, r, hr, s, hs, k, -, rfl⟩
    exact ⟨_, ⟨hR, r, hr, (s.take_prefix k).isInfix.trans hs.isInfix⟩, rfl⟩
  · rintro ⟨⟨R, s⟩, ⟨hR, r, hr, p, q, rfl⟩, rfl⟩
    exact ⟨R, hR, _, hr, s ++ q, ⟨p, by simp⟩, s.length, by simp, by simp⟩

theorem exists_append_of_mem_stages {w x : Word β} (h : x ∈ w.stages) (long : 2 ≤ x.toList.length) :
    ∃ u ∈ w.stages, ∃ v ∈ w.stages, u.toList ≠ [] ∧ v.toList ≠ [] ∧ x = u ++ v := by
  obtain ⟨P, ⟨hR, hr⟩, rfl⟩ := mem_stages.1 h
  clear h
  induction P using word_induction with
  | call rule R i ih =>
    rw [word_call] at long ⊢
    refine ih ((List.suffix_cons ..).trans hR) ?_ long
    split_ifs
    exacts [⟨rule.2, .tail _ (List.mem_map_of_mem (hR.subset List.mem_cons_self)), List.infix_refl _⟩, hr]
  | cons R s t r ih ih' =>
    have head := hr.imp fun _ => And.imp_right (List.prefix_append [s] (t :: r)).isInfix.trans
    have tail := hr.imp fun _ => And.imp_right (List.suffix_cons s (t :: r)).isInfix.trans
    rw [word_cons] at long ⊢
    by_cases hu : word (R, [s]) = []
    · rw [hu] at long ⊢
      exact ih' hR tail long
    by_cases hv : word (R, t :: r) = []
    · rw [hv, List.append_nil] at long ⊢
      exact ih hR head long
    exact ⟨_, mem_stages.2 ⟨(R, [s]), ⟨hR, head⟩, rfl⟩, _, mem_stages.2 ⟨(R, t :: r), ⟨hR, tail⟩, rfl⟩, hu, hv, rfl⟩
  | _ => simp [word, contents] at long

/-- The word `x` is reached from `w` by splitting members of `C` into members of `C`. -/
def IsUsed (C : List (Word β)) (w x : Word β) : Prop := ∃ i j, C.get i = w ∧ C.get j = x ∧
  Relation.ReflTransGen (fun i j => ∃ z ∈ C, C.get i = C.get j ++ z ∨ C.get i = z ++ C.get j) i j

open Classical in
/-- The *parts* of `w` are polynomially many of its factors. They include `w`, and each part of two or more letters is a
product of two shorter ones. So they are the words of the rules of a straight-line program for `w`. -/
@[irreducible] def parts (w : Word β) : List (Word β) := w.stages.filter fun x => IsUsed w.stages w x

@[ptime] theorem ptime_parts (hw : PTime e w) : PTime e fun a => (w a).parts := by
  have := ptime_program hw
  obtain ⟨read, hread, eq⟩ : ∃ read : Program Register β → Word β, PolyTime read ∧ ∀ P, ⟨word P⟩ = read P :=
    ⟨fun P => ⟨word P⟩, (ptime_of_program .self fun _ => rfl).polyTime, fun _ => rfl⟩
  have : PTime e fun a => (w a).stages := by simp only [stages, eq]; polytime
  simp only [parts]
  polytime

theorem mem_parts {w x : Word β} : x ∈ w.parts ↔ IsUsed w.stages w x := by
  simp only [parts, List.mem_filter, decide_eq_true_eq, and_iff_right_iff_imp]
  exact fun ⟨_, j, _, h, _⟩ => h ▸ List.get_mem ..

theorem mem_parts_self (w : Word β) : w ∈ w.parts :=
  let ⟨i, h⟩ := List.get_of_mem <| (mem_stages (w := w) (x := w)).2
    ⟨w.program, ⟨List.suffix_refl _, _, List.mem_cons_self, List.infix_refl _⟩, by simp⟩
  mem_parts.2 ⟨i, i, h, h, .refl⟩

theorem isInfix_of_mem_parts {w x : Word β} (h : x ∈ w.parts) : x.toList <:+: w.toList := by
  obtain ⟨i, j, start, rfl, path⟩ := mem_parts.1 h
  clear h
  induction path with
  | refl => rw [start]
  | tail _ step ih =>
    obtain ⟨z, -, eq | eq⟩ := step <;> rw [eq] at ih
    exacts [(List.prefix_append ..).isInfix.trans ih, (List.suffix_append ..).isInfix.trans ih]

/-- A part of two or more letters is a product of two shorter parts. -/
theorem exists_append_of_mem_parts {w x : Word β} (h : x ∈ w.parts) (long : 2 ≤ x.toList.length) :
    ∃ u ∈ w.parts, ∃ v ∈ w.parts, u.toList ≠ [] ∧ v.toList ≠ [] ∧ x = u ++ v := by
  obtain ⟨i, j, start, rfl, path⟩ := mem_parts.1 h
  obtain ⟨u, hu, v, hv, split⟩ := exists_append_of_mem_stages (List.get_mem ..) long
  obtain ⟨k, rfl⟩ := List.get_of_mem hu
  obtain ⟨l, rfl⟩ := List.get_of_mem hv
  exact ⟨_, mem_parts.2 ⟨i, k, start, rfl, path.tail ⟨_, hv, .inl split.2.2⟩⟩,
    _, mem_parts.2 ⟨i, l, start, rfl, path.tail ⟨_, hu, .inr split.2.2⟩⟩, split⟩

end Word

end MappingClasses
