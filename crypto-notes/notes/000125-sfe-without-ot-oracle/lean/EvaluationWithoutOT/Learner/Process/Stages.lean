import EvaluationWithoutOT.Learner.Process.Items

/-!
# The process (Definition 6.1)

The process consists of the moves of the parties, with pretended answers, and of Eve's marks. A `Stage` is its state at
some time, as a function of the tables and of the initial memories. Whatever Eve's rules are, a state occurs exactly
when the tables agree with what it records, provided that each party's side of it can occur with that record.
-/

noncomputable section
namespace EvaluationWithoutOT.Process
open Setting

/-- A party's view: its initial memory, its present memory and its log. -/
structure Side (Req Ans V : Type) where
  start : V
  memory : V
  log : Log Req Ans

structure State (Req Ans Obs V Msg : Type) where
  σ : Record Msg Obs
  side : Party → Side Req Ans V

abbrev Stage (Addr Req Ans Obs V Msg : Type) := World Addr V → State Req Ans Obs V Msg

variable {Addr Req Ans Obs V Msg : Type} (E : Setting Addr Req Ans Obs) (D : Dialogue (Query Req) (Answer Ans) V Msg)

abbrev State.log (st : State Req Ans Obs V Msg) (p : Party) : Log Req Ans := (st.side p).log

/-! ## The steps -/

def start : Stage Addr Req Ans Obs V Msg := fun ω => ⟨⟨[], [], [E.see ω.1 []]⟩, fun p => ⟨side ω.2 p, side ω.2 p, []⟩⟩

/-- A party answers its next query. -/
def nextEntry (σ : Record Msg Obs) (a : Side Req Ans V) (O : Tables Addr) : Entry Req Ans :=
  E.entry σ.marks {k | k ∈ E.has σ.marks a.log ∨ Uses (D.ask σ.messages a.memory) k} (D.ask σ.messages a.memory) O

def Side.add (σ : Record Msg Obs) (a : Side Req Ans V) (e : Entry Req Ans) : Side Req Ans V :=
  ⟨a.start, D.learn σ.messages a.memory e.answer, e :: a.log⟩

/-- The party `p` answers its query, learns from the answer and sends its message. -/
def move (p : Party) (X : Stage Addr Req Ans Obs V Msg) : Stage Addr Req Ans Obs V Msg := fun ω =>
  let a := ((X ω).side p).add D (X ω).σ (nextEntry E D (X ω).σ ((X ω).side p) ω.1)
  ⟨⟨(X ω).σ.messages ++ [D.say a.memory], (X ω).σ.marks, (X ω).σ.sights⟩, fun p' => if p' = p then a else (X ω).side p'⟩

/-- Eve chooses a mark from her record, and looks. -/
def mark (X : Stage Addr Req Ans Obs V Msg) (rule : Record Msg Obs → Mark) : Stage Addr Req Ans Obs V Msg :=
  fun ω => ⟨(X ω).σ.mark (E.see ω.1) rule, (X ω).side⟩

/-! ## What is true of every stage -/

/-- The world `ω` agrees with the record and with the side `a` of the party `p`. -/
structure Agrees (σ : Record Msg Obs) (p : Party) (a : Side Req Ans V) (ω : World Addr V) : Prop where
  start : side ω.2 p = a.start
  sights : σ.sights = σ.marks.tails.map (E.see ω.1)
  fits : E.Fits a.log ω.1

/-- Take the side of each party `p` from a world `f p`, with the same record. In any world that agrees with the record
and with both sides, this is the state. -/
def Rectangle (X : Stage Addr Req Ans Obs V Msg) : Prop :=
  ∀ (f : Party → World Addr V) ω, (∀ p p', (X (f p)).σ = (X (f p')).σ) →
    (∀ p, Agrees E (X (f p)).σ p ((X (f p)).side p) ω) → ∀ p, (X ω).σ = (X (f p)).σ ∧ (X ω).side p = (X (f p)).side p

/-- `X` could be a stage after `i` moves and at most `m` marks. -/
structure Valid (X : Stage Addr Req Ans Obs V Msg) (i m : ℕ) : Prop where
  agrees : ∀ ω p, Agrees E (X ω).σ p ((X ω).side p) ω
  rectangle : Rectangle E X
  before : ∀ ω p, E.Before ((X ω).log p) (X ω).σ.marks
  early : i ≤ E.t + 1
  moves : ∀ ω p, ((X ω).log p).length ≤ i
  marks : ∀ ω, (X ω).σ.marks.length ≤ m
  small : ∀ ω, ∀ x ∈ (X ω).σ.marks, x.item.Small E.s E.t

variable {E D} {X : Stage Addr Req Ans Obs V Msg} {i m : ℕ}

theorem mem_log_move {p : Party} {ω : World Addr V} (p' : Party) (e : Entry Req Ans) :
    e ∈ (move E D p X ω).log p' ↔ e ∈ (X ω).log p' ∨ p' = p ∧ e = nextEntry E D (X ω).σ ((X ω).side p) ω.1 := by
  by_cases h : p' = p <;> simp [State.log, move, Side.add, h, or_comm]

theorem start_move (p p' : Party) (ω : World Addr V) : ((move E D p X ω).side p').start = ((X ω).side p').start := by
  by_cases h : p' = p <;> simp [move, Side.add, h]

protected theorem Rectangle.mark (h : Rectangle E X) (rule : Record Msg Obs → Mark) : Rectangle E (mark E X rule) := by
  intro f ω same agrees p
  have sights (p) : E.see (f p).1 (rule (X (f p)).σ :: (X (f p)).σ.marks) =
        E.see ω.1 (rule (X (f p)).σ :: (X (f p)).σ.marks) ∧
      (X (f p)).σ.sights = (X (f p)).σ.marks.tails.map (E.see ω.1) := by
    simpa [mark, Record.mark] using (agrees p).sights
  obtain ⟨σ, side⟩ := h f ω
    (fun p p' => congrArg (fun σ => Record.mk σ.messages σ.marks.tail σ.sights.tail) (same p p'))
    (fun p => ⟨(agrees p).start, (sights p).2, (agrees p).fits⟩) p
  exact ⟨by simp only [mark, Record.mark, σ, (sights p).1], side⟩

protected theorem Rectangle.move (h : Rectangle E X) (p : Party) : Rectangle E (move E D p X) := by
  intro f ω same agrees p'
  have sameBefore (p₁ p₂) : (X (f p₁)).σ = (X (f p₂)).σ := by
    have undone := congrArg (fun σ => Record.mk σ.messages.dropLast σ.marks σ.sights) (same p₁ p₂)
    simp only [move, List.dropLast_concat] at undone
    exact undone
  have old := h f ω sameBefore fun p' => ⟨(agrees p').start.trans (start_move ..), (agrees p').sights,
    fun e he => (agrees p').fits e ((mem_log_move p' e).2 (.inl he))⟩
  have new : nextEntry E D (X (f p)).σ ((X (f p)).side p) ω.1 = nextEntry E D (X (f p)).σ ((X (f p)).side p) (f p).1 :=
    (agrees p).fits _ ((mem_log_move p _).2 (.inr ⟨rfl, rfl⟩))
  refine ⟨Eq.trans ?_ (same p p'), ?_⟩ <;> simp only [move, (old p).1, (old p).2, (old p').2, new]
  by_cases e : p' = p
  · rw [e]
  · rw [ite_eq_right e, ite_eq_right e]

theorem valid_start : Valid E (start E : Stage Addr Req Ans Obs V Msg) 0 0 where
  agrees _ _ := ⟨rfl, by simp [start], by simp [start, Fits]⟩
  rectangle f ω _ h p := by
    have sights : E.see (f p).1 [] = E.see ω.1 [] := by simpa [start] using (h p).sights
    have memory : side ω.2 p = side (f p).2 p := (h p).start
    simp [start, sights, memory]
  before := by simp [start, Before, State.log]
  early := Nat.zero_le _
  moves _ _ := le_rfl
  marks _ := le_rfl
  small := by simp [start]

namespace Valid

theorem mono (h : Valid E X i m) {m' : ℕ} (le : m ≤ m') : Valid E X i m' :=
  { h with marks := fun ω => (h.marks ω).trans le }

protected theorem mark (h : Valid E X i m) {rule : Record Msg Obs → Mark} (small : ∀ σ, (rule σ).item.Small E.s E.t) :
    Valid E (mark E X rule) i (m + 1) where
  agrees ω p := ⟨(h.agrees ω p).start, by simpa [mark, Record.mark] using (h.agrees ω p).sights, (h.agrees ω p).fits⟩
  rectangle := h.rectangle.mark rule
  before ω p e he :=
    have old := h.before ω p e he
    ⟨old.marks.trans (List.suffix_cons ..),
      fun _ hk => Or.imp_left (knownKeys_mono (List.suffix_cons ..) ·) (old.keys hk), old.used, old.allowed⟩
  early := h.early
  moves := h.moves
  marks ω := Nat.succ_le_succ (h.marks ω)
  small ω := List.forall_mem_cons.2 ⟨small _, h.small ω⟩

protected theorem move (h : Valid E X i m) (le : i ≤ E.t) (allowed : ∀ l v, E.Allowed (D.ask l v)) (p : Party) :
    Valid E (move E D p X) (i + 1) m where
  agrees ω p' := by
    refine ⟨(h.agrees ω p').start.trans (start_move ..).symm, (h.agrees ω p').sights, fun e he => ?_⟩
    rcases (mem_log_move p' e).1 he with he | ⟨-, rfl⟩
    exacts [(h.agrees ω p').fits e he, rfl]
  rectangle := h.rectangle.move p
  before ω p' e he := by
    have has : E.has (X ω).σ.marks ((X ω).log p') ⊆ E.has (X ω).σ.marks ((move E D p X ω).log p') :=
      fun _ hk => Or.imp_right (fun ⟨e, he, used⟩ => ⟨e, (mem_log_move p' e).2 (.inl he), used⟩) hk
    rcases (mem_log_move p' e).1 he with old | ⟨rfl, rfl⟩
    · have old := h.before ω p' e old
      exact ⟨old.marks, fun _ hk => has (old.keys hk), old.used, old.allowed⟩
    · exact ⟨List.suffix_refl _, fun _ hk => Or.elim hk (has ·) fun used => .inr ⟨_, he, used⟩, fun _ => Or.inr,
        allowed _ _⟩
  early := Nat.succ_le_succ le
  moves ω p' := by
    by_cases e : p' = p
    · simpa [State.log, move, Side.add, e] using h.moves ω p
    · simpa [State.log, move, e] using Nat.le_succ_of_le (h.moves ω p')
  marks := h.marks
  small := h.small

/-- A party has few items. -/
theorem few (h : Valid E X i m) {I : Log Req Ans → Set Item} (modest : E.Modest I) (ω : World Addr V) (p : Party) :
    Few (I ((X ω).log p)) E.N :=
  (modest.few (h.before ω p) (h.agrees ω p).fits).of_le (Nat.mul_le_mul_right _ ((h.moves ω p).trans h.early))

end Valid
end EvaluationWithoutOT.Process
