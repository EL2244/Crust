import Shared.Complexity.Machines.Terms

/-!
# The stack machine for the rounds of a dialogue

Polynomial-time maps are terms of the shared calculus, which compiles them to commands on four stacks. A round
evaluates a term to a pair of a string and a state, prints the string, and halts with the state on the main stack. One
machine holds three such rounds: the first, which reads the input, and one for each answer of the oracle.
-/

noncomputable section

namespace MALowerBound

open Complexity Stacks StackMachine

/-- Evaluates the term to a pair, and moves its first part, a string, to the stack that is printed. -/
def roundCmd (t : Term) : Cmd := t.code ;; pop ;; writeAll ;; move A B

theorem run_writeAll_append (y rest a : List Bool) :
    Run writeAll ⟨(Tree.ofBits y).word ++ rest, a, [], []⟩ ⟨rest, y.reverse ++ a, [], []⟩ (9 * y.length + 3) := by
  induction y generalizing a with
  | nil => exact .done (.no rfl .skip) rfl
  | cons b y ih =>
    rw [List.reverse_cons, List.append_assoc, List.length_cons]
    cases b
    · exact .mono (Run.again true (.yes rfl .push) rfl (.no rfl .push) (ih _)) (by omega)
    · exact .mono (Run.again true (.yes rfl .push) rfl
        (.yes rfl (.seq (.no rfl .skip) (.seq (.no rfl .skip) .push))) (ih _)) (by omega)

variable {t : Term} {u v : Tree} {x q : List Bool} {m N h : ℕ}

theorem length_add_size_lt (ev : Eval t u (.node (.ofBits q) v) m) : q.length + v.size < u.size + m := by
  have : (Tree.ofBits q).size + v.size + 1 ≤ _ := ev.size_le
  have := Tree.length_lt_size_ofBits q
  omega

theorem run_round (ev : Eval t u (.node (.ofBits q) v) m) (cheap : u.size + m ≤ N) :
    Run (roundCmd t) ⟨u.word, [], [], []⟩ ⟨v.word, [], q, []⟩ (N * (60 * N) + 20 * N) := by
  have evaluate := ev.on cheap []
  have write := run_writeAll_append q v.word []
  have turn := run_moveAB q.reverse v.word [] []
  simp only [List.append_nil, List.reverse_reverse, List.length_reverse] at evaluate write turn
  refine (evaluate.seq (.seq (.yes rfl .skip) (write.seq turn))).mono ?_
  have := length_add_size_lt ev
  have : m * (60 * N) ≤ N * (60 * N) := Nat.mul_le_mul_right _ (by omega)
  omega

/-- From the configuration `c`, the machine prints `q` and halts with `v` on the main stack, all in the space `h`. -/
def Prints {Q : Type} (S : StackMachine Q Name) (x : List Bool) (h : ℕ) (c : Config Q Name) (q : List Bool)
    (v : Tree) : Prop :=
  S.Stays x h c ⟨none, 0, St.get ⟨v.word, [], [], []⟩, q⟩ ∧ q.length ≤ h

theorem reaches_print (c : Cmd) (x rest y o : List Bool) :
    c.stackMachine.Reaches x ⟨some (.inr (some true)), 0, St.get ⟨rest, [], y, []⟩, o⟩
      ⟨none, 0, St.get ⟨rest, [], [], []⟩, o ++ y⟩ (y.length + 1) := by
  induction y generalizing o with
  | nil =>
    refine .one ?_
    simp only [StackMachine.step, Cmd.stackMachine, St.apply_op]
    simp [Move.offset, St.get, St.set, StackOp.apply]
  | cons b y ih =>
    rw [List.append_cons, List.length_cons, Nat.add_comm]
    refine (Reaches.one ?_).trans (ih _)
    simp only [StackMachine.step, Cmd.stackMachine, St.apply_op]
    simp [Move.offset, St.get, St.set, StackOp.apply]

/-- One machine with three entry points. It prints and halts after each of the three commands. -/
theorem exists_entry_points (first : Cmd) (reply : Bool → Cmd) :
    ∃ (Q : Type) (_ : Finite Q) (S : StackMachine Q Name) (resume : Bool → Q), ∀ {x rest q : List Bool} {n : ℕ},
      let last : Config Q Name := ⟨none, 0, St.get ⟨rest, [], [], []⟩, q⟩
      (Run first ⟨[], [], x, []⟩ ⟨rest, [], q, []⟩ n → S.Reaches x (S.run x 0) last (2 * x.length + n + q.length + 5)) ∧
      ∀ {s} b, Run (reply b) s ⟨rest, [], q, []⟩ n → S.Reaches x (s.at (resume b)) last (n + (q.length + 1)) := by
  -- The replies are in a branch that is never taken, and is entered only from outside.
  let c : Cmd := .push C false ;; .ite C (.ite C (reply true) (reply false)) first
  let label : ∀ b, (reply b).Lab → c.Lab ⊕ Option Bool
    | true, l => .inl (.inr (some (.inl (some (.inl l)))))
    | false, l => .inl (.inr (some (.inl (some (.inr l)))))
  have := c.fintypeLab
  refine ⟨_, inferInstance, c.stackMachine, fun b => label b (reply b).entry, fun {x rest q n} => ⟨fun run => ?_, ?_⟩⟩
  · have all : Run c ⟨[], [], x, []⟩ _ _ := .seq .push (.no rfl run)
    exact (((c.reaches_read x).trans (all.reaches _ _ c.contains)).trans (reaches_print c x rest q [])).mono (by omega)
  · exact fun b run => (run.reaches (label b) _ (by cases b <;> exact fun _ _ => rfl)).trans
      (reaches_print c x rest q [])

/-- The space that suffices for a round of cost `N`. -/
def roundSpace (N : ℕ) : ℕ := N * (60 * N) + 50 * N

/-- **The machine for three terms.** It evaluates `first` on its input, and when it is resumed with the answer `b`, it
evaluates `reply b` on the tree that it has kept. -/
theorem exists_stackMachine (first : Term) (reply : Bool → Term) :
    ∃ (Q : Type) (_ : Finite Q) (S : StackMachine Q Name) (resume : Bool → Q), ∀ {x q v m N},
      (Eval first (.ofBits x) (.node (.ofBits q) v) m → (Tree.ofBits x).size + m ≤ N →
        Prints S x (roundSpace N) (S.run x 0) q v) ∧
      ∀ {u} b, Eval (reply b) u (.node (.ofBits q) v) m → u.size + m ≤ N →
        Prints S x (roundSpace N) (St.at ⟨u.word, [], [], []⟩ (resume b)) q v := by
  obtain ⟨Q, finite, S, resume, runs⟩ :=
    exists_entry_points (move B A ;; .push M false ;; readAll ;; roundCmd first) fun b => roundCmd (reply b)
  refine ⟨Q, finite, S, resume, fun {x q v m N} => ⟨fun ev cheap => ?_, fun {u} b ev cheap => ?_⟩⟩
  · have turn := run_moveBA x [] [] []
    have read := run_readAll x.reverse []
    simp only [List.append_nil, List.reverse_reverse, List.length_reverse] at turn read
    have := length_add_size_lt ev
    have := Tree.length_lt_size_ofBits x
    unfold roundSpace
    exact ⟨(runs.1 (turn.seq (.seq .push (read.seq (run_round ev cheap))))).stays fun _ =>
      show 0 + _ ≤ _ by omega, by omega⟩
  · have := length_add_size_lt ev
    have := u.length_word
    unfold roundSpace
    exact ⟨(runs.2 b (run_round ev cheap)).stays (main_le (by omega) (show 0 + _ ≤ _ by omega)), by omega⟩

end MALowerBound
