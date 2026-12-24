import Shared.Complexity.Machines.StackMachine

/-!
# Structured programs on stacks

A program with conditionals and loops works on stacks of bits, a read-only input and a write-only output. A Turing machine
carries it out in as much space as the highest stack takes. Its states are the places in the text of the program.
-/

namespace RamSpace.Compile

open Complexity
open TuringMachine (inputCell)

structure State where
  /-- The position of the input head. -/
  head : ℕ
  stack : ℕ → List Bool
  output : List Bool

inductive Atom
  | op (k : ℕ) (o : StackOp)
  | move (m : Move)
  | print (b : Bool)

def Atom.apply (x : List Bool) (σ : State) : Atom → State
  | op k o => { σ with stack := fun j => if j = k then o.apply (σ.stack j) else σ.stack j }
  | move m => { σ with head := min (σ.head + m.offset).toNat (x.length + 1) }
  | print b => { σ with output := σ.output ++ [b] }

/-- A test looks at the top of a stack or at the cell under the input head. -/
inductive Test
  | top (k : ℕ) (p : Option Bool → Bool)
  | input (p : Option Bool → Bool)

def Test.eval (cell : Option Bool) (tops : ℕ → Option Bool) : Test → Bool
  | top k p => p (tops k)
  | input p => p cell

def Test.holds (t : Test) (x : List Bool) (σ : State) : Bool := t.eval (inputCell x σ.head) fun k => (σ.stack k).head?

inductive Cmd
  | atom (a : Atom)
  | seq (c d : Cmd)
  | ite (t : Test) (c d : Cmd)
  | loop (t : Test) (c : Cmd)

scoped infixr:30 " ;; " => Cmd.seq

abbrev push (k : ℕ) (b : Bool) : Cmd := .atom (.op k (.push b))
abbrev pop (k : ℕ) : Cmd := .atom (.op k .pop)
abbrev walk (m : Move) : Cmd := .atom (.move m)

/-- `Runs x s c σ τ`: on the input `x` the program leads from `σ` to `τ`, and no stack grows beyond the height `s`. -/
inductive Runs (x : List Bool) (s : ℕ) : Cmd → State → State → Prop
  | atom {σ} (a : Atom) : (∀ k, (σ.stack k).length ≤ s → ((a.apply x σ).stack k).length ≤ s) →
      Runs x s (.atom a) σ (a.apply x σ)
  | seq {c d σ τ υ} : Runs x s c σ τ → Runs x s d τ υ → Runs x s (c ;; d) σ υ
  | yes {t c d σ τ} : t.holds x σ = true → Runs x s c σ τ → Runs x s (.ite t c d) σ τ
  | no {t c d σ τ} : t.holds x σ = false → Runs x s d σ τ → Runs x s (.ite t c d) σ τ
  | done {t c σ} : t.holds x σ = false → Runs x s (.loop t c) σ σ
  | again {t c σ τ υ} : t.holds x σ = true → Runs x s c σ τ → Runs x s (.loop t c) τ υ → Runs x s (.loop t c) σ υ

variable {x y : List Bool} {s m : ℕ} {c : Cmd} {σ τ τ' : State} {Q : Type}

theorem Runs.cast (h : Runs x s c σ τ) (eq : τ = τ') : Runs x s c σ τ' := eq ▸ h

theorem Runs.walk (m : Move) : Runs x s (walk m) σ ((Atom.move m).apply x σ) := .atom _ fun _ h => h

/-! ## The machine -/

/-- The places in a program. -/
def Cmd.Place : Cmd → Type
  | atom _ => Unit
  | seq c d => c.Place ⊕ d.Place
  | ite _ c d => Option (c.Place ⊕ d.Place)
  | loop _ c => Option c.Place

instance Cmd.finite_place (c : Cmd) : Finite c.Place := by induction c <;> unfold Place <;> infer_instance

def Cmd.entry : (c : Cmd) → c.Place
  | atom _ => ()
  | seq c _ => .inl c.entry
  | ite .. | loop .. => none

def Test.stack : Test → ℕ
  | top k _ => k
  | input _ => 0

/-- A bound on the stacks that the program looks at. -/
def Cmd.width : Cmd → ℕ
  | atom _ => 0
  | seq c d => c.width + d.width
  | ite t c d => t.stack + c.width + d.width
  | loop t c => t.stack + c.width

/-- What a machine with `m` stacks does in one of its states. -/
abbrev Rule (Q : Type) (m : ℕ) : Type := Option Bool → (Fin m → Option Bool) → StackMachine.Action Q (Fin m)

def Atom.rule (next : Option Q) : Atom → Rule Q m
  | op k o, _, _ => { next, op := fun j => if j.val = k then o else .keep }
  | move m, _, _ => { next, inputMove := m }
  | print b, _, _ => { next, print := some b }

def Test.rule (t : Test) (yes no : Option Q) : Rule Q m := fun cell tops =>
  { next := bif t.eval cell fun k => if h : k < m then tops ⟨k, h⟩ else none then yes else no }

/-- The rule at each place, if the places are the states `e p` and the machine goes on in the state `exit`. -/
def Cmd.rule : (c : Cmd) → (e : c.Place → Q) → (exit : Option Q) → c.Place → Rule Q m
  | atom a, _, exit, _ => a.rule exit
  | seq c d, e, _, .inl p => c.rule (fun p => e (.inl p)) (some (e (.inr d.entry))) p
  | seq _ d, e, exit, .inr p => d.rule (fun p => e (.inr p)) exit p
  | ite t c d, e, _, none => t.rule (some (e (some (.inl c.entry)))) (some (e (some (.inr d.entry))))
  | ite _ c _, e, exit, some (.inl p) => c.rule (fun p => e (some (.inl p))) exit p
  | ite _ _ d, e, exit, some (.inr p) => d.rule (fun p => e (some (.inr p))) exit p
  | loop t c, e, exit, none => t.rule (some (e (some c.entry))) exit
  | loop _ c, e, _, some p => c.rule (fun p => e (some p)) (some (e none)) p

def State.config (σ : State) (q : Option Q) : StackMachine.Config Q (Fin m) := ⟨q, σ.head, fun k => σ.stack k, σ.output⟩

/-- The input head is on its tape, and no stack is higher than `s`. -/
def State.Within (σ : State) (x : List Bool) (s : ℕ) : Prop := σ.head ≤ x.length + 1 ∧ ∀ k, (σ.stack k).length ≤ s

theorem Runs.within (h : Runs x s c σ τ) (hσ : σ.Within x s) : τ.Within x s := by
  induction h with
  | atom a low =>
    refine ⟨?_, fun k => low k (hσ.2 k)⟩
    cases a
    exacts [hσ.1, min_le_right .., hσ.1]
  | seq _ _ a b | again _ _ _ a b => exact b (a hσ)
  | yes _ _ a | no _ _ a => exact a hσ
  | done => exact hσ

/-- From the configuration `d`, the machine goes on to halt with the output `y`, and no stack is higher than `s`. -/
def Succeeds (S : StackMachine Q (Fin m)) (x y : List Bool) (s : ℕ) (d : StackMachine.Config Q (Fin m)) : Prop :=
  (∃ t, ((S.step x)^[t] d).state = none ∧ ((S.step x)^[t] d).output = y) ∧ ∀ t k, (((S.step x)^[t] d).stack k).length ≤ s

variable {S : StackMachine Q (Fin m)} {q : Q} {r r' : Option Q}

theorem Succeeds.halted (hσ : σ.Within x s) : Succeeds S x σ.output s (σ.config none) :=
  ⟨⟨0, rfl, rfl⟩, fun t k => by rw [Function.iterate_fixed rfl]; exact hσ.2 k⟩

theorem Succeeds.step {d} (h : Succeeds S x y s d) (hσ : σ.Within x s) (eq : S.step x (σ.config r) = d) :
    Succeeds S x y s (σ.config r) := by
  subst eq
  obtain ⟨⟨t, halts⟩, low⟩ := h
  exact ⟨⟨t + 1, halts⟩, fun | 0 => fun k => hσ.2 k | t + 1 => low t⟩

theorem Succeeds.atom {a : Atom} (h : Succeeds S x y s ((a.apply x σ).config r)) (hσ : σ.Within x s)
    (rule : S.action q = a.rule r) : Succeeds S x y s (σ.config (some q)) := by
  refine h.step hσ ?_
  have keep (l) : StackOp.keep.apply l = l := rfl
  cases a <;> simp [StackMachine.step, State.config, rule, Atom.rule, Atom.apply, Move.offset, hσ.1, keep]
  funext j
  split <;> rfl

theorem Succeeds.test {t : Test} {b : Bool} (hb : t.holds x σ = b) (hσ : σ.Within x s) (lt : t.stack < m)
    (rule : S.action q = t.rule r r') (h : Succeeds S x y s (σ.config (bif b then r else r'))) :
    Succeeds S x y s (σ.config (some q)) := by
  subst hb
  refine h.step hσ ?_
  cases t <;> rw [Test.stack] at lt <;>
    simp [StackMachine.step, State.config, rule, Test.rule, Test.holds, Test.eval, Move.offset, hσ.1, StackOp.apply, lt]

/-- A machine that contains the rules of a program follows its runs. -/
theorem Runs.succeeds (h : Runs x s c σ τ) (hσ : σ.Within x s) (lt : c.width < m) (e : c.Place → Q) (exit : Option Q)
    (rules : ∀ p, S.action (e p) = c.rule e exit p) (rest : Succeeds S x y s (τ.config exit)) :
    Succeeds S x y s (σ.config (some (e c.entry))) := by
  induction h generalizing exit with
  | atom a => exact rest.atom hσ (rules _)
  | seq first _ a b =>
    rw [Cmd.width] at lt
    exact a hσ (by omega) _ _ (fun p => rules (.inl p)) (b (first.within hσ) (by omega) _ _ (fun p => rules (.inr p)) rest)
  | yes test _ a =>
    rw [Cmd.width] at lt
    exact .test test hσ (by omega) (rules none) (a hσ (by omega) _ _ (fun p => rules (some (.inl p))) rest :)
  | no test _ a =>
    rw [Cmd.width] at lt
    exact .test test hσ (by omega) (rules none) (a hσ (by omega) _ _ (fun p => rules (some (.inr p))) rest :)
  | done test => exact .test test hσ (Nat.lt_of_add_right_lt lt) (rules none) rest
  | again test first _ a b =>
    exact .test test hσ (Nat.lt_of_add_right_lt lt) (rules none)
      (a hσ (Nat.lt_of_add_left_lt lt) _ _ (fun p => rules (some p)) (b (first.within hσ) lt e exit rules rest) :)

/-- A Turing machine carries out a program in the same space. -/
theorem Cmd.exists_machine (c : Cmd) : ∃ T : TuringMachine, ∀ x s τ, Runs x s c ⟨1, fun _ => [], []⟩ τ →
    (∃ time, T.Outputs x τ.output time) ∧ T.UsesSpace x s := by
  let S : StackMachine c.Place (Fin (c.width + 1)) := ⟨c.entry, c.rule id none⟩
  obtain ⟨T, outputs, space⟩ := S.exists_machine
  refine ⟨T, fun x s τ h => ?_⟩
  have start : State.Within ⟨1, fun _ => [], []⟩ x s := ⟨Nat.le_add_left .., fun _ => Nat.zero_le _⟩
  obtain ⟨⟨t, halts⟩, low⟩ :=
    h.succeeds (S := S) start (Nat.lt_succ_self _) id none (fun _ => rfl) (.halted (h.within start))
  exact ⟨⟨_, (outputs x _ t).2 halts⟩, space x s low⟩

end RamSpace.Compile
