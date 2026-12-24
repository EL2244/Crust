import Shared.Complexity.Timed.Subroutine
import Shared.Complexity.Timed.Defs

/-! Structured programs on stacks of bits, which may call any Turing machine. A flowchart carries out a program with only
a constant factor of delay. -/

noncomputable section

namespace Complexity.Timed

open Function

/-- A program on the stacks `K`. -/
inductive Prog (K : Type) : Type 1
  | skip
  | op (k : K) (o : StackOp)
  | seq (p q : Prog K)
  /-- Branch on the top of a stack. -/
  | peek (k : K) (branch : Option Bool → Prog K)
  /-- Repeat for as long as a stack is not empty. -/
  | loop (k : K) (body : Prog K)
  /-- Run a machine on the stack `src`, and put its output on top of (`keep`) or in place of the stack `dst`. -/
  | call {α : Type} {i o : α → List Bool} {T : α → ℕ} (machine : InTime i o T) (src dst : K) (keep : Bool)

@[inherit_doc] scoped infixr:30 " ;; " => Prog.seq

variable {K α : Type} [DecidableEq K] {i o : α → List Bool} {T : α → ℕ}

/-- The program turns `s` into `s'` in time `n`. -/
inductive Run : Prog K → (s s' : Store K) → (n : ℕ) → Prop
  | skip {s} : Run .skip s s 1
  | op {k o s} : Run (.op k o) s (update s k (o.apply (s k))) 1
  | seq {p q s s' s'' m n} : Run p s s' m → Run q s' s'' n → Run (p ;; q) s s'' (m + n)
  | peek {k branch s s' n} : Run (branch (s k).head?) s s' n → Run (.peek k branch) s s' (n + 1)
  | exit {k body s} : s k = [] → Run (.loop k body) s s 1
  | again {k body s s' s'' b l m n} :
    s k = b :: l → Run body s s' m → Run (.loop k body) s' s'' n → Run (.loop k body) s s'' (m + n + 1)
  | call {α : Type} {i o : α → List Bool} {T : α → ℕ} {machine : InTime i o T} {src dst keep s} (a : α) : s src = i a →
    Run (.call machine src dst keep) s (update s dst (o a ++ if keep then s dst else []))
      (T a + (if keep then 0 else (s dst).length) + 1)

namespace Prog

abbrev push (k : K) (b : Bool) : Prog K := .op k (.push b)
abbrev pop (k : K) : Prog K := .op k .pop
abbrev prepend (machine : InTime i o T) (src dst : K) : Prog K := .call machine src dst true
abbrev assign (machine : InTime i o T) (src dst : K) : Prog K := .call machine src dst false

/-- The flowchart of a program. -/
def compile (m : ℕ) : Prog K → Flowchart (K ⊕ Scratch m)
  | skip => .once fun _ => .keep
  | op k o => .once fun j => if j = .inl k then o else .keep
  | seq p q => (p.compile m).seq (q.compile m)
  | peek k branch => .peek (.inl k) fun o => (branch o).compile m
  | loop k body => .loop (.inl k) (body.compile m)
  | call machine src dst keep => subroutine machine.choose m src dst keep

/-- A bound both on the number of tapes of the machines that are called and on the factor of delay. -/
def overhead : Prog K → ℕ
  | skip | op _ _ => 1
  | seq p q => p.overhead + q.overhead
  | peek _ branch => (branch none).overhead + (branch (some false)).overhead + (branch (some true)).overhead + 1
  | loop _ body => body.overhead + 1
  | call machine _ _ _ => machine.choose.tapes + 4 * machine.choose_spec.choose + 3

end Prog

variable {p q body : Prog K} {branch : Option Bool → Prog K} {s s' : Store K} {k src dst : K} {m n t : ℕ}

theorem Run.compile (h : Run p s s' n) (le : p.overhead ≤ m) :
    (p.compile m).Runs (withScratch m s) (withScratch m s') (m * n) := by
  induction h with
  | skip => exact (Flowchart.runs_once _ _).mono (by simpa [Prog.overhead] using le)
  | @op k o s =>
    refine ((Flowchart.runs_once _ _).mono (by simpa [Prog.overhead] using le)).congr ?_
    rintro (j | j)
    · by_cases hj : j = k <;> simp [applyOps, withScratch, hj, StackOp.apply.eq_1]
    · simp [applyOps, withScratch, StackOp.apply]
  | seq _ _ ih ih' =>
    rw [Prog.overhead] at le
    exact (Flowchart.runs_seq (ih (by omega)) (ih' (by omega))).mono (Nat.mul_add ..).ge
  | @peek k branch s _ _ _ ih =>
    rw [Prog.overhead] at le
    have each (o) : (branch o).overhead ≤ m := by rcases o with _ | _ | _ <;> omega
    exact (Flowchart.runs_peek (k := .inl k) (F := fun o => (branch o).compile m) (s := withScratch m s)
      (ih (each _))).mono (by rw [Nat.mul_succ]; omega)
  | @exit k _ s empty =>
    rw [Prog.overhead] at le
    exact (Flowchart.runs_exit (k := .inl k) (s := withScratch m s) empty).mono (by omega)
  | @again k _ s _ _ _ _ _ _ top _ _ ih ih' =>
    have rest := ih' le
    rw [Prog.overhead] at le
    exact (Flowchart.runs_again (k := .inl k) (s := withScratch m s) top (ih (by omega)) rest).mono
      (by simp only [Nat.mul_add]; omega)
  | @call _ _ _ T machine src dst keep s a input =>
    rw [Prog.overhead] at le
    refine (runs_subroutine (by omega) (input ▸ machine.choose_spec.choose_spec a) dst keep).mono ?_
    generalize machine.choose_spec.choose = c at le ⊢
    generalize (if keep then 0 else (s dst).length) = old
    have h₁ : 4 * (c * T a) ≤ m * T a := Nat.mul_assoc .. ▸ Nat.mul_le_mul_right _ (by omega)
    have h₂ : old ≤ m * old := Nat.le_mul_of_pos_left _ (by omega)
    simp only [Nat.mul_add]
    omega

/-! ## Reasoning about programs -/

/-- Started on the stacks `s` at time `t`, the program ends with stacks and at a time that satisfy `Q`. -/
def Ends (p : Prog K) (s : Store K) (t : ℕ) (Q : Store K → ℕ → Prop) : Prop := ∃ s' n, Run p s s' n ∧ Q s' (t + n)

namespace Ends

variable {Q Q' : Store K → ℕ → Prop}

theorem mono (h : Ends p s t Q) (imp : ∀ s t, Q s t → Q' s t) : Ends p s t Q' :=
  let ⟨s', n, run, post⟩ := h
  ⟨s', n, run, imp _ _ post⟩

theorem skip (h : Q s (t + 1)) : Ends .skip s t Q := ⟨_, _, .skip, h⟩

theorem op {o : StackOp} (h : Q (update s k (o.apply (s k))) (t + 1)) : Ends (.op k o) s t Q := ⟨_, _, .op, h⟩

theorem push {b : Bool} (h : Q (update s k (b :: s k)) (t + 1)) : Ends (.push k b) s t Q := op h

theorem pop (h : Q (update s k (s k).tail) (t + 1)) : Ends (.pop k) s t Q := op h

theorem seq (h : Ends p s t fun s' t' => Ends q s' t' Q) : Ends (p ;; q) s t Q :=
  let ⟨_, m, first, _, n, second, post⟩ := h
  ⟨_, _, first.seq second, Nat.add_assoc t m n ▸ post⟩

theorem peek (h : Ends (branch (s k).head?) s (t + 1) Q) : Ends (.peek k branch) s t Q :=
  let ⟨_, n, run, post⟩ := h
  ⟨_, _, run.peek, (by omega : t + 1 + n = t + (n + 1)) ▸ post⟩

theorem exit (empty : s k = []) (h : Q s (t + 1)) : Ends (.loop k body) s t Q := ⟨_, _, .exit empty, h⟩

theorem again (ne : s k ≠ []) (h : Ends body s (t + 1) fun s' t' => Ends (.loop k body) s' t' Q) :
    Ends (.loop k body) s t Q :=
  let ⟨_, _, top⟩ := List.exists_cons_of_ne_nil ne
  let ⟨_, m, first, _, n, rest, post⟩ := h
  ⟨_, _, .again top first rest, (by omega : t + 1 + m + n = t + (m + n + 1)) ▸ post⟩

theorem prepend {machine : InTime i o T} (a : α) (input : s src = i a)
    (h : Q (update s dst (o a ++ s dst)) (t + (T a + 1))) : Ends (.prepend machine src dst) s t Q :=
  ⟨_, _, .call a input, h⟩

theorem assign {machine : InTime i o T} (a : α) (input : s src = i a)
    (h : Q (update s dst (o a)) (t + (T a + (s dst).length + 1))) : Ends (.assign machine src dst) s t Q :=
  ⟨_, _, .call a input, by simpa using h⟩

end Ends

/-- Pop the bits of the stack `k` one by one, and run `body` on each. -/
def Prog.forEach (k : K) (body : Bool → Prog K) : Prog K := .loop k (.peek k fun top => .pop k ;; body (top.getD false))

theorem Ends.forEach_cons {body : Bool → Prog K} {Q b l} (top : s k = b :: l)
    (h : Ends (body b) (update s k l) (t + 3) fun s' t' => Ends (.forEach k body) s' t' Q) : Ends (.forEach k body) s t Q :=
  .again (by simp [top]) <| .peek <| .seq <| .pop <| by rw [top]; exact h

end Complexity.Timed
