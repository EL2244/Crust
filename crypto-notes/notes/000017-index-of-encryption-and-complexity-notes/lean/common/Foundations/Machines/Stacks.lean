import Foundations.Machines.TM2

/-! A structured command language acting on four bit stacks, with a step-by-step translation into a
Turing machine. -/

noncomputable section

namespace Crypto.Complexity.Stacks

open Turing TM2

/-- Names for the four stacks. -/
abbrev Name : Type := Bool × Bool
/-- The name of the main stack. -/
abbrev M : Name := (false, false)
/-- The name of the first auxiliary stack. -/
abbrev A : Name := (false, true)
/-- The name of the second auxiliary stack; input and output are also kept on it. -/
abbrev B : Name := (true, false)
/-- The name of the stack used as a counter. -/
abbrev C : Name := (true, true)

/-- What the four stacks hold. -/
structure St : Type where
  (m a b c : List Bool)

/-- What the named stack holds. -/
def St.get (s : St) : Name → List Bool
  | (false, false) => s.m
  | (false, true) => s.a
  | (true, false) => s.b
  | (true, true) => s.c

/-- Replace the contents of the named stack. -/
def St.set (s : St) : Name → List Bool → St
  | (false, false), l => { s with m := l }
  | (false, true), l => { s with a := l }
  | (true, false), l => { s with b := l }
  | (true, true), l => { s with c := l }

theorem St.update_get (s : St) (k : Name) (l : List Bool) :
    Function.update (β := fun _ => List Bool) s.get k l = (s.set k l).get := by
  funext j
  obtain ⟨_ | _, _ | _⟩ := k <;> obtain ⟨_ | _, _ | _⟩ := j <;> simp [Function.update, St.get, St.set]

/-- The commands. `ite k t f` pops a bit from `k`, then executes `t` if the bit is true and `f` otherwise.
`loop p k t f` first executes `p`; if `k` is then empty it ends, and otherwise it pops a bit from `k`,
executes `t` or `f`, and repeats from the beginning. -/
inductive Cmd : Type
  | skip
  | push (k : Name) (b : Bool)
  | seq (c d : Cmd)
  | ite (k : Name) (t f : Cmd)
  | loop (p : Cmd) (k : Name) (t f : Cmd)

@[inherit_doc] scoped infixr:60 " ;; " => Cmd.seq

/-- A command takes one content of the stacks to another within a given number of steps. -/
inductive Run : Cmd → St → St → ℕ → Prop
  | skip {s} : Run .skip s s 1
  | push {k b s} : Run (.push k b) s (s.set k (b :: s.get k)) 1
  | seq {c d s s' s'' m n} : Run c s s' m → Run d s' s'' n → Run (c ;; d) s s'' (m + n)
  | yes {k t f s s' l n} : s.get k = true :: l → Run t (s.set k l) s' n → Run (.ite k t f) s s' (n + 1)
  | no {k t f s s' l n} : s.get k = false :: l → Run f (s.set k l) s' n → Run (.ite k t f) s s' (n + 1)
  | done {p k t f s s' n} : Run p s s' n → s'.get k = [] → Run (.loop p k t f) s s' (n + 1)
  | again {p k t f s s₁ s₂ s₃ l m n r} (b : Bool) : Run p s s₁ m → s₁.get k = b :: l →
      Run (bif b then t else f) (s₁.set k l) s₂ n → Run (.loop p k t f) s₂ s₃ r →
      Run (.loop p k t f) s s₃ (m + 1 + n + r)
  | mono {c s s' m n} : Run c s s' m → m ≤ n → Run c s s' n

/-- The labels used by the machine that implements a command. -/
def Cmd.Lab : Cmd → Type
  | skip | push .. => Unit
  | seq c d => c.Lab ⊕ d.Lab
  | ite _ t f => Option (t.Lab ⊕ f.Lab)
  | loop p _ t f => Option (p.Lab ⊕ t.Lab ⊕ f.Lab)

/-- The set of labels of a command is finite. -/
@[reducible] def Cmd.fintypeLab : (c : Cmd) → Fintype c.Lab
  | skip | push .. => inferInstanceAs (Fintype Unit)
  | seq c d => have := c.fintypeLab; have := d.fintypeLab; inferInstanceAs (Fintype (c.Lab ⊕ d.Lab))
  | ite _ t f => have := t.fintypeLab; have := f.fintypeLab; inferInstanceAs (Fintype (Option (t.Lab ⊕ f.Lab)))
  | loop p _ t f => have := p.fintypeLab; have := t.fintypeLab; have := f.fintypeLab
    inferInstanceAs (Fintype (Option (p.Lab ⊕ t.Lab ⊕ f.Lab)))

/-- The label at which a command starts. -/
def Cmd.entry : (c : Cmd) → c.Lab
  | skip | push .. => ()
  | seq c _ => .inl c.entry
  | ite .. => none
  | loop p .. => some (.inl p.entry)

variable {Λ : Type}

/-- The statements of these machines, whose state records the most recently popped bit. -/
abbrev Q (Λ : Type) : Type := Stmt (fun _ : Name => Bool) Λ (Option Bool)

/-- Reset the state, then go to the given label, or halt if there is none. -/
def jump : Option Λ → Q Λ
  | none => .load (fun _ => none) .halt
  | some l => .load (fun _ => none) (.goto fun _ => l)

theorem stepAux_jump (o : Option Λ) (v S) : stepAux (jump o) v S = ⟨o, none, S⟩ := by cases o <;> rfl

/-- The statements implementing a command, where `e` embeds its labels and `x` is where execution continues
afterwards. -/
def Cmd.code : (c : Cmd) → (e : c.Lab → Λ) → (x : Option Λ) → c.Lab → Q Λ
  | skip, _, x, _ => jump x
  | push k b, _, x, _ => .push k (fun _ => b) (jump x)
  | seq c d, e, _, .inl l => c.code (fun l => e (.inl l)) (some (e (.inr d.entry))) l
  | seq _ d, e, x, .inr l => d.code (fun l => e (.inr l)) x l
  | ite k t f, e, _, none => .pop k (fun _ o => o) (.branch (·.getD false) (jump (some (e (some (.inl t.entry)))))
      (jump (some (e (some (.inr f.entry))))))
  | ite _ t _, e, x, some (.inl l) => t.code (fun l => e (some (.inl l))) x l
  | ite _ _ f, e, x, some (.inr l) => f.code (fun l => e (some (.inr l))) x l
  | loop _ k t f, e, x, none => .pop k (fun _ o => o) (.branch (·.isSome)
      (.branch (·.getD false) (jump (some (e (some (.inr (.inl t.entry))))))
        (jump (some (e (some (.inr (.inr f.entry))))))) (jump x))
  | loop p .., e, _, some (.inl l) => p.code (fun l => e (some (.inl l))) (some (e none)) l
  | loop p _ t _, e, _, some (.inr (.inl l)) =>
      t.code (fun l => e (some (.inr (.inl l)))) (some (e (some (.inl p.entry)))) l
  | loop p _ _ f, e, _, some (.inr (.inr l)) =>
      f.code (fun l => e (some (.inr (.inr l)))) (some (e (some (.inl p.entry)))) l

/-- In at most `n` steps, the machine `P` passes from the first configuration to the second. -/
def Reach (P : Λ → Q Λ) (l : Option Λ) (s : St) (l' : Option Λ) (s' : St) (n : ℕ) : Prop :=
  ∃ k, k ≤ n ∧ (flip bind (step P))^[k] (some ⟨l, none, s.get⟩) = some ⟨l', none, s'.get⟩

variable {P : Λ → Q Λ}

theorem iterate_add' {α : Type} (f : α → α) (m n : ℕ) (a : α) : f^[m + n] a = f^[n] (f^[m] a) := by
  induction m generalizing a with
  | zero => rw [Nat.zero_add]; rfl
  | succ m ih => rw [Nat.succ_add]; exact ih (f a)

theorem Reach.trans {l₁ l₂ l₃ s₁ s₂ s₃ m n} (h : Reach P l₁ s₁ l₂ s₂ m) (h' : Reach P l₂ s₂ l₃ s₃ n) :
    Reach P l₁ s₁ l₃ s₃ (m + n) :=
  let ⟨j, hj, e⟩ := h
  let ⟨k, hk, e'⟩ := h'
  ⟨j + k, Nat.add_le_add hj hk, by rw [iterate_add', e, e']⟩

theorem Reach.one {l l' s s'} {q : Q Λ} (h : P l = q) (e : stepAux q none s.get = ⟨l', none, s'.get⟩) :
    Reach P (some l) s l' s' 1 :=
  ⟨1, Nat.le_refl _, congrArg some (h ▸ e)⟩

theorem St.set_get (s : St) (k : Name) : s.set k (s.get k) = s := by obtain ⟨_ | _, _ | _⟩ := k <;> rfl

theorem Run.reach {c s s' n} (h : Run c s s' n) (e : c.Lab → Λ) (x : Option Λ) (hP : ∀ l, P (e l) = c.code e x l) :
    Reach P (some (e c.entry)) s x s' n := by
  induction h generalizing x with
  | skip => exact .one (hP _) (stepAux_jump ..)
  | push => exact .one (hP _) ((stepAux_jump ..).trans (by rw [St.update_get]))
  | seq _ _ ih ih' => exact (ih _ _ fun l => hP (.inl l)).trans (ih' _ _ fun l => hP (.inr l))
  | yes top _ ih =>
    rw [Nat.add_comm]
    refine (Reach.one (hP none) ?_).trans (ih _ _ fun l => hP (some (.inl l)))
    simp only [Cmd.code, stepAux, top, St.update_get, stepAux_jump]
    rfl
  | no top _ ih =>
    rw [Nat.add_comm]
    refine (Reach.one (hP none) ?_).trans (ih _ _ fun l => hP (some (.inr l)))
    simp only [Cmd.code, stepAux, top, St.update_get, stepAux_jump]
    rfl
  | @done p k t f s s' n _ top ih =>
    refine (ih _ _ fun l => hP (some (.inl l))).trans (Reach.one (hP none) ?_)
    have : s'.set k [] = s' := top ▸ s'.set_get k
    simp only [Cmd.code, stepAux, top, St.update_get, stepAux_jump, List.tail_nil, this]
    rfl
  | again b _ top _ _ ih ih' ih'' =>
    cases b
    · refine (((ih _ _ fun l => hP (some (.inl l))).trans (Reach.one (hP none) ?_)).trans
        (ih' (fun l => e (some (.inr (.inr l)))) _ fun l => hP (some (.inr (.inr l))))).trans (ih'' e x hP)
      simp only [Cmd.code, stepAux, top, St.update_get, stepAux_jump]
      rfl
    · refine (((ih _ _ fun l => hP (some (.inl l))).trans (Reach.one (hP none) ?_)).trans
        (ih' (fun l => e (some (.inr (.inl l)))) _ fun l => hP (some (.inr (.inl l))))).trans (ih'' e x hP)
      simp only [Cmd.code, stepAux, top, St.update_get, stepAux_jump]
      rfl
  | mono _ le ih =>
    obtain ⟨k, hk, h⟩ := ih e x hP
    exact ⟨k, Nat.le_trans hk le, h⟩

/-- The Turing machine implementing a command, with `B` as both input stack and output stack. -/
def Cmd.machine (c : Cmd) : TM2ComputableAux Bool Bool where
  tm := { K := Name, k₀ := B, k₁ := B, Γ := fun _ => Bool, Λ := c.Lab, main := c.entry, ΛFin := c.fintypeLab
          σ := Option Bool, initialState := none, m := c.code id none }
  inputAlphabet := Equiv.refl _
  outputAlphabet := Equiv.refl _

theorem Run.outputsInTime {c : Cmd} {x y : List Bool} {n : ℕ} (h : Run c ⟨[], [], x, []⟩ ⟨[], [], y, []⟩ n) :
    Nonempty (TM2OutputsInTime c.machine.tm (x.map c.machine.inputAlphabet.symm)
      (some (y.map c.machine.outputAlphabet.symm)) n) := by
  obtain ⟨k, hk, run⟩ := h.reach (P := c.code id none) id none fun _ => rfl
  have first : initList c.machine.tm (x.map c.machine.inputAlphabet.symm) =
      ⟨some c.entry, none, St.get ⟨[], [], x, []⟩⟩ := by
    refine congrArg (Cfg.mk _ _) (funext fun k => ?_)
    obtain ⟨_ | _, _ | _⟩ := k
    · exact dite_eq_right nofun
    · exact dite_eq_right nofun
    · exact (dite_eq_left rfl).trans (List.map_id x)
    · exact dite_eq_right nofun
  have last : haltList c.machine.tm (y.map c.machine.outputAlphabet.symm) =
      ⟨none, none, St.get ⟨[], [], y, []⟩⟩ := by
    refine congrArg (Cfg.mk _ _) (funext fun k => ?_)
    obtain ⟨_ | _, _ | _⟩ := k
    · exact dite_eq_right nofun
    · exact dite_eq_right nofun
    · exact (dite_eq_left rfl).trans (List.map_id y)
    · exact dite_eq_right nofun
  exact ⟨⟨k, by rw [first, Option.map_some, last]; exact run⟩, hk⟩

end Crypto.Complexity.Stacks
