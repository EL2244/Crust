import Shared.Complexity.Machines.StackMachine
import Shared.Complexity.PolyTime.Machine.Stacks

/-! A command on four stacks is carried out by a Turing machine, with time and space of the same order. -/

noncomputable section

namespace Complexity

namespace StackMachine

variable {Q K : Type} {S : StackMachine Q K} {x : List Bool} {c d d' : Config Q K} {m n h : ℕ}

/-- The machine passes from `c` to `d` in at most `n` steps. -/
def Reaches (S : StackMachine Q K) (x : List Bool) (c d : Config Q K) (n : ℕ) : Prop := ∃ k ≤ n, (S.step x)^[k] c = d

/-- The machine passes from `c` to `d`, and no stack is higher than `h` on the way. -/
def Stays (S : StackMachine Q K) (x : List Bool) (h : ℕ) (c d : Config Q K) : Prop :=
  ∃ k, (S.step x)^[k] c = d ∧ ∀ j ≤ k, ∀ i, (((S.step x)^[j] c).stack i).length ≤ h

theorem Reaches.one (e : S.step x c = d) : S.Reaches x c d 1 := ⟨1, le_rfl, e⟩

theorem Reaches.mono (r : S.Reaches x c d m) (le : m ≤ n) : S.Reaches x c d n :=
  let ⟨k, hk, e⟩ := r
  ⟨k, hk.trans le, e⟩

theorem Reaches.trans (r : S.Reaches x c d m) (r' : S.Reaches x d d' n) : S.Reaches x c d' (m + n) :=
  let ⟨j, hj, e⟩ := r
  let ⟨k, hk, e'⟩ := r'
  ⟨k + j, by omega, by rw [Function.iterate_add_apply, e, e']⟩

theorem length_stack_le (S : StackMachine Q K) (x : List Bool) (c : Config Q K) (j : ℕ) (i : K) :
    (((S.step x)^[j] c).stack i).length ≤ (c.stack i).length + j := by
  have op (o : StackOp) (l : List Bool) : (o.apply l).length ≤ l.length + 1 := by
    cases o <;> simp only [StackOp.apply, List.length_tail, List.length_cons] <;> omega
  have one (c : Config Q K) : ((S.step x c).stack i).length ≤ (c.stack i).length + 1 := by
    obtain ⟨_ | q, _, _, _⟩ := c
    exacts [Nat.le_succ _, op ..]
  induction j with
  | zero => exact le_rfl
  | succ j ih => rw [Function.iterate_succ_apply']; exact (one _).trans (Nat.succ_le_succ ih)

theorem Reaches.stays (r : S.Reaches x c d n) (small : ∀ i, (c.stack i).length + n ≤ h) : S.Stays x h c d :=
  let ⟨k, hk, e⟩ := r
  ⟨k, e, fun j hj i => (S.length_stack_le x c j i).trans (by have := small i; omega)⟩

theorem Stays.trans (r : S.Stays x h c d) (r' : S.Stays x h d d') : S.Stays x h c d' := by
  obtain ⟨j, e, low⟩ := r
  obtain ⟨k, e', low'⟩ := r'
  refine ⟨k + j, by rw [Function.iterate_add_apply, e, e'], fun u hu => ?_⟩
  rcases le_total u j with le | le
  · exact low u le
  · obtain ⟨v, rfl⟩ := Nat.exists_eq_add_of_le' le
    rw [Function.iterate_add_apply, e]
    exact low' v (by omega)

end StackMachine

namespace Stacks

open StackMachine

/-- A command takes one content of the stacks to another, and no stack is ever higher than `h`. -/
inductive RunIn (h : ℕ) : Cmd → St → St → Prop
  | of_run {c s s' n} : Run c s s' n → (∀ k, (s.get k).length + n ≤ h) → RunIn h c s s'
  | seq {c d s s' s''} : RunIn h c s s' → RunIn h d s' s'' → RunIn h (c ;; d) s s''
  | ite {k t f s s' l} (b : Bool) : (∀ k, (s.get k).length + 1 ≤ h) → s.get k = b :: l →
      RunIn h (bif b then t else f) (s.set k l) s' → RunIn h (.ite k t f) s s'
  | done {p k t f s s'} : RunIn h p s s' → (∀ k, (s'.get k).length + 1 ≤ h) → s'.get k = [] →
      RunIn h (.loop p k t f) s s'
  | again {p k t f s s₁ s₂ s₃ l} (b : Bool) : RunIn h p s s₁ → (∀ k, (s₁.get k).length + 1 ≤ h) → s₁.get k = b :: l →
      RunIn h (bif b then t else f) (s₁.set k l) s₂ → RunIn h (.loop p k t f) s₂ s₃ → RunIn h (.loop p k t f) s s₃

/-- The run of a command, which need not end, passes through the given content of the stacks. -/
inductive Visits : Cmd → St → St → Prop
  | here {c s} : Visits c s s
  | right {c d s s' s'' n} : Run c s s' n → Visits d s' s'' → Visits (c ;; d) s s''
  | again {p k t f s s₁ s₂ s₃ l m n} : Run p s s₁ m → s₁.get k = true :: l → Run t (s₁.set k l) s₂ n →
      Visits (.loop p k t f) s₂ s₃ → Visits (.loop p k t f) s s₃

variable {Z : Type}

/-- Do `o` to the stack `k` and go to the state `q`. -/
def doOp (k : Name) (o : StackOp) (q : Z) : Action Z Name := { next := some q, op := fun j => if j = k then o else .keep }

/-- The actions for a command, where `e` embeds its labels and `x` is the state in which to go on afterwards. -/
def Cmd.action : (c : Cmd) → (e : c.Lab → Z) → (x : Z) → c.Lab → (Name → Option Bool) → Action Z Name
  | skip, _, x, _, _ => doOp M .keep x
  | push k b, _, x, _, _ => doOp k (.push b) x
  | seq c d, e, _, .inl l, v => c.action (fun l => e (.inl l)) (e (.inr d.entry)) l v
  | seq _ d, e, x, .inr l, v => d.action (fun l => e (.inr l)) x l v
  | ite k t f, e, _, none, v => doOp k .pop (bif (v k).getD false then e (some (.inl t.entry)) else e (some (.inr f.entry)))
  | ite _ t _, e, x, some (.inl l), v => t.action (fun l => e (some (.inl l))) x l v
  | ite _ _ f, e, x, some (.inr l), v => f.action (fun l => e (some (.inr l))) x l v
  | loop _ k t f, e, x, none, v => doOp k .pop <| (v k).elim x fun b =>
      bif b then e (some (.inr (.inl t.entry))) else e (some (.inr (.inr f.entry)))
  | loop p .., e, _, some (.inl l), v => p.action (fun l => e (some (.inl l))) (e none) l v
  | loop p _ t _, e, _, some (.inr (.inl l)), v => t.action (fun l => e (some (.inr (.inl l)))) (e (some (.inl p.entry))) l v
  | loop p _ _ f, e, _, some (.inr (.inr l)), v => f.action (fun l => e (some (.inr (.inr l)))) (e (some (.inl p.entry))) l v

/-- The configuration between reading and printing. -/
def St.at (s : St) (q : Z) : Config Z Name := ⟨some q, 0, s.get, []⟩

theorem St.apply_op (s : St) (k : Name) (o : StackOp) :
    (fun j => (if j = k then o else StackOp.keep).apply (s.get j)) = (s.set k (o.apply (s.get k))).get := by
  funext j
  obtain ⟨_ | _, _ | _⟩ := k <;> obtain ⟨_ | _, _ | _⟩ := j <;> rfl

variable {S : StackMachine Z Name} {w : List Bool}

theorem reaches_doOp {q q' : Z} {s s' : St} {k : Name} {o : StackOp}
    (h : S.action q none (fun j => (s.get j).head?) = doOp k o q') (e : s.set k (o.apply (s.get k)) = s') :
    S.Reaches w (s.at q) (s'.at q') 1 :=
  .one <| by
    simp only [St.at, StackMachine.step, TuringMachine.inputCell, h, doOp, St.apply_op, e]
    simp [Move.offset]

theorem reaches_pop {q q' : Z} {s : St} {k : Name} {b : Bool} {l : List Bool} (top : s.get k = b :: l)
    (h : ∀ v : Name → Option Bool, v k = some b → S.action q none v = doOp k .pop q') :
    S.Reaches w (s.at q) ((s.set k l).at q') 1 :=
  reaches_doOp (h _ (by rw [top]; rfl)) (by rw [top]; rfl)

theorem reaches_empty {q q' : Z} {s : St} {k : Name} (top : s.get k = [])
    (h : ∀ v : Name → Option Bool, v k = none → S.action q none v = doOp k .pop q') :
    S.Reaches w (s.at q) (s.at q') 1 :=
  reaches_doOp (h _ (by rw [top]; rfl)) (by simpa [top, StackOp.apply] using s.set_get k)

/-- The machine contains the command. -/
def Contains (S : StackMachine Z Name) (c : Cmd) (e : c.Lab → Z) (x : Z) : Prop :=
  ∀ l v, S.action (e l) none v = c.action e x l v

theorem Run.reaches {c s s' n} (h : Run c s s' n) (e : c.Lab → Z) (x : Z) (hS : Contains S c e x) :
    S.Reaches w (s.at (e c.entry)) (s'.at x) n := by
  induction h generalizing x with
  | skip => exact reaches_doOp (hS _ _) rfl
  | push => exact reaches_doOp (hS _ _) rfl
  | seq _ _ ih ih' => exact (ih _ _ fun l => hS (.inl l)).trans (ih' _ _ fun l => hS (.inr l))
  | yes top _ ih =>
    rw [Nat.add_comm]
    exact (reaches_pop top fun v hv => (hS none v).trans (by simp only [Cmd.action, hv]; rfl)).trans
      (ih _ _ fun l => hS (some (.inl l)))
  | no top _ ih =>
    rw [Nat.add_comm]
    exact (reaches_pop top fun v hv => (hS none v).trans (by simp only [Cmd.action, hv]; rfl)).trans
      (ih _ _ fun l => hS (some (.inr l)))
  | done _ top ih =>
    exact (ih _ _ fun l => hS (some (.inl l))).trans
      (reaches_empty top fun v hv => (hS none v).trans (by simp only [Cmd.action, hv]; rfl))
  | again b _ top _ _ ih ih' ih'' =>
    cases b
    · exact (((ih _ _ fun l => hS (some (.inl l))).trans
        (reaches_pop top fun v hv => (hS none v).trans (by simp only [Cmd.action, hv]; rfl))).trans
        (ih' (fun l => e (some (.inr (.inr l)))) _ fun l => hS (some (.inr (.inr l))))).trans (ih'' e x hS)
    · exact (((ih _ _ fun l => hS (some (.inl l))).trans
        (reaches_pop top fun v hv => (hS none v).trans (by simp only [Cmd.action, hv]; rfl))).trans
        (ih' (fun l => e (some (.inr (.inl l)))) _ fun l => hS (some (.inr (.inl l))))).trans (ih'' e x hS)
  | mono _ le ih => exact (ih e x hS).mono le

theorem RunIn.stays {n c s s'} (h : RunIn n c s s') (e : c.Lab → Z) (x : Z) (hS : Contains S c e x) :
    S.Stays w n (s.at (e c.entry)) (s'.at x) := by
  induction h generalizing x with
  | of_run r small => exact (r.reaches e x hS).stays small
  | seq _ _ ih ih' => exact (ih _ _ fun l => hS (.inl l)).trans (ih' _ _ fun l => hS (.inr l))
  | ite b small top _ ih =>
    cases b
    · exact ((reaches_pop top fun v hv => (hS none v).trans (by simp only [Cmd.action, hv]; rfl)).stays small).trans
        (ih (fun l => e (some (.inr l))) _ fun l => hS (some (.inr l)))
    · exact ((reaches_pop top fun v hv => (hS none v).trans (by simp only [Cmd.action, hv]; rfl)).stays small).trans
        (ih (fun l => e (some (.inl l))) _ fun l => hS (some (.inl l)))
  | done _ small top ih =>
    exact (ih _ _ fun l => hS (some (.inl l))).trans
      ((reaches_empty top fun v hv => (hS none v).trans (by simp only [Cmd.action, hv]; rfl)).stays small)
  | again b _ small top _ _ ih ih' ih'' =>
    cases b
    · exact (((ih _ _ fun l => hS (some (.inl l))).trans
        ((reaches_pop top fun v hv => (hS none v).trans (by simp only [Cmd.action, hv]; rfl)).stays small)).trans
        (ih' (fun l => e (some (.inr (.inr l)))) _ fun l => hS (some (.inr (.inr l))))).trans (ih'' e x hS)
    · exact (((ih _ _ fun l => hS (some (.inl l))).trans
        ((reaches_pop top fun v hv => (hS none v).trans (by simp only [Cmd.action, hv]; rfl)).stays small)).trans
        (ih' (fun l => e (some (.inr (.inl l)))) _ fun l => hS (some (.inr (.inl l))))).trans (ih'' e x hS)

theorem Visits.reaches {c s s'} (h : Visits c s s') (e : c.Lab → Z) (x : Z) (hS : Contains S c e x) :
    ∃ q n, S.Reaches w (s.at (e c.entry)) (s'.at q) n := by
  induction h generalizing x with
  | here => exact ⟨_, 0, 0, le_rfl, rfl⟩
  | right r _ ih =>
    obtain ⟨q, n, rest⟩ := ih _ _ fun l => hS (.inr l)
    exact ⟨q, _, (r.reaches _ _ fun l => hS (.inl l)).trans rest⟩
  | again r top r' _ ih =>
    obtain ⟨q, n, rest⟩ := ih e x hS
    exact ⟨q, _, (((r.reaches _ _ fun l => hS (some (.inl l))).trans
      (reaches_pop top fun v hv => (hS none v).trans (by simp only [Cmd.action, hv]; rfl))).trans
      (r'.reaches (fun l => e (some (.inr (.inl l)))) _ fun l => hS (some (.inr (.inl l))))).trans rest⟩

/-! ## Reading the input and printing the output -/

/-- The machine walks to the end of its input, copies it to the stack `B` on the way back, runs the command, and prints
the stack `B`. -/
def Cmd.stackMachine (c : Cmd) : StackMachine (c.Lab ⊕ Option Bool) Name where
  start := .inr none
  action
    | .inl l, _, v => c.action .inl (.inr (some true)) l v
    | .inr none, some _, _ => { next := some (.inr none), inputMove := .right }
    | .inr none, none, _ => { next := some (.inr (some false)), inputMove := .left }
    | .inr (some false), some b, _ => { doOp B (.push b) (.inr (some false)) with inputMove := .left }
    | .inr (some false), none, _ => { next := some (.inl c.entry) }
    | .inr (some true), _, v =>
      { next := (v B).map fun _ => .inr (some true), op := fun j => if j = B then .pop else .keep, print := v B }

theorem Cmd.contains (c : Cmd) : Contains c.stackMachine c .inl (.inr (some true)) := fun _ _ => rfl

theorem Cmd.reaches_read (c : Cmd) (x : List Bool) : c.stackMachine.Reaches x ⟨some (.inr none), 1, fun _ => [], []⟩
    (St.at ⟨[], [], x, []⟩ (.inl c.entry)) (2 * x.length + 2) := by
  have seek (i) (hi : i ≤ x.length) : c.stackMachine.Reaches x ⟨some (.inr none), 1, fun _ => [], []⟩
      ⟨some (.inr none), i + 1, fun _ => [], []⟩ i := by
    induction i with
    | zero => exact ⟨0, le_rfl, rfl⟩
    | succ i ih =>
      refine (ih (by omega)).trans (.one ?_)
      simp only [StackMachine.step, TuringMachine.inputCell, List.getElem?_eq_getElem hi, stackMachine]
      exact congrArg (Config.mk _ · _ _) (by simp only [Move.offset]; omega)
  have turn : c.stackMachine.Reaches x ⟨some (.inr none), x.length + 1, fun _ => [], []⟩
      ⟨some (.inr (some false)), x.length, St.get ⟨[], [], x.drop x.length, []⟩, []⟩ 1 := .one <| by
    have empty : St.get ⟨[], [], [], []⟩ = fun _ => [] := funext fun | (false, false) | (false, true) | (true, false) | (true, true) => rfl
    simp only [StackMachine.step, TuringMachine.inputCell, List.getElem?_eq_none le_rfl, stackMachine, List.drop_length, empty]
    exact congrArg (Config.mk _ · _ _) (by simp only [Move.offset]; omega)
  have copy (i) (hi : i ≤ x.length) : c.stackMachine.Reaches x ⟨some (.inr (some false)), i, St.get ⟨[], [], x.drop i, []⟩, []⟩
      (St.at ⟨[], [], x, []⟩ (.inl c.entry)) (i + 1) := by
    induction i with
    | zero => exact .one (by simp [StackMachine.step, TuringMachine.inputCell, stackMachine, St.at, Move.offset, StackOp.apply])
    | succ i ih =>
      refine ((Reaches.one ?_).trans (ih (by omega))).mono (by omega)
      simp only [StackMachine.step, TuringMachine.inputCell, List.getElem?_eq_getElem hi, stackMachine, doOp, St.apply_op,
        List.drop_eq_getElem_cons hi]
      exact congrArg (Config.mk _ · _ _) (by simp only [Move.offset]; omega)
  exact (((seek _ le_rfl).trans turn).trans (copy _ le_rfl)).mono (by omega)

theorem Cmd.reaches_print (c : Cmd) (x y o : List Bool) :
    c.stackMachine.Reaches x ⟨some (.inr (some true)), 0, St.get ⟨[], [], y, []⟩, o⟩
      ⟨none, 0, St.get ⟨[], [], [], []⟩, o ++ y⟩ (y.length + 1) := by
  induction y generalizing o with
  | nil => exact .one (by simp only [StackMachine.step, stackMachine, St.apply_op]; simp [Move.offset, St.get, St.set, StackOp.apply])
  | cons b y ih =>
    rw [List.append_cons]
    refine ((Reaches.one ?_).trans (ih _)).mono (by simp only [List.length_cons]; omega)
    simp only [StackMachine.step, stackMachine, St.apply_op]
    simp [Move.offset, St.get, St.set, StackOp.apply]

/-- The Turing machine `T` carries out the command `c`, with the input and the output on the stack `B`. -/
structure Cmd.RunBy (c : Cmd) (T : TuringMachine) : Prop where
  time : ∀ {x y n}, Run c ⟨[], [], x, []⟩ ⟨[], [], y, []⟩ n → T.Outputs x y (2 * (2 * x.length + 2 + n + (y.length + 1)))
  space : ∀ {x y h}, RunIn h c ⟨[], [], x, []⟩ ⟨[], [], y, []⟩ → 2 * x.length + 2 ≤ h → 2 * y.length + 1 ≤ h →
    (∃ t, T.Outputs x y t) ∧ T.UsesSpace x h
  visits : ∀ {x y t s}, Visits c ⟨[], [], x, []⟩ s → T.Outputs x y t → s.m.length ≤ t

theorem Cmd.exists_runBy (c : Cmd) : ∃ T, c.RunBy T := by
  have := c.fintypeLab
  obtain ⟨T, out, space⟩ := c.stackMachine.exists_machine
  refine ⟨T, fun {x y n} r => ?_, fun {x y h} r hx hy => ?_, fun {x y t s} v o => ?_⟩
  · obtain ⟨k, hk, (e : c.stackMachine.run x k = _)⟩ :=
      ((c.reaches_read x).trans (r.reaches _ _ c.contains)).trans (c.reaches_print x y [])
    exact ((out x y k).2 (by rw [e]; exact ⟨rfl, rfl⟩)).mono (by omega)
  · obtain ⟨k, (e : c.stackMachine.run x k = _), low⟩ :=
      (((c.reaches_read x).stays (h := h) fun _ => by simpa using hx).trans (r.stays _ _ c.contains)).trans
        ((c.reaches_print x y []).stays (by rintro ⟨_ | _, _ | _⟩ <;> simp only [St.get, List.length_nil] <;> omega))
    refine ⟨⟨_, (out x y k).2 (by rw [e]; exact ⟨rfl, rfl⟩)⟩, space x h fun t i => ?_⟩
    rcases le_total t k with le | le
    · exact low t le i
    · obtain ⟨v, rfl⟩ := Nat.exists_eq_add_of_le' le
      rw [StackMachine.run, Function.iterate_add_apply, ← StackMachine.run, Function.iterate_fixed (by rw [e]; rfl)]
      exact low k le_rfl i
  · obtain ⟨q, n, r⟩ := v.reaches (w := x) _ _ c.contains
    obtain ⟨k, _, (e : c.stackMachine.run x k = _)⟩ := (c.reaches_read x).trans r
    rcases le_total k t with le | le
    · have := c.stackMachine.length_stack_le x ⟨some c.stackMachine.start, 1, fun _ => [], []⟩ k M
      rw [← StackMachine.run, e] at this
      exact this.trans (by simpa using le)
    · obtain ⟨v, rfl⟩ := Nat.exists_eq_add_of_le' le
      have halted := ((out x y t).1 (o.mono (by omega))).1
      have fixed : c.stackMachine.step x (c.stackMachine.run x t) = c.stackMachine.run x t := by
        generalize c.stackMachine.run x t = d at halted
        obtain ⟨_, _, _, _⟩ := d
        cases halted
        rfl
      rw [StackMachine.run, Function.iterate_add_apply, ← StackMachine.run, Function.iterate_fixed fixed] at e
      exact nomatch halted.symm.trans (congrArg Config.state e)

end Stacks

end Complexity
