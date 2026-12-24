import Shared.Complexity.Machines.StackMachine

/-! Finite automata that work on stacks of bits, and the ways to join them. -/

noncomputable section

namespace Complexity.Timed

open Function

/-- The contents of the stacks. -/
abbrev Store (K : Type) : Type := K → List Bool

variable {K : Type}

/-- What a machine sees of its stacks. -/
def tops (s : Store K) (k : K) : Option Bool := (s k).head?

/-- One operation on each stack. -/
def applyOps (op : K → StackOp) (s : Store K) : Store K := fun k => (op k).apply (s k)

/-- In each step a flowchart looks at the tops of the stacks, changes the stacks, and goes to its next state or stops. -/
structure Flowchart (K : Type) where
  State : Type
  [finite : Finite State]
  start : State
  op : State → (K → Option Bool) → K → StackOp
  next : State → (K → Option Bool) → Option State

attribute [instance] Flowchart.finite

namespace Flowchart

/-- From the given state, the flowchart turns `s` into `s'` and stops, within `n` steps. -/
inductive RunsFrom (F : Flowchart K) : Option F.State → (s s' : Store K) → (n : ℕ) → Prop
  | done {s n} : RunsFrom F none s s n
  | step {q s s' n} : RunsFrom F (F.next q (tops s)) (applyOps (F.op q (tops s)) s) s' n → RunsFrom F (some q) s s' (n + 1)

/-- The flowchart turns `s` into `s'` within `n` steps. -/
abbrev Runs (F : Flowchart K) (s s' : Store K) (n : ℕ) : Prop := F.RunsFrom (some F.start) s s' n

variable {F G : Flowchart K} {s s' s'' : Store K} {m n : ℕ}

theorem RunsFrom.step_to {q : F.State} (q' : Option F.State) (hq : F.next q (tops s) = q')
    (hs : applyOps (F.op q (tops s)) s = s') (rest : F.RunsFrom q' s' s'' n) : F.RunsFrom (some q) s s'' (n + 1) :=
  .step (hq ▸ hs ▸ rest)

theorem RunsFrom.mono {q} (h : F.RunsFrom q s s' m) (le : m ≤ n) : F.RunsFrom q s s' n := by
  induction h generalizing n with
  | done => exact .done
  | step _ ih =>
    obtain _ | n := n
    · omega
    · exact .step (ih (by omega))

theorem RunsFrom.congr {q} (h : F.RunsFrom q s s' n) (eq : ∀ k, s' k = s'' k) : F.RunsFrom q s s'' n :=
  (funext eq : s' = s'') ▸ h

/-- A stack grows by at most one bit in a step. -/
theorem RunsFrom.length_le {q} (h : F.RunsFrom q s s' n) (k : K) : (s' k).length ≤ (s k).length + n := by
  induction h with
  | done => exact Nat.le_add_right ..
  | @step q s _ _ _ ih =>
    rw [applyOps] at ih
    generalize F.op q (tops s) k = o at ih
    cases o <;> simp only [StackOp.apply, List.length_tail, List.length_cons] at ih <;> omega

/-- `G` contains a copy of `F`, and goes on in the state `exit` where `F` would stop. -/
theorem RunsFrom.embed {q} (h : F.RunsFrom q s s' m) (G : Flowchart K) (φ : F.State → G.State) (exit : Option G.State)
    (op : ∀ q t, G.op (φ q) t = F.op q t) (next : ∀ q t, G.next (φ q) t = (F.next q t).elim exit (some ∘ φ))
    (rest : G.RunsFrom exit s' s'' n) : G.RunsFrom (q.elim exit (some ∘ φ)) s s'' (m + n) := by
  induction h with
  | done => exact rest.mono (Nat.le_add_left ..)
  | step _ ih => exact (RunsFrom.step_to _ (next ..) (by rw [op]) (ih rest)).mono (by omega)

/-! ## Sequences, branches and loops -/

/-- A single step. -/
def once (op : K → StackOp) : Flowchart K := { State := Unit, start := (), op := fun _ _ => op, next := fun _ _ => none }

theorem runs_once (op : K → StackOp) (s : Store K) : (once op).Runs s (applyOps op s) 1 := .step .done

/-- First `F`, then `G`. -/
def seq (F G : Flowchart K) : Flowchart K where
  State := F.State ⊕ G.State
  start := .inl F.start
  op := Sum.elim F.op G.op
  next := Sum.elim (fun q t => (F.next q t).elim (some (.inr G.start)) (some ∘ .inl))
    fun q t => (G.next q t).elim none (some ∘ .inr)

theorem runs_seq (hF : F.Runs s s' m) (hG : G.Runs s' s'' n) : (F.seq G).Runs s s'' (m + n) :=
  hF.embed (F.seq G) Sum.inl (some (Sum.inr G.start)) (fun _ _ => rfl) (fun _ _ => rfl) <|
    hG.embed (n := 0) (F.seq G) Sum.inr none (fun _ _ => rfl) (fun _ _ => rfl) .done

/-- Branching on the top of the stack `k`. -/
def peek (k : K) (F : Option Bool → Flowchart K) : Flowchart K where
  State := Option (Σ o, (F o).State)
  start := none
  op q t := q.elim (fun _ => .keep) fun q => (F q.1).op q.2 t
  next q t := q.elim (some (some ⟨t k, (F (t k)).start⟩)) fun q =>
    ((F q.1).next q.2 t).elim none fun r => some (some ⟨q.1, r⟩)

theorem runs_peek {k : K} {F : Option Bool → Flowchart K} (h : (F (tops s k)).Runs s s' n) : (peek k F).Runs s s' (n + 1) :=
  .step <| h.embed (n := 0) (peek k F) (fun q => some ⟨tops s k, q⟩) none (fun _ _ => rfl) (fun _ _ => rfl) .done

/-- Repeating `F` for as long as the stack `k` is not empty. -/
def loop (k : K) (F : Flowchart K) : Flowchart K where
  State := Option F.State
  start := none
  op q t := q.elim (fun _ => .keep) (F.op · t)
  next q t := q.elim ((t k).map fun _ => some F.start) fun q => (F.next q t).elim (some none) (some ∘ some)

theorem runs_exit {k : K} (empty : s k = []) : (loop k F).Runs s s 1 :=
  .step_to none (by simp only [loop, tops, empty]; rfl) rfl .done

theorem runs_again {k : K} {b l} (top : s k = b :: l) (body : F.Runs s s' m) (rest : (loop k F).Runs s' s'' n) :
    (loop k F).Runs s s'' (m + n + 1) :=
  .step_to (some (some F.start)) (by simp only [loop, tops, top]; rfl) rfl <|
    body.embed (loop k F) some (some none) (fun _ _ => rfl) (fun _ _ => rfl) rest

/-! ## Moving and emptying stacks -/

/-- Pouring the stack `a` onto the stack `b`. -/
@[reducible] def pour [DecidableEq K] (a b : K) : Flowchart K where
  State := Unit
  start := ()
  op _ t k := if k = b then (t a).elim .keep .push else if k = a then .pop else .keep
  next _ t := (t a).map fun _ => ()

theorem runs_pour [DecidableEq K] {a b : K} (ne : a ≠ b) (s : Store K) :
    (pour a b).Runs s (update (update s a []) b ((s a).reverse ++ s b)) ((s a).length + 1) := by
  induction h : s a generalizing s with
  | nil =>
    refine .step_to none (by simp [tops, h]) (funext fun k => ?_) .done
    simp only [applyOps, tops, update_apply]
    split_ifs <;> simp_all [StackOp.apply]
  | cons x l ih =>
    refine .step_to (some ()) (by simp [tops, h]) (funext fun k => ?_)
      ((ih (update (update s a l) b (x :: s b)) (by simp [ne])).congr fun k => ?_)
    · simp only [applyOps, tops, update_apply]
      split_ifs <;> simp_all [StackOp.apply]
    · simp only [update_self, update_apply]
      split_ifs <;> simp

open Classical in
/-- Emptying all the stacks that are marked. -/
@[reducible] def drain (marked : K → Bool) : Flowchart K where
  State := Unit
  start := ()
  op _ _ k := if marked k then .pop else .keep
  next _ t := if ∀ k, marked k → t k = none then none else some ()

theorem runs_drain {marked : K → Bool} (low : ∀ k, marked k → (s k).length ≤ n) :
    (drain marked).Runs s (fun k => if marked k then [] else s k) (n + 1) := by
  have finished {s : Store K} {n} (h : ∀ k, marked k → s k = []) :
      (drain marked).Runs s (fun k => if marked k then [] else s k) (n + 1) :=
    .step_to none (ite_eq_left fun k hk => by simp [tops, h k hk])
      (funext fun k => by by_cases hk : marked k <;> simp [applyOps, StackOp.apply, hk, h]) .done
  induction n generalizing s with
  | zero => exact finished fun k hk => by simpa using low k hk
  | succ n ih =>
    by_cases h : ∀ k, marked k → s k = []
    · exact finished h
    refine .step_to (some ()) (ite_eq_right (by simpa [tops] using h)) rfl ((ih fun k hk => ?_).congr fun k => ?_)
    · simpa [applyOps, StackOp.apply, hk] using low k hk
    · by_cases hk : marked k <;> simp [applyOps, StackOp.apply, hk]

end Flowchart

end Complexity.Timed
