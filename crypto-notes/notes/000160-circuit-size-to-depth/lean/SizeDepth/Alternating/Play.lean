import SizeDepth.Alternating.Stacks

/-! Programs for the referee of a game. An alternating Turing machine carries them out with a constant factor of delay. -/

noncomputable section

namespace SizeDepth

open Complexity Timed

/-- A piece of a referee's program, with stacks `K` and labels `L`. A whole program has one such piece for each label. -/
inductive Play (K L : Type) : Type 1
  | halt (accept : Bool)
  | goto (l : L)
  /-- Do a deterministic computation. -/
  | run (p : Prog K) (rest : Play K L)
  /-- Branch on the top of a stack. -/
  | peek (k : K) (branch : Option Bool → Play K L)
  /-- Let one of the players choose a bit. -/
  | choose (universal : Bool) (branch : Bool → Play K L)

namespace Play

variable {K L : Type} (code : L → Play K L)

/-- Every instruction is a deterministic computation (`work`), followed by one state of some `kind` from which the machine
goes to the `next` instruction. -/
def work : Play K L → Prog K
  | run p _ => p
  | _ => .skip

@[inherit_doc work]
def kind : Play K L → StateKind
  | halt accept => cond accept .accepting .rejecting
  | choose universal _ => cond universal .universal .existential
  | _ => .existential

@[inherit_doc work]
def next (top : K → Option Bool) (choice : Bool) : Play K L → Play K L
  | halt accept => halt accept
  | goto l => code l
  | run _ rest => rest
  | peek k branch => branch (top k)
  | choose _ branch => branch choice

/-- The instructions of a piece. -/
def parts : Play K L → List (Play K L)
  | halt accept => [halt accept]
  | goto l => [goto l]
  | run p rest => run p rest :: rest.parts
  | peek k f => peek k f :: ((f none).parts ++ (f (some false)).parts ++ (f (some true)).parts)
  | choose u f => choose u f :: ((f false).parts ++ (f true).parts)

theorem self_mem_parts (p : Play K L) : p ∈ p.parts := by cases p <;> simp [parts]

theorem next_mem_parts {p q : Play K L} (h : p ∈ q.parts) (top : K → Option Bool) (b : Bool) :
    p.next code top b ∈ q.parts ∨ ∃ l, p.next code top b = code l := by
  induction q with simp only [parts, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at h ⊢
  | halt | goto => simp [h, next]
  | run _ _ ih =>
    rcases h with rfl | h
    · simp [next, self_mem_parts]
    · exact (ih h).imp_left .inr
  | peek k _ ih =>
    rcases h with rfl | (h | h) | h
    · rw [next]; rcases top k with _ | _ | _ <;> simp [self_mem_parts]
    all_goals exact (ih _ h).imp_left fun h => by simp [h]
  | choose _ _ ih =>
    rcases h with rfl | h | h
    · cases b <;> simp [next, self_mem_parts]
    all_goals exact (ih _ h).imp_left fun h => by simp [h]

/-- The instructions of a whole program. -/
abbrev Instruction : Type 1 := {p : Play K L // ∃ l, p ∈ (code l).parts}

instance [Finite L] : Finite (Instruction code) :=
  ((Set.finite_iUnion fun l => (code l).parts.finite_toSet).subset fun _ => Set.mem_iUnion.2).to_subtype

variable {code} in
theorem Instruction.next_mem (p : Instruction code) (top : K → Option Bool) (b : Bool) :
    ∃ l, p.1.next code top b ∈ (code l).parts :=
  let ⟨l, h⟩ := p.2
  (next_mem_parts code h top b).elim (⟨l, ·⟩) fun ⟨l', eq⟩ => ⟨l', eq ▸ self_mem_parts _⟩

variable [DecidableEq K]

/-- Started on the stacks `s` at time `t`, all paths halt by the `deadline`, and the first player wins if and only if `P`. -/
inductive Decides (deadline : ℕ) : Play K L → (s : Store K) → (t : ℕ) → (P : Prop) → Prop
  | halt {accept : Bool} {s t P} : t ≤ deadline → (accept ↔ P) → Decides deadline (halt accept) s t P
  | step {p s s' t n P} {P' : Bool → Prop} : Run p.work s s' n →
    (∀ b, Decides deadline (p.next code (tops s') b) s' (t + 1 + n) (P' b)) → (p.kind.verdict P' ↔ P) →
    Decides deadline p s t P

namespace Decides

variable {code} {D t : ℕ} {s : Store K} {P : Prop}

theorem goto {l : L} (h : Decides code D (code l) s (t + 2) P) : Decides code D (goto l) s t P :=
  .step .skip (fun _ => h) (by simp [kind, StateKind.verdict])

theorem run {p rest} (h : Ends p s (t + 1) fun s' t' => Decides code D rest s' t' P) : Decides code D (run p rest) s t P :=
  let ⟨_, _, first, rest⟩ := h
  .step first (fun _ => rest) (by simp [kind, StateKind.verdict])

theorem peek {k branch} (h : Decides code D (branch (s k).head?) s (t + 2) P) : Decides code D (peek k branch) s t P :=
  .step .skip (fun _ => h) (by simp [kind, StateKind.verdict])

theorem choose {universal : Bool} {branch} {P' : Bool → Prop} (h : ∀ b, Decides code D (branch b) s (t + 2) (P' b))
    (iff : (if universal then ∀ b, P' b else ∃ b, P' b) ↔ P) : Decides code D (choose universal branch) s t P :=
  .step .skip h (by cases universal <;> exact iff)

end Decides

/-! ## Branching on a computed value -/

section
variable {α J : Type} [DecidableEq J] {i : α → List Bool} {f : α → J} {T : α → ℕ}

/-- Branch on a value `f` of the content of the stack `k`, by testing the candidates in turn. -/
def switch (test : ∀ j, InTime i (fun a => [f a = j]) T) (k : K) (branch : J → Play K L) : List J → Play K L
  | [] => halt false
  | j :: rest => run (.prepend (test j) k k) <| peek k fun answer => run (.pop k) <|
      if answer = some true then branch j else switch test k branch rest

variable {code} in
theorem Decides.switch {test : ∀ j, InTime i (fun a => [f a = j]) T} {k branch D s t P} {candidates : List J} (a : α)
    (input : s k = i a) (mem : f a ∈ candidates)
    (h : ∀ t' ≤ t + candidates.length * (T a + 6), Decides code D (branch (f a)) s t' P) :
    Decides code D (switch test k branch candidates) s t P := by
  induction candidates generalizing t with
  | nil => cases mem
  | cons j rest ih =>
    rw [List.length_cons, Nat.succ_mul] at h
    refine .run <| .prepend a input <| .peek <| .run <| .pop ?_
    by_cases eq : f a = j
    · simpa [eq] using h _ (by omega)
    · simpa [eq] using ih (by simpa [eq] using mem) fun t' le => h t' (by omega)

end

/-! ## From a program to a machine -/

/-- The automaton of a program. -/
def automaton (m : ℕ) : Automaton (Σ p : Instruction code, Option (p.1.work.compile m).State) (K ⊕ Scratch m) where
  kind q := q.2.elim q.1.1.kind fun _ => .existential
  op q top := q.2.elim (fun _ => .keep) ((q.1.1.work.compile m).op · top)
  next q top b := q.2.elim ⟨⟨_, q.1.next_mem (fun k => top (.inl k)) b⟩, some (Flowchart.start _)⟩
    fun r => ⟨q.1, (q.1.1.work.compile m).next r top⟩

variable {code} {D m : ℕ}

theorem decides_of_runsFrom {p : Instruction code} {r s s' P k n} (h : (p.1.work.compile m).RunsFrom r s s' k)
    (rest : (automaton code m).Decides ⟨p, none⟩ s' P n) : (automaton code m).Decides ⟨p, r⟩ s P (n + k) := by
  induction h with
  | done => exact rest.mono (Nat.le_add_right ..)
  | step _ ih => exact .step (P' := fun _ => P) (fun _ => ih rest) (exists_const Bool)

theorem Decides.automaton (large : ∀ p : Instruction code, p.1.work.overhead < m) {p s t P} (h : Decides code D p s t P)
    (hp : ∃ l, p ∈ (code l).parts) :
    t ≤ D ∧ (automaton code m).Decides ⟨⟨p, hp⟩, some (Flowchart.start _)⟩ (withScratch m s) P (m * (D + 1 - t)) := by
  induction h with
  | @halt accept s _ _ le iff =>
    refine ⟨le, (decides_of_runsFrom (p := ⟨_, hp⟩) (n := 0) ((Run.skip (s := s)).compile (large ⟨_, hp⟩).le)
      (.halt accept rfl iff)).mono ?_⟩
    exact (Nat.zero_add _).trans_le (Nat.mul_le_mul_left _ (by omega))
  | @step p _ s' t n _ _ work _ iff ih =>
    have rest (b) := ih b (Instruction.next_mem ⟨p, hp⟩ (tops s') b)
    have le := (rest true).1
    have lt := large ⟨p, hp⟩
    refine ⟨by omega, (decides_of_runsFrom (p := ⟨p, hp⟩) (work.compile lt.le) (.step (fun b => (rest b).2) iff)).mono ?_⟩
    rw [show D + 1 - t = D + 1 - (t + 1 + n) + 1 + n by omega, Nat.mul_add, Nat.mul_succ]
    omega

/-- **A program for a referee is as good as an alternating machine.** -/
theorem mem_ATIME [Finite K] [Finite L] {A : Lang} {T : ℕ → ℕ} {D : List Bool → ℕ} (start : L) (inp : K)
    (h : ∀ x, Decides code (D x) (code start) (initial inp x) 0 (x ∈ A)) (time : BigO D fun x => T x.length) :
    A ∈ ATIME T := by
  obtain ⟨m, large⟩ := Finite.exists_le fun p : Instruction code => p.1.work.overhead + 1
  obtain ⟨Z, hZ⟩ := (automaton code m).exists_machine (.inl inp)
    ⟨⟨code start, start, self_mem_parts _⟩, some (Flowchart.start _)⟩
  obtain ⟨c, le⟩ := (time.add (.const 1)).const_mul m
  exact ⟨Z, c, fun x => hZ x _ _ (withScratch_initial (inp := inp) ▸ ((h x).automaton large _).2.mono (le x))⟩

end Play

end SizeDepth
