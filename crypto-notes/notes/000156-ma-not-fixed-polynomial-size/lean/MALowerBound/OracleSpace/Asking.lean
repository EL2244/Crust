import MALowerBound.Background.OracleMachines
import Shared.Complexity.Machines.Commands

/-!
# From ordinary machines to oracle machines

An ordinary machine becomes an oracle machine if we read its output as a question whenever it halts with a 1 under a
given head. It is then resumed in a state that depends on the answer. We apply this to the Turing machine that
simulates a machine with stacks.
-/

noncomputable section

namespace MALowerBound

open Complexity

variable {A : Lang} {x y : List Bool} {h : ℕ}

namespace OracleMachine

/-- From the given configuration, the machine halts with the output `y` and stays within the space `h`. -/
def Finishes (M : OracleMachine) (A : Lang) (x y : List Bool) (h : ℕ) (c : M.Config) : Prop :=
  (∃ t, ((M.stepWith A x)^[t] c).state = none ∧ ((M.stepWith A x)^[t] c).output = y) ∧
  ∀ t, ((M.stepWith A x)^[t] c).output.length ≤ h ∧ ∀ k, (((M.stepWith A x)^[t] c).head k).natAbs ≤ h

variable {M : OracleMachine} {c d : M.Config}

theorem Finishes.halted (halted : c.state = none) (short : c.output.length ≤ h) (heads : ∀ k, (c.head k).natAbs ≤ h) :
    M.Finishes A x c.output h c :=
  ⟨⟨0, halted, rfl⟩, fun t => by rw [Function.iterate_fixed (stepWith_of_halted halted)]; exact ⟨short, heads⟩⟩

theorem Finishes.step (next : M.stepWith A x c = d) (short : c.output.length ≤ h) (heads : ∀ k, (c.head k).natAbs ≤ h)
    (rest : M.Finishes A x y h d) : M.Finishes A x y h c := by
  subst next
  obtain ⟨⟨t, halts⟩, within⟩ := rest
  exact ⟨⟨t + 1, halts⟩, fun | 0 => ⟨short, heads⟩ | t + 1 => within t⟩

/-! ## A machine that asks where it would halt -/

/-- The old states come after two new ones. The state 0 is the query state, and the state 1 replaces halting. -/
def oldState {n : ℕ} (q : Option (Fin n)) : Fin (n + 1 + 1) := (q.elim 0 Fin.succ).succ

/-- Where `T` halts with a 1 under the head `k`, this machine asks about the output, and goes on in the state
`resume answer`. -/
@[reducible] def asking (T : TuringMachine) (k : Fin T.tapes) (resume : Bool → Fin T.states) : OracleMachine where
  states := T.states + 1 + 1
  tapes := T.tapes
  start := oldState (some T.start)
  action q cell seen :=
    let look : TuringMachine.Action (T.states + 1 + 1) T.tapes :=
      ⟨if seen k = some true then some 0 else none, .stay, seen, fun _ => .stay, none⟩
    Fin.cases look (Fin.cases look fun q =>
      let a := T.action q cell seen
      ⟨some (oldState a.next), a.inputMove, a.write, a.move, a.print⟩) q
  query := Fin.cases (some fun answer => oldState (some (resume answer))) fun _ => none

variable {T : TuringMachine} {k : Fin T.tapes} {resume : Bool → Fin T.states}

/-- A configuration of `T`, as one of the new machine. -/
def oldConfig (c : T.Config) : (asking T k resume).Config :=
  ⟨some (oldState c.state), c.inputHead, c.tape, c.head, c.output⟩

theorem Finishes.of_old_step {c : T.Config} (heads : ∀ k, (c.head k).natAbs ≤ h)
    (rest : (asking T k resume).Finishes A x y h (oldConfig (T.step x c))) :
    (asking T k resume).Finishes A x y h (oldConfig c) := by
  obtain ⟨_ | q, i, tape, head, output⟩ := c
  · exact rest
  · exact .step rfl ((List.prefix_append ..).length_le.trans (rest.2 0).1) heads rest

theorem stepWith_look (tape : Fin T.tapes → ℤ → Option Bool) (head : Fin T.tapes → ℤ) :
    (asking T k resume).stepWith A x (oldConfig ⟨none, 0, tape, head, y⟩) =
      ⟨if tape k (head k) = some true then some 0 else none, 0, tape, head, y⟩ := by
  have same : (fun k i => if i = head k then tape k (head k) else tape k i) = tape := by
    funext k i
    split <;> simp [*]
  show (⟨if tape k (head k) = some true then some 0 else none, min 0 _,
    fun k i => if i = head k then tape k (head k) else tape k i, fun k => head k + 0, y ++ []⟩ :
      (asking T k resume).Config) = _
  congr 1 <;> simp [same]

end OracleMachine

/-! ## Machines with stacks -/

open StackMachine OracleMachine

variable {Q K : Type} {S : StackMachine Q K}

open Classical in
/-- From the given configuration, the stack machine gives the output `y` in the space `h`, if it is resumed with the
oracle's answer whenever it halts with a 1 on top of the stack `k`. -/
inductive Converses (S : StackMachine Q K) (k : K) (resume : Bool → Q) (A : Lang) (x y : List Bool) (h : ℕ) :
    Config Q K → Prop
  | last {c stack} : S.Stays x h c ⟨none, 0, stack, y⟩ → y.length ≤ h → (stack k).head? = some false →
      Converses S k resume A x y h c
  | ask {c stack q} : S.Stays x h c ⟨none, 0, stack, q⟩ → q.length ≤ h → (stack k).head? = some true →
      Converses S k resume A x y h ⟨some (resume (q ∈ A)), 0, stack, []⟩ → Converses S k resume A x y h c

section
variable {q m : ℕ} {eQ : Q ⊕ Option Q × (K → Option Bool) ≃ Fin q} {eK : K ≃ Fin m} {k : Fin m} {resume : Bool → Fin q}

/-- Between two questions, the oracle machine follows the stack machine. -/
theorem finishes_of_stays {c c' : Config Q K} (stays : S.Stays x h c c')
    (rest : ∀ d, Matches S eQ eK c' d → (asking (S.machine eQ eK) k resume).Finishes A x y h (oldConfig d)) :
    ∀ d, Matches S eQ eK c d → (asking (S.machine eQ eK) k resume).Finishes A x y h (oldConfig d) := by
  obtain ⟨t, rfl, low⟩ := stays
  induction t generalizing c with
  | zero => exact rest
  | succ t ih =>
    intro d same
    obtain ⟨next, between⟩ := same.step x
    refine .of_old_step (fun j => ?_) (.of_old_step (fun j => ?_) (ih (fun j le => low (j + 1) (by omega)) rest _ next))
    · rw [same.head]; exact low 0 (by omega) _
    · rw [between]; exact low 1 (by omega) _

end

/-- **An oracle machine does what a stack machine does in conversation with the oracle,** in the same space. -/
theorem exists_oracleMachine [Finite Q] [Finite K] (S : StackMachine Q K) (k : K) (resume : Bool → Q) :
    ∃ M : OracleMachine, ∀ {A x y h}, Converses S k resume A x y h (S.run x 0) → M.Finishes A x y h (M.run x 0) := by
  obtain ⟨q, ⟨eQ⟩⟩ := Finite.exists_equiv_fin (Q ⊕ Option Q × (K → Option Bool))
  obtain ⟨m, ⟨eK⟩⟩ := Finite.exists_equiv_fin K
  refine ⟨asking (S.machine eQ eK) (eK k) fun answer => eQ (.inl (resume answer)), fun {A x y h} talk => ?_⟩
  suffices ∀ c, Converses S k resume A x y h c → ∀ d, Matches S eQ eK c d →
      (asking (S.machine eQ eK) (eK k) fun answer => eQ (.inl (resume answer))).Finishes A x y h (oldConfig d) from
    this _ talk _ (S.matches_run eQ eK x 0)
  have low {c stack z} : S.Stays x h c ⟨none, 0, stack, z⟩ → ∀ j, ((stack (eK.symm j)).length : ℤ).natAbs ≤ h :=
    fun ⟨t, eq, low⟩ j => by simpa [eq] using low t le_rfl (eK.symm j)
  intro c talk
  induction talk with
  | last stays short top =>
    refine finishes_of_stays stays ?_
    rintro ⟨_, _, tape, _, _⟩ ⟨⟨⟩, ⟨⟩, ⟨⟩, holds, ⟨⟩⟩
    refine .step (stepWith_look ..) short (low stays) ?_
    rw [ite_eq_right (by rw [show tape _ _ = _ from holds _ _ (List.suffix_refl _)]; simp [top])]
    exact .halted rfl short (low stays)
  | ask stays short top _ ih =>
    refine finishes_of_stays stays ?_
    rintro ⟨_, _, tape, _, _⟩ ⟨⟨⟩, ⟨⟩, ⟨⟩, holds, ⟨⟩⟩
    refine .step (stepWith_look ..) short (low stays) ?_
    rw [ite_eq_left (by rw [show tape _ _ = _ from holds _ _ (List.suffix_refl _)]; simpa using top)]
    exact .step rfl short (low stays) (ih ⟨_, 0, tape, _, []⟩ ⟨rfl, rfl, rfl, holds, rfl⟩)

end MALowerBound
