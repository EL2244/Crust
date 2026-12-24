import OTCombiners.Background.Protocols
import Shared.Cryptography.Ideal.Basic
/-!
# Conversations in which heavy items are published (Section 6.2)

This is the augmented execution, stripped of everything that concerns OT. Two parties query a function from items to
independent values. Before each move the heavy items are published, one at a time. After every step the parties make an
announcement, which may depend on what is public and on the items that they have touched.
-/
noncomputable section
namespace OTCombiners
open Cryptography

variable {Item Val Msg Ann A B : Type}

/-- Items with their values. -/
abbrev Memory (Item Val : Type) := List (Item × Val)

def items (l : Memory Item Val) : Set Item := {x | ∃ v, (x, v) ∈ l}

@[simp] theorem items_nil : items ([] : Memory Item Val) = ∅ := by simp [items]

@[simp] theorem items_append (l l' : Memory Item Val) : items (l ++ l') = items l ∪ items l' := by
  ext x
  simp [items, exists_or]

@[simp] theorem items_cons (x : Item) (v : Val) (l : Memory Item Val) : items ((x, v) :: l) = insert x (items l) := by
  ext y
  simp [items, exists_or]

theorem mem_iff_of_agrees {ω : Item → Val} {l : Memory Item Val} (h : Agrees ω l) {x : Item} {v : Val} :
    (x, v) ∈ l ↔ x ∈ items l ∧ ω x = v :=
  ⟨fun mem => ⟨⟨v, mem⟩, h _ mem⟩, fun ⟨⟨v', mem⟩, e⟩ => by rwa [← e, show ω x = v' from h _ mem]⟩

/-! ## Histories and states -/

inductive Event (Item Val Msg : Type)
  | publish (x : Item) (v : Val)
  | message (m : Msg)
  | wait

/-- Everything that has been said. Each event is followed by an announcement. -/
inductive History (Item Val Msg Ann : Type)
  | start (a : Ann)
  | next (σ : History Item Val Msg Ann) (e : Event Item Val Msg) (a : Ann)

namespace History

/-- The public items `P`, with their values. Only the learning rule adds to them. -/
def published : History Item Val Msg Ann → Memory Item Val
  | start _ => []
  | next σ (.publish x v) _ => (x, v) :: σ.published
  | next σ _ _ => σ.published

def messages : History Item Val Msg Ann → List Msg
  | start _ => []
  | next σ (.message m) _ => σ.messages ++ [m]
  | next σ _ _ => σ.messages

/-- The latest announcement. -/
def announced : History Item Val Msg Ann → Ann
  | start a | next _ _ a => a

end History

/-- The history, and what each party has touched. -/
structure State (Item Val Msg Ann : Type) where
  history : History Item Val Msg Ann
  memory : Party → Memory Item Val

/-- Everything that both parties have touched is public. -/
def Good (P : Memory Item Val) (memory : Party → Memory Item Val) : Prop :=
  ∀ x, (∀ p, x ∈ items (memory p)) → x ∈ items P

/-- The items that are public or that some party has touched. -/
def seen (P : Memory Item Val) (memory : Party → Memory Item Val) : Set Item :=
  {x | x ∈ items P ∨ ∃ p, x ∈ items (memory p)}

/-! ## The execution -/

/-- Alice has a secret in `A` and Bob one in `B`. -/
structure Conversation (Item Val Msg Ann A B : Type) where
  secretA : Law A
  secretB : Law B
  values : Law (Item → Val)
  /-- The number of messages. In one more move, whose result is not sent, Bob computes his output. -/
  rounds : ℕ
  moveA : A → History Item Val Msg Ann → Memory Item Val → QueryAlg Item Val Msg
  moveB : B → History Item Val Msg Ann → Memory Item Val → QueryAlg Item Val Msg
  announce : Memory Item Val → (Party → Memory Item Val) → Ann
  /-- An item is heavy if its probability exceeds `1 / t ^ 4`. -/
  t : ℕ

/-- The two secrets and the values of all items. -/
abbrev Run (Item Val A B : Type) := (A × B) × (Item → Val)

inductive Step (Item : Type)
  | publish (x : Item)
  | move
  | wait

namespace Conversation
variable (C : Conversation Item Val Msg Ann A B)

def runs : Law (Run Item Val A B) := (C.secretA.prod C.secretB).prod C.values

def move (secrets : A × B) : Party → History Item Val Msg Ann → Memory Item Val → QueryAlg Item Val Msg
  | .alice => C.moveA secrets.1
  | .bob => C.moveB secrets.2

/-- The party that makes the next move. -/
def mover (σ : History Item Val Msg Ann) : Party :=
  if σ.messages.length < C.rounds then speaker σ.messages.length else .bob

/-- The program of the next move. -/
def nextMove (st : State Item Val Msg Ann) (secrets : A × B) : QueryAlg Item Val Msg :=
  C.move secrets (C.mover st.history) st.history (st.memory (C.mover st.history))

/-- What the parties will have touched after the next move. -/
def afterMove (st : State Item Val Msg Ann) (w : Run Item Val A B) (p : Party) : Memory Item Val :=
  if p = C.mover st.history then st.memory p ++ (C.nextMove st w.1).trace w.2 else st.memory p

def advance (st : State Item Val Msg Ann) (w : Run Item Val A B) : Step Item → State Item Val Msg Ann
  | .publish x =>
    ⟨.next st.history (.publish x (w.2 x)) (C.announce ((x, w.2 x) :: st.history.published) st.memory), st.memory⟩
  | .move =>
    ⟨.next st.history (.message ((C.nextMove st w.1).run w.2)) (C.announce st.history.published (C.afterMove st w)),
      C.afterMove st w⟩
  | .wait => ⟨.next st.history .wait (C.announce st.history.published st.memory), st.memory⟩

/-- The state has the history `σ` and is good. The paper's `μ_σ` is conditioned on this event. -/
def GoodAt (σ : History Item Val Msg Ann) (st : State Item Val Msg Ann) : Prop :=
  st.history = σ ∧ Good σ.published st.memory

/-- Definition 6.3, where `X` is the present state as a function of the run. -/
def Heavy (X : Run Item Val A B → State Item Val Msg Ann) (σ : History Item Val Msg Ann) (x : Item) : Prop :=
  x ∉ items σ.published ∧ 1 / (C.t : ℝ) ^ 4 * C.runs.pr (fun w => GoodAt σ (X w)) <
    C.runs.pr fun w => GoodAt σ (X w) ∧ ∃ p, x ∈ items ((X w).memory p)

open Classical in
/-- Publish a heavy item if there is one, and otherwise go on with the protocol. -/
def rule (X : Run Item Val A B → State Item Val Msg Ann) (σ : History Item Val Msg Ann) : Step Item :=
  if h : ∃ x, C.Heavy X σ x then .publish h.choose else if σ.messages.length < C.rounds then .move else .wait

/-- The state after `i` steps. The rule for the next step looks at its distribution. -/
def state : ℕ → Run Item Val A B → State Item Val Msg Ann
  | 0 => fun _ => ⟨.start (C.announce [] fun _ => []), fun _ => []⟩
  | i + 1 => fun w => C.advance (state i w) w (C.rule (state i) (state i w).history)

/-- The step that is taken at time `i`. It depends only on the history. -/
def step (i : ℕ) (w : Run Item Val A B) : Step Item := C.rule (C.state i) (C.state i w).history

theorem state_succ (i : ℕ) (w : Run Item Val A B) : C.state (i + 1) w = C.advance (C.state i w) w (C.step i w) := rfl

end Conversation

/-! ## What the analysis needs -/

/-- To show that an event depends only on the values of the items in `K`, one implication is enough. -/
theorem dependsOn_of_imp {E : (Item → Val) → Prop} {K : Set Item} (h : ∀ ω ω', (∀ x ∈ K, ω' x = ω x) → E ω → E ω') :
    DependsOn E K :=
  fun ω ω' same => propext ⟨h ω ω' fun x hx => (same x hx).symm, h ω' ω same⟩

/-- The values of different items are independent. -/
def IndependentValues (μ : Law (Item → Val)) : Prop :=
  ∀ (K : Set Item) E F, DependsOn E K → DependsOn F Kᶜ → (μ.pr fun ω => E ω ∧ F ω) = μ.pr E * μ.pr F

/-- `Typical ω K` holds while no item has been seen. One more item can spoil it only through an accident among the
unseen values, of probability at most `δ`. -/
structure Stable (μ : Law (Item → Val)) (δ : ℝ) (Typical : (Item → Val) → Set Item → Prop) : Prop where
  empty : ∀ ω, Typical ω ∅
  insert : ∀ K x, ∃ Accident, DependsOn Accident Kᶜ ∧ μ.pr Accident ≤ δ ∧
    ∀ ω, Typical ω K → ¬ Accident ω → Typical ω (insert x K)

/-- The set of seen items starts as `K`, and has the property `I` after each query of the algorithm. -/
def Keeps (I : Set Item → Prop) (ω : Item → Val) : Set Item → QueryAlg Item Val Msg → Prop
  | _, .ret _ => True
  | K, .ask x k => I (insert x K) ∧ Keeps I ω (insert x K) (k (ω x))

namespace Conversation
variable (C : Conversation Item Val Msg Ann A B)

structure Admissible : Prop where
  pos : 0 < C.t
  independent : IndependentValues C.values
  rounds : C.rounds ≤ C.t
  touches : ∀ secrets p σ memory, (C.move secrets p σ memory).AtMost C.t
  /-- An announcement is like the transcript of an ordinary conversation: if it can arise with Alice's memory and can
  arise with Bob's, then it arises from the two together. -/
  rectangle : ∀ P (memory : Party → Party → Memory Item Val) a,
    (∀ p, C.announce P (memory p) = a) → C.announce P (fun p => memory p p) = a

variable (Typical : (Item → Val) → Set Item → Prop)

/-- The next move touches nothing of the other party's that is not public, and the run stays typical during it. -/
structure SafeMove (st : State Item Val Msg Ann) (w : Run Item Val A B) : Prop where
  good : Good st.history.published (C.afterMove st w)
  typical : Keeps (Typical w.2) w.2 (seen st.history.published st.memory) (C.nextMove st w.1)

/-- By time `T` all messages have been sent, and nothing has gone wrong, even in the move that computes the output. -/
structure Successful (T : ℕ) (w : Run Item Val A B) : Prop where
  good : ∀ i ≤ T, Good (C.state i w).history.published (C.state i w).memory
  typical : ∀ i ≤ T, Typical w.2 (seen (C.state i w).history.published (C.state i w).memory)
  moves : ∀ i < T, C.step i w = .move → C.SafeMove Typical (C.state i w) w
  output : C.SafeMove Typical (C.state T w) w
  finished : (C.state T w).history.messages.length = C.rounds

/-! ## Invariants -/

variable (i : ℕ) (w : Run Item Val A B)

theorem announced_eq :
    (C.state i w).history.announced = C.announce (C.state i w).history.published (C.state i w).memory := by
  cases i with
  | zero => rfl
  | succ i => rw [state_succ]; cases C.step i w <;> rfl

theorem agrees_published : Agrees w.2 (C.state i w).history.published := by
  induction i with
  | zero => exact agrees_nil
  | succ i ih => rw [state_succ]; cases C.step i w <;> simpa [advance, History.published] using ih

theorem agrees_afterMove {st : State Item Val Msg Ann} {p : Party} (h : Agrees w.2 (st.memory p)) :
    Agrees w.2 (C.afterMove st w p) := by
  unfold afterMove
  split_ifs
  exacts [agrees_append.2 ⟨h, QueryAlg.agrees_trace _ _⟩, h]

theorem agrees_memory (p : Party) : Agrees w.2 ((C.state i w).memory p) := by
  induction i with
  | zero => exact agrees_nil
  | succ i ih =>
    rw [state_succ]
    cases C.step i w
    exacts [ih, C.agrees_afterMove w ih, ih]

theorem length_published_le : (C.state i w).history.published.length ≤ i := by
  induction i with
  | zero => exact le_rfl
  | succ i ih => rw [state_succ]; cases C.step i w <;> simp [advance, History.published] <;> omega

variable {C i w}

theorem of_step_move (h : C.step i w = .move) :
    (∀ x, ¬ C.Heavy (C.state i) (C.state i w).history x) ∧ (C.state i w).history.messages.length < C.rounds := by
  unfold step rule at h
  split_ifs at h with heavy early
  exact ⟨not_exists.1 heavy, early⟩

variable (C i w)

theorem length_messages_le : (C.state i w).history.messages.length ≤ C.rounds := by
  induction i with
  | zero => exact Nat.zero_le _
  | succ i ih =>
    rw [state_succ]
    cases h : C.step i w
    exacts [ih, by simpa [advance, History.messages] using (of_step_move h).2, ih]

variable {C}

theorem Admissible.length_afterMove_le (h : C.Admissible) (st : State Item Val Msg Ann) (w : Run Item Val A B)
    (p : Party) : (C.afterMove st w p).length ≤ (st.memory p).length + C.t := by
  unfold afterMove
  split_ifs
  · rw [List.length_append]
    exact Nat.add_le_add_left ((h.touches _ _ _ _).length_trace_le _) _
  · omega

theorem Admissible.length_memory_le (h : C.Admissible) (i : ℕ) (w : Run Item Val A B) (p : Party) :
    ((C.state i w).memory p).length ≤ C.t * C.t := by
  refine le_trans ?_ (Nat.mul_le_mul_right _ ((C.length_messages_le i w).trans h.rounds))
  induction i with
  | zero => exact Nat.zero_le _
  | succ i ih =>
    rw [state_succ]
    cases C.step i w
    · exact ih
    · exact (h.length_afterMove_le _ w p).trans (by simpa [advance, History.messages, Nat.succ_mul] using ih)
    · exact ih

end Conversation
end OTCombiners
