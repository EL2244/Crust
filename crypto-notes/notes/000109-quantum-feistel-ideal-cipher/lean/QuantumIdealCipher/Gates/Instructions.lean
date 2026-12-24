import QuantumIdealCipher.Gates.Formats
import QuantumIdealCipher.Compiler.Instructions
import Shared.Complexity.PolyTime.Calculus.Algebra

/-! # Each compiled step is computed in polynomial time

We go through the steps of `Compiler/Instructions`. The effect of each on a basis state is computed in polynomial time,
if the functions that it takes from the program are. -/

noncomputable section
namespace QuantumIdealCipher
open Complexity Machine

/-- Whether a step tests for uniformity, and what it does to a basis state, in the basis of its tests. -/
def Step.effect {C W : Type} [Fintype W] [DecidableEq W] {n : ℕ} (S : Step C W) (s : C × (W → Word n)) :
    Bool × C × (W → Word n) :=
  (S.kind = .uniformity, S.run (fun _ x a => combine x a = 0) s)

variable {α : Type} {e : α → Complexity.Tree} {C W A B I : α → Type} {n L D m k : α → ℕ} [∀ a, Coded (C a)]
  [∀ a, Coded (W a)] [∀ a, Fintype (W a)]

@[ptime] theorem ptime_swap [∀ a, DecidableEq (C a)] {x y z : ∀ a, C a} (hx : PTime e x) (hy : PTime e y)
    (hz : PTime e z) : PTime e fun a => Equiv.swap (x a) (y a) (z a) := by
  simp only [Equiv.swap_apply_def]
  ptime

@[ptime] theorem ptime_reg [∀ a, DecidableEq (W a)] {i : ∀ a, W a} (hW : Listed e W) (hi : PTime e i) :
    PTime e fun a => Form.reg (i a) := by
  unfold Form.reg
  ptime

@[ptime] theorem ptime_combine [∀ a, Coded (I a)] [∀ a, Finite (I a)] {x : ∀ a, W a → I a → F2} {u : ∀ a, Form (W a)}
    (hI : Listed e I) (hx : PTime e x) (hu : PTime e u) : PTime e fun a => combine (x a) (u a) := by
  have hW := hu.listed
  refine PTime.congr (f := fun a j => ∑ i, u a i * x a i j) (by ptime) fun a => funext fun j => ?_
  simp [combine_eq_sum, Finset.sum_apply]

variable [∀ a, DecidableEq (W a)]

/-! ## The three kinds of linear step -/

section Linear
variable {s : ∀ a, C a × (W a → Word (n a))} (hs : PTime e s)
include hs

theorem ptime_permute {f : ∀ a, C a → C a} {h : ∀ a, Function.Involutive (f a)} (hf : PTime e fun a => f a (s a).1) :
    PTime e fun a => (Step.permute (f a) (h a)).effect (s a) :=
  PTime.congr (f := fun a => (false, f a (s a).1, (s a).2)) (by ptime) fun a =>
    Prod.ext rfl (Prod.ext rfl (act_one (s a).2))

theorem ptime_addition [∀ a, Coded (A a)] [∀ a, Fintype (A a)] [∀ a, Coded (B a)] [∀ a, Fintype (B a)]
    {src : ∀ a, A a → W a} {dst : ∀ a, B a → W a} {apart : ∀ a i j, dst a j ≠ src a i} {M : ∀ a, C a → B a → Form (A a)}
    (hn : PTime e n) (hsrc : PTime e src) (hdst : PTime e dst) (hM : PTime e fun a => M a (s a).1) :
    PTime e fun a => (Step.addition (src a) (dst a) (apart a) (M a)).effect (s a) := by
  have hA := hsrc.listed
  have hB := hdst.listed
  have hW := hs.snd.listed
  obtain ⟨N, hN, selected⟩ : ∃ N : ∀ a, B a → Form (A a), PTime e N ∧ ∀ a, M a (s a).1 = N a := ⟨_, hM, fun _ => rfl⟩
  have sums : PTime e fun a => (false, (s a).1,
      fun i j => (s a).2 i j + ∑ b, if dst a b = i then ∑ l, N a b l * (s a).2 (src a l) j else 0) := by
    ptime
  refine sums.congr fun a => Prod.ext rfl (Prod.ext rfl (funext fun i => (combine_additionRows ..).trans ?_))
  funext j
  simp [combine_eq_sum, Finset.sum_apply, ite_apply, ← selected]

theorem ptime_exchange {i : ∀ a, W a} {j : ∀ a, C a → W a} (hi : PTime e i) (hj : PTime e fun a => j a (s a).1) :
    PTime e fun a => (Step.exchange (i a) (j a)).effect (s a) := by
  have hW := hs.snd.listed
  have swapped : PTime e fun a => (false, (s a).1, fun l => (s a).2 (Equiv.swap (i a) (j a (s a).1) l)) := by ptime
  exact swapped.congr fun a => Prod.ext rfl (Prod.ext rfl (funext fun _ => combine_reg ..))

end Linear

/-! ## The stack and the pool -/

section Stack
variable {st : ∀ a, Stack (D a) (m a)} (hm : PTime e m) (hk : PTime e k) (hst : PTime e st)
include hm hk hst

@[ptime] theorem ptime_below : PTime e fun a => below (k a) (st a) := by
  have slots := hst.listed
  change PTime e fun a (i : Fin (D a)) => if i.val < k a then st a i else fun _ => 0
  ptime

@[ptime] theorem ptime_slot : PTime e fun a => slot (k a) (st a) := by
  have slots := hst.listed
  refine PTime.congr (f := fun a j => ∑ i : Fin (D a), if i.val = k a then st a i j else 0) (by ptime) fun _ => ?_
  funext j
  simp [slot, Finset.sum_apply, ite_apply]

@[ptime] theorem ptime_addSlot {v : ∀ a, Word (m a)} (hv : PTime e v) :
    PTime e fun a => addSlot (k a) (v a) (st a) := by
  have slots := hst.listed
  change PTime e fun a (i : Fin (D a)) => if i.val = k a then fun j => st a i j + v a j else st a i
  ptime

end Stack

section Pool
variable {flags : ∀ a, Pool (L a) → Bool} (hL : PTime e L) (hflags : PTime e flags)
include hL hflags

@[ptime] theorem ptime_raise : PTime e fun a => raise (flags a) := by
  unfold raise rank
  ptime

@[ptime] theorem ptime_lower : PTime e fun a => lower (flags a) := by
  unfold lower rank
  ptime

@[ptime] theorem ptime_lowestFresh : PTime e fun a => lowestFresh (flags a) := by
  unfold lowestFresh
  ptime

end Pool

/-! ## The steps of the compiler -/

variable {σ : α → Shape} [∀ a, Coded (σ a).Tag]

/-- The shape of the oracle is known in polynomial time. -/
structure PShape (e : α → Complexity.Tree) (σ : α → Shape) [∀ a, Coded (σ a).Tag] : Prop where
  keyWords : PTime e fun a => (σ a).keyWords
  width : PTime e fun a => (σ a).width
  invertible : PTime e fun a => (σ a).invertible
  blank : PTime e fun a => (default : (σ a).Tag)
  stored : Stored e fun a => (σ a).Tag

theorem PShape.pull {α' : Type} {e' : α' → Complexity.Tree} (h : PShape e σ) (φ : α' → α)
    (hφ : PTree e' fun a => e (φ a)) : PShape e' fun a => σ (φ a) :=
  ⟨h.keyWords.pull φ hφ, h.width.pull φ hφ, h.invertible.pull φ hφ, h.blank.pull φ hφ, h.stored.pull φ hφ⟩

attribute [ptime] PShape.keyWords PShape.width PShape.invertible PShape.blank PShape.stored

variable {s : ∀ a, FullControl (σ a) (C a) (L a) (D a) (m a) × ((σ a).Port ⊕ Words (W a) (L a) → Word (n a))}
  (hs : PTime e s)
include hs

/-- There are polynomially many registers of each kind, since the state lists their contents. -/
theorem listed_registers : (Listed e fun a => (σ a).Arg) ∧ (Listed e fun a => Fin (σ a).width) ∧ Listed e W ∧
    Listed e fun a => Pool (L a) :=
  have port := hs.snd.listed.of_sum_left
  have words := hs.snd.listed.of_sum_right
  ⟨port.of_sum_left, port.of_sum_right, words.of_sum_left, words.of_sum_right.of_sum_left⟩

@[ptime] theorem ptime_note {value : ∀ a, Stack (D a) (m a) → Flagged (C a) (L a) → Word (m a)}
    (hm : PTime e m) (hk : PTime e k) (hv : PTime e fun a => value a (below (k a) (s a).1.2.2) (s a).1.2.1) :
    PTime e fun a => (note (k a) (value a)).effect (s a) :=
  ptime_permute hs (by ptime)

@[ptime] theorem ptime_transpose [∀ a, DecidableEq (C a)]
    {code : ∀ a, Codec (Flagged (C a) (L a) × Flagged (C a) (L a)) (m a)}
    (hv : PTime e fun a => (code a).get (slot (k a) (s a).1.2.2)) :
    PTime e fun a => (transpose (k a) (code a)).effect (s a) :=
  ptime_permute hs (by ptime)

@[ptime] theorem ptime_request {value : ∀ a, Stack (D a) (m a) → C a → (σ a).Request}
    (blank : PTime e fun a => (default : (σ a).Tag)) (hv : PTime e fun a => value a (s a).1.2.2 (s a).1.2.1.1) :
    PTime e fun a => (request (value a)).effect (s a) :=
  ptime_permute hs (by ptime)

@[ptime] theorem ptime_takeFresh {i : ∀ a, W a} {enabled : ∀ a, Stack (D a) (m a) → Bool} (hL : PTime e L)
    (hi : PTime e i) (h : PTime e fun a => enabled a (s a).1.2.2) :
    PTime e fun a => (takeFresh (i a) (enabled a)).effect (s a) :=
  ptime_exchange hs (by ptime) (by ptime)

variable (hn : PTime e n)
include hn

@[ptime] theorem ptime_toCopy {M : ∀ a, Stack (D a) (m a) → C a → W a → Form (W a)}
    (hM : PTime e fun a => M a (s a).1.2.2 (s a).1.2.1.1) : PTime e fun a => (toCopy (M a)).effect (s a) := by
  obtain ⟨_, _, _, _⟩ := listed_registers hs
  exact ptime_addition hs hn (by ptime) (by ptime) hM

@[ptime] theorem ptime_fromCopy {M : ∀ a, Stack (D a) (m a) → C a → W a → Form (W a)}
    (hM : PTime e fun a => M a (s a).1.2.2 (s a).1.2.1.1) : PTime e fun a => (fromCopy (M a)).effect (s a) := by
  obtain ⟨_, _, _, _⟩ := listed_registers hs
  exact ptime_addition hs hn (by ptime) (by ptime) hM

@[ptime] theorem ptime_toPort {M : ∀ a, Stack (D a) (m a) → C a → (σ a).Arg → Form (W a)}
    (hM : PTime e fun a => M a (s a).1.2.2 (s a).1.2.1.1) : PTime e fun a => (toPort (M a)).effect (s a) := by
  obtain ⟨_, _, _, _⟩ := listed_registers hs
  exact ptime_addition hs hn (by ptime) (by ptime) hM

@[ptime] theorem ptime_fromPort {M : ∀ a, Stack (D a) (m a) → C a → W a → Form (Fin (σ a).width)}
    (hM : PTime e fun a => M a (s a).1.2.2 (s a).1.2.1.1) : PTime e fun a => (fromPort (M a)).effect (s a) := by
  obtain ⟨_, _, _, _⟩ := listed_registers hs
  exact ptime_addition hs hn (by ptime) (by ptime) hM

/-- In the basis of its tests, a test asks whether a sum of words is zero. -/
@[ptime] theorem ptime_record [∀ a, Coded (I a)] [∀ a, Fintype (I a)] {kind : TestKind}
    {test : ∀ a, Stack (D a) (m a) → C a → I a → Form (W a)}
    {value : ∀ a, Stack (D a) (m a) → C a → (I a → Bool) → Word (m a)} (hm : PTime e m) (hk : PTime e k)
    (ht : PTime e fun a => test a (below (k a) (s a).1.2.2) (s a).1.2.1.1)
    (hv : PTime (ext e fun a => I a → Bool) fun p => value p.1 (below (k p.1) (s p.1).1.2.2) (s p.1).1.2.1.1 p.2) :
    PTime e fun a => (record (k a) kind (test a) (value a)).effect (s a) := by
  obtain ⟨-, -, hW, -⟩ := listed_registers hs
  have hI := ht.listed
  have outcomes : PTime e fun a i => decide
      (combine (fun j => (s a).2 (.inr (.inl j))) (test a (below (k a) (s a).1.2.2) (s a).1.2.1.1 i) = fun _ => 0) := by
    ptime
  have stack := ptime_addSlot hm hk hs.fst.snd.snd (hv.pull _ outcomes.ptree_ext)
  have control := hs.fst.fst.pair (hs.fst.snd.fst.pair stack)
  refine ((PTime.const (decide (kind = .uniformity))).pair (control.pair hs.snd)).congr fun a => Prod.ext rfl ?_
  rw [Step.effect, record, Step.run_batch]
  refine congrArg (fun o => (write (k a) (value a _ _ o) (s a).1, (s a).2)) (funext fun i => decide_eq_decide.2 ?_)
  simp [combine_eq_sum, liftForm, Fintype.sum_sum_type, ← Pi.zero_def]

end QuantumIdealCipher
