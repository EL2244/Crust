import TwoWayAutomata.Automata

/-!
# Two-way automata recognize only regular languages

This is the theorem of Rabin, Scott and Shepherdson that the introduction cites. It serves here as a test of the
definitions, and the lower bound does not use it.

The proof is Vardi's. A word is not accepted if and only if some set of configurations has the initial one, is closed
under successors, and has no accepting one. A one-way automaton can guess such a set, two cells at a time. It is a
labeling as in Section 3.2, with inequalities in place of the equations.
-/

namespace TwoWayAutomata

open BoolMatrix

variable {α K : Type}

namespace TwoNFA

variable (N : TwoNFA α K)

/-- On a cell that holds `σ`, no state in `B` accepts, and its successors to the left, on the same cell and to the right
are in `A`, `B` and `C`. -/
def Closed (σ : TapeSymbol α) (A B C : Set K) : Prop :=
  ∀ p ∈ B, .accept ∉ N.δ p σ ∧ ∀ r d, .go r d ∈ N.δ p σ → r ∈ match d with | .left => A | .stay => B | .right => C

/-- The one-way automaton that guesses a closed set of configurations. -/
def complement : NFA α (Set K × Set K) where
  start := {c | N.start ∈ c.1 ∧ N.Closed .leftEnd c.1 c.1 c.2}
  step c a := {c' | c'.1 = c.2 ∧ N.Closed (.letter a) c.1 c.2 c'.2}
  accept := {c | ∀ C, N.Closed .rightEnd c.1 c.2 C}

variable {N} {w : List α}

/-- A computation cannot leave a closed set, so it cannot accept. Here `T i` is the part of the set on the cell `i`. -/
theorem AcceptsFrom.notMem {T : ℕ → Set K} {p : K} {i : ℕ} (h : N.AcceptsFrom w p i)
    (closed : ∀ i ≤ w.length + 1, N.Closed (tape w i) (T (i - 1)) (T i) (T (i + 1))) (hi : i ≤ w.length + 1) :
    p ∉ T i := by
  induction h with
  | accept h => exact fun hp => (closed _ hi _ hp).1 h
  | @go p i r d h _ ih =>
    refine fun hp => ih (apply_le hi fun last right => N.not_right p r (last ▸ right ▸ h)) ?_
    cases d <;> exact (closed _ hi _ hp).2 r _ h

theorem mem_accepts_complement : w ∈ N.complement.accepts ↔ w ∉ N.accepts := by
  rw [mem_accepts_iff_prod, ← exists_path_iff]
  constructor
  · rintro ⟨run, ⟨start, first⟩, steps, last⟩ accepted
    let T : ℕ → Set K | 0 => (run 0).1 | i + 1 => (run i).2
    have overlap : ∀ i ≤ w.length, (run i).1 = T i
      | 0, _ => rfl
      | i + 1, hi => (steps i hi).1
    refine AcceptsFrom.notMem (T := T) accepted ?_ (Nat.zero_le _) start
    rintro (_ | i) hi
    · exact first
    rw [Nat.add_sub_cancel, ← overlap i (by omega)]
    obtain hi | rfl := (Nat.le_of_succ_le_succ hi).lt_or_eq
    · exact tape_of_lt hi ▸ (steps i hi).2
    · exact tape_of_ge (w := w) le_rfl ▸ last _
  · intro rejected
    let T (i : ℕ) : Set K := {p | ¬ N.AcceptsFrom w p i}
    have closed (i : ℕ) : N.Closed (tape w i) (T (i - 1)) (T i) (T (i + 1)) := fun p hp =>
      ⟨fun h => hp (.accept h), fun r d h => by cases d <;> exact fun next => hp (.go h next)⟩
    refine ⟨fun i => (T i, T (i + 1)), ⟨rejected, closed 0⟩, fun i hi => ⟨rfl, tape_of_lt hi ▸ closed (i + 1)⟩,
      fun C p hp => ?_⟩
    obtain ⟨stops, next⟩ := tape_of_ge (w := w) le_rfl ▸ closed (w.length + 1) p hp
    exact ⟨stops, fun | r, .left, h | r, .stay, h => next r _ h | r, .right, h => absurd h (N.not_right p r)⟩

theorem isRegular [Finite K] (N : TwoNFA α K) : N.accepts.IsRegular :=
  .of_compl ⟨_, .ofFinite _, N.complement.toDFA, NFA.toDFA_correct.trans (Language.ext fun _ => mem_accepts_complement)⟩

end TwoNFA

/-- A deterministic automaton as a nondeterministic one that never has a choice. -/
def TwoDFA.toTwoNFA (M : TwoDFA α K) : TwoNFA α K where
  start := M.start
  δ p σ := {M.δ p σ}
  not_left p r := (M.not_left p r).symm
  not_right p r := (M.not_right p r).symm

theorem TwoDFA.accepts_toTwoNFA (M : TwoDFA α K) : M.toTwoNFA.accepts = M.accepts := by
  have same {w p i} : M.toTwoNFA.AcceptsFrom w p i ↔ M.AcceptsFrom w p i := by
    constructor <;> intro h <;> induction h with
    | accept h => exact .accept (Eq.symm h)
    | go h _ ih => exact .go (Eq.symm h) ih
  exact Language.ext fun _ => same

end TwoWayAutomata
