import Shared.Cryptography.Definitions.Queries

/-!
# Algorithms, step by step

The proofs speak of the query at time `t` and of the view before it, and they feed algorithms with answers that no oracle gave.
So they describe an algorithm by what it does after each list of answers.
-/

noncomputable section
namespace ShortCollisions
open Cryptography

/-- A deterministic oracle algorithm. A view is the list of the answers so far, latest first. -/
structure Strategy (Q R α : Type) where
  next : List R → Q
  output : List R → α

namespace Strategy
variable {Q R α : Type} (A : Strategy Q R α) (O : Q → R)

/-- The view before time `t`. Time starts at zero. -/
def view : ℕ → List R
  | 0 => []
  | t + 1 => O (A.next (view t)) :: view t

/-- The query at time `t`. -/
def query (t : ℕ) : Q := A.next (A.view O t)

/-- The output after `T` queries. -/
def result (T : ℕ) : α := A.output (A.view O T)

/-- `q` is one of the first `T` queries. -/
def Asks (T : ℕ) (q : Q) : Prop := ∃ t < T, A.query O t = q

theorem view_succ (t : ℕ) : A.view O (t + 1) = O (A.query O t) :: A.view O t := rfl

@[simp] theorem length_view (t : ℕ) : (A.view O t).length = t := by
  induction t with
  | zero => rfl
  | succ t ih => simp [view_succ, ih]

/-- The queries and answers that a view records. -/
def trace : List R → List (Q × R)
  | [] => []
  | r :: l => (A.next l, r) :: trace l

@[simp] theorem length_trace (l : List R) : (A.trace l).length = l.length := by
  induction l with
  | nil => rfl
  | cons r l ih => simp [trace, ih]

theorem mem_trace_view {t : ℕ} {e : Q × R} : e ∈ A.trace (A.view O t) ↔ ∃ i < t, e = (A.query O i, O (A.query O i)) := by
  induction t with
  | zero => simp [view, trace]
  | succ t ih => rw [Nat.exists_lt_succ_right, ← ih, view_succ, trace, List.mem_cons, or_comm]; rfl

variable {A O} {O' : Q → R} {i t : ℕ}

theorem view_eq_iff : A.view O' t = A.view O t ↔ ∀ i < t, O' (A.query O i) = O (A.query O i) := by
  induction t with
  | zero => simp [view]
  | succ t ih =>
    rw [Nat.forall_lt_succ_right, ← ih, view_succ, view_succ, List.cons.injEq, and_comm]
    exact and_congr_right fun h => by rw [query, h]; rfl

theorem view_eq_of_le (h : A.view O' t = A.view O t) (le : i ≤ t) : A.view O' i = A.view O i :=
  view_eq_iff.2 fun j hj => view_eq_iff.1 h j (hj.trans_le le)

theorem query_eq (h : A.view O' t = A.view O t) (le : i ≤ t) : A.query O' i = A.query O i :=
  congrArg A.next (view_eq_of_le h le)

theorem answer_eq (h : A.view O' t = A.view O t) (lt : i < t) : O' (A.query O' i) = O (A.query O i) := by
  rw [query_eq h lt.le, view_eq_iff.1 h i lt]

theorem result_eq (h : A.view O' t = A.view O t) : A.result O' t = A.result O t := congrArg A.output h

theorem asks_eq (h : A.view O' t = A.view O t) : A.Asks O' t = A.Asks O t :=
  funext fun _ => propext (exists_congr fun _ => and_congr_right fun lt => by rw [query_eq h lt.le])

theorem view_eq_iff_asks : A.view O' t = A.view O t ↔ ∀ q, A.Asks O t q → O' q = O q :=
  view_eq_iff.trans ⟨fun h _ ⟨i, lt, e⟩ => e ▸ h i lt, fun h i lt => h _ ⟨i, lt, rfl⟩⟩

theorem Asks.mono {q : Q} (h : A.Asks O i q) (le : i ≤ t) : A.Asks O t q := h.imp fun _ h => ⟨h.1.trans_le le, h.2⟩

/-- A query that is asked is asked for a first time. -/
theorem Asks.first {q : Q} (h : A.Asks O t q) : ∃ i < t, A.query O i = q ∧ ¬A.Asks O i q := by
  classical
  obtain ⟨lt, e⟩ := Nat.find_spec h
  exact ⟨_, lt, e, fun ⟨j, earlier, e'⟩ => Nat.find_min h earlier ⟨earlier.trans lt, e'⟩⟩

/-! ## Every decision tree is a strategy -/

/-- What is left of a decision tree after a view. -/
def rest (D : QueryAlg Q R α) : List R → QueryAlg Q R α
  | [] => D
  | r :: l => match rest D l with
    | .ret a => .ret a
    | .ask _ k => k r

/-- A tree of depth at most `T` can be followed for exactly `T` steps, with arbitrary queries once it has finished. -/
theorem exists_of_atMost [Nonempty Q] [Nonempty R] {D : QueryAlg Q R α} {T : ℕ} (h : D.AtMost T) :
    ∃ A : Strategy Q R α, ∀ O, A.result O T = D.run O ∧ ∀ q ∈ D.asked O, A.Asks O T q := by
  let A : Strategy Q R α :=
    ⟨fun l => match rest D l with | .ret _ => Classical.arbitrary Q | .ask q _ => q,
      fun l => (rest D l).run fun _ => Classical.arbitrary R⟩
  refine ⟨A, fun O => ?_⟩
  -- What is left after `t` steps has depth at most `T - t`, gives the same output, and asks whatever has not been asked yet.
  have invariant (t : ℕ) : (rest D (A.view O t)).AtMost (T - t) ∧ (rest D (A.view O t)).run O = D.run O ∧
      ∀ q ∈ D.asked O, A.Asks O t q ∨ q ∈ (rest D (A.view O t)).asked O := by
    induction t with
    | zero => exact ⟨h, rfl, fun _ => .inr⟩
    | succ t ih =>
      obtain ⟨few, run, asked⟩ := ih
      rw [view_succ, rest]
      cases now : rest D (A.view O t) with
      | ret a =>
        rw [now] at run asked
        exact ⟨by simp [QueryAlg.AtMost], run, fun q hq => (asked q hq).imp_left (·.mono t.le_succ)⟩
      | ask q k =>
        have hq : A.query O t = q := by simp only [query, A] at now ⊢; rw [now]
        rw [now] at few run asked
        rw [hq]
        refine ⟨?_, run, fun x hx => ?_⟩
        · cases left : T - t with
          | zero => rw [left] at few; exact few.elim
          | succ n => rw [left] at few; rw [show T - (t + 1) = n by omega]; exact few _
        · rcases asked x hx with old | new
          · exact .inl (old.mono t.le_succ)
          · exact (List.mem_cons.1 new).imp_left fun e => ⟨t, t.lt_succ_self, hq.trans e.symm⟩
  obtain ⟨few, run, asked⟩ := invariant T
  change (rest D (A.view O T)).run _ = _ ∧ _
  cases now : rest D (A.view O T) with
  | ret a => rw [now] at run asked; exact ⟨run, fun q hq => (asked q hq).resolve_right (by simp [QueryAlg.asked])⟩
  | ask q k => rw [now, Nat.sub_self] at few; exact few.elim

end Strategy
end ShortCollisions
