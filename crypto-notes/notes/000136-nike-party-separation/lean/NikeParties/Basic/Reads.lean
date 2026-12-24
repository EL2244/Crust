import NikeParties.Definitions
import NikeParties.Basic.Product
import Shared.Cryptography.Ideal.Simulation

/-!
# What an algorithm knows about the oracle (Section 5.3)

Different queries can return the same secret, so we record the points that an algorithm reads and not its queries.
-/

noncomputable section

namespace NikeParties

open Cryptography (QueryAlg)
open Cryptography.QueryAlg

variable {α β : Type} {T T' : Table} {n : ℕ}

/-- A partial oracle, as a list of points with their values. -/
abbrev View : Type := List (Point × Word)

/-- How the oracle answers a query by looking up points. A query for a secret reads the private key first. -/
def Query.lookUp : Query → QueryAlg Point Word Word
  | .pub x => query (.g x)
  | .key x Y => ask (.g x) fun y => query (.f (insert y Y))

@[simp] theorem Query.run_lookUp (q : Query) : q.lookUp.run T = T.answer q := by cases q <;> rfl

/-- The algorithm `A`, seen as one that looks up points. -/
def byPoints (A : Alg α) : QueryAlg Point Word α := A.subst Query.lookUp

@[simp] theorem run_byPoints (A : Alg α) : (byPoints A).run T = A.run T.answer := by
  simp only [byPoints, run_subst, Query.run_lookUp]

theorem atMost_byPoints {A : Alg α} (h : A.AtMost n) : (byPoints A).AtMost (n * 2) :=
  h.subst fun q => by cases q <;> simp [Query.lookUp, query]

/-- The points that `A` reads (Definition 5.5). -/
def reads (A : Alg α) (T : Table) : Finset Point := ((byPoints A).asked T).toFinset

theorem mem_reads {A : Alg α} {p : Point} : p ∈ reads A T ↔ ∃ q ∈ A.asked T.answer, p ∈ q.lookUp.asked T := by
  simp only [reads, byPoints, asked_subst, Query.run_lookUp, List.mem_toFinset, List.mem_flatMap]

@[simp] theorem reads_ret (a : α) : reads (ret a) T = ∅ := rfl

@[simp] theorem reads_pub (x : Word) (next : Word → Alg α) :
    reads (ask (.pub x) next) T = insert (.g x) (reads (next (T (.g x))) T) := List.toFinset_cons

@[simp] theorem reads_key (x : Word) (Y : Finset Word) (next : Word → Alg α) :
    reads (ask (.key x Y) next) T =
      insert (.g x) (insert (.f (insert (T (.g x)) Y)) (reads (next (T.answer (.key x Y))) T)) :=
  List.toFinset_cons.trans (congrArg _ List.toFinset_cons)

@[simp] theorem reads_bind (A : Alg α) (B : α → Alg β) :
    reads (A.bind B) T = reads A T ∪ reads (B (A.run T.answer)) T := by
  ext p
  simp only [Finset.mem_union, mem_reads, asked_bind, List.mem_append, or_and_right, exists_or]

@[simp] theorem reads_map (A : Alg α) (g : α → β) : reads (A.map g) T = reads A T := by
  simp [QueryAlg.map]

theorem card_reads_le {A : Alg α} (h : A.AtMost n) (T : Table) : (reads A T).card ≤ n * 2 :=
  (atMost_byPoints h).card_le T

theorem run_of_reads {A : Alg α} (h : ∀ p ∈ reads A T, T' p = T p) : A.run T'.answer = A.run T.answer := by
  simpa using run_congr (A := byPoints A) fun p hp => h p (List.mem_toFinset.2 hp)

theorem reads_of_reads {A : Alg α} (h : ∀ p ∈ reads A T, T' p = T p) : reads A T' = reads A T :=
  congrArg List.toFinset (asked_congr fun p hp => h p (List.mem_toFinset.2 hp))

theorem isStoppingSet_reads (A : Alg α) : IsStoppingSet fun T : Table => (reads A T : Set Point) :=
  fun _ _ h => congrArg _ (reads_of_reads h)

/-- Whoever reads a set has read a private key for it (Definition 5.6). -/
theorem exists_key_of_mem_reads {A : Alg α} {Y : Finset Word} (h : .f Y ∈ reads A T) :
    ∃ x, .g x ∈ reads A T ∧ T (.g x) ∈ Y := by
  obtain ⟨x | ⟨x, Y'⟩, hq, h⟩ := mem_reads.1 h
  · simp [Query.lookUp] at h
  · obtain rfl : Y = insert (T (.g x)) Y' := by simpa [Query.lookUp] using h
    exact ⟨x, mem_reads.2 ⟨_, hq, by simp [Query.lookUp]⟩, Finset.mem_insert_self ..⟩

/-! ## Recording a run -/

/-- Run `A`, and output the points that it reads with their values. -/
def record : Alg α → Alg View
  | ret _ => ret []
  | ask (.pub x) next => ask (.pub x) fun y => (record (next y)).map ((.g x, y) :: ·)
  | ask (.key x Y) next => ask (.pub x) fun y => ask (.key x Y) fun w =>
      (record (next w)).map ((.g x, y) :: (.f (insert y Y), w) :: ·)

theorem run_record (A : Alg α) : (record A).run T.answer = (byPoints A).trace T := by
  induction A with
  | ret => rfl
  | ask q next ih => cases q <;> simp only [record, run_ask, run_map, ih] <;> rfl

theorem mem_run_record {A : Alg α} {p : Point} {w : Word} :
    (p, w) ∈ (record A).run T.answer ↔ p ∈ reads A T ∧ T p = w := by
  rw [run_record, mem_trace, reads, List.mem_toFinset]

@[simp] theorem reads_record (A : Alg α) : reads (record A) T = reads A T := by
  induction A with
  | ret => rfl
  | ask q next ih => cases q <;> simp [record, ih]

theorem atMost_record {A : Alg α} (h : A.AtMost n) : (record A).AtMost (2 * n) := by
  induction A generalizing n with
  | ret => exact atMost_ret _
  | ask q next ih =>
    obtain _ | n := n
    · exact h.elim
    · cases q
      · exact atMost_ask_succ.2 fun y => ((ih y (h y)).map _).mono (Nat.le_succ _)
      · exact atMost_ask_succ.2 fun y => atMost_ask_succ.2 fun w => (ih w (h w)).map _

/-! ## Running several algorithms -/

/-- Run each of the algorithms `A i`. -/
def each : {n : ℕ} → (Fin n → Alg α) → Alg (Fin n → α)
  | 0, _ => ret Fin.elim0
  | _ + 1, A => (A 0).bind fun a => (each fun i => A i.succ).map fun rest => Fin.cons a rest

@[simp] theorem run_each (A : Fin n → Alg α) (O : Query → Word) : (each A).run O = fun i => (A i).run O := by
  induction n with
  | zero => exact funext fun i => i.elim0
  | succ n ih => exact funext fun i => by cases i using Fin.cases <;> simp [each, ih]

@[simp] theorem mem_reads_each {A : Fin n → Alg α} {p : Point} : p ∈ reads (each A) T ↔ ∃ i, p ∈ reads (A i) T := by
  induction n with
  | zero => simp [each]
  | succ n ih => simp [each, ih, Fin.exists_fin_succ]

theorem atMost_each {A : Fin n → Alg α} {q : Fin n → ℕ} (h : ∀ i, (A i).AtMost (q i)) : (each A).AtMost (∑ i, q i) := by
  induction n with
  | zero => exact atMost_ret _
  | succ n ih => exact Fin.sum_univ_succ q ▸ (h 0).bind fun _ => (ih fun i => h i.succ).map _

theorem atMost_each_const {A : Fin n → Alg α} {q : ℕ} (h : ∀ i, (A i).AtMost q) : (each A).AtMost (n * q) := by
  simpa using atMost_each h

end NikeParties
