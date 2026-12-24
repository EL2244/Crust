import BranchingTimeSpace.Definitions

/-!
# Cutting a program into segments

The trace of an input is the list of nodes at which the segments end. It determines the output, and each segment can
verify its own part of a proposed trace, by running from the node before it.
-/

namespace BranchingTimeSpace

open Finset

variable {ι V : Type}

theorem run_append (a b : List (Layer ι V)) (x : ι → Bit) (v : V) : run (a ++ b) x v = run b x (run a x v) := by
  induction a generalizing v with
  | nil => rfl
  | cons layer a ih => exact ih _

/-- The positions that are read on the way from `v` through the given layers. -/
def reads [DecidableEq ι] : List (Layer ι V) → (ι → Bit) → V → Finset ι
  | [], _, _ => ∅
  | layer :: rest, x, v => insert (layer.query v) (reads rest x (layer.next v (x (layer.query v))))

theorem card_reads_le [DecidableEq ι] (layers : List (Layer ι V)) (x : ι → Bit) (v : V) : #(reads layers x v) ≤ layers.length := by
  induction layers generalizing v with
  | nil => rfl
  | cons layer rest ih => exact (card_insert_le ..).trans (Nat.succ_le_succ (ih _))

/-- A change in bits that are not read goes unnoticed. -/
theorem run_congr [DecidableEq ι] {layers : List (Layer ι V)} {x y : ι → Bit} {v : V} (agree : ∀ q ∈ reads layers x v, y q = x q) :
    run layers y v = run layers x v ∧ reads layers y v = reads layers x v := by
  induction layers generalizing v with
  | nil => exact ⟨rfl, rfl⟩
  | cons layer rest ih =>
    simp only [run, reads, agree _ (mem_insert_self ..), ih fun q h => agree q (mem_insert_of_mem h), and_self]

namespace Program

variable (P : Program ι) (h : ℕ) {r : ℕ}

/-- Segment number `s`, when segments have `h` steps. Those at the end may be shorter, or empty. -/
def segment (s : ℕ) : List (Layer ι (Fin P.width)) := (P.layers.drop (s * h)).take h

/-- The node reached after `s` segments. -/
def nodeAfter (x : ι → Bit) (s : ℕ) : Fin P.width := run (P.layers.take (s * h)) x P.start

/-- The nodes at which the first `r` segments end. -/
def trace (r : ℕ) (x : ι → Bit) : Fin r → Fin P.width := fun s => P.nodeAfter h x (s + 1)

/-- The node at which segment `s` begins, according to a proposed trace `ν`. -/
def entry (ν : Fin r → Fin P.width) : Fin (r + 1) → Fin P.width := Fin.cons P.start ν

theorem nodeAfter_succ (x : ι → Bit) (s : ℕ) : P.nodeAfter h x (s + 1) = run (P.segment h s) x (P.nodeAfter h x s) := by
  rw [nodeAfter, Nat.succ_mul, List.take_add, run_append]
  rfl

theorem entry_trace (x : ι → Bit) (s : Fin (r + 1)) : P.entry (P.trace h r x) s = P.nodeAfter h x s := by
  cases s using Fin.cases <;> simp [entry, trace, nodeAfter, run]

/-- The segments can verify a trace without consulting each other. -/
theorem trace_eq_iff (x : ι → Bit) (ν : Fin r → Fin P.width) :
    P.trace h r x = ν ↔ ∀ s : Fin r, run (P.segment h s) x (P.entry ν s.castSucc) = ν s := by
  refine ⟨by rintro rfl s; rw [entry_trace]; exact (P.nodeAfter_succ h x s).symm, fun verified => ?_⟩
  have entries (s : Fin (r + 1)) : P.nodeAfter h x s = P.entry ν s := by
    induction s using Fin.induction with
    | zero => simp [entry, nodeAfter, run]
    | succ s ih => exact (P.nodeAfter_succ h x s).trans (ih ▸ verified s)
  exact funext fun s => entries s.succ

/-- The trace determines the output. -/
theorem eval_eq (covers : P.layers.length ≤ r * h) (x : ι → Bit) :
    P.eval x = P.output (P.entry (P.trace h r x) (Fin.last r)) := by
  rw [entry_trace, nodeAfter, Fin.val_last, List.take_of_length_le covers, eval]

end Program

end BranchingTimeSpace
