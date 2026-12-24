import BackdooredHashes.Parameters
import BackdooredHashes.OneBit.Model
import BackdooredHashes.Information.Extrinsic
import Shared.Cryptography.Ideal.Basic

/-!
# The simulator

This is the simulator of Section 6.1. It keeps a rectangle `X × Y` of candidate tables, and answers a question from a
random candidate. Then it fixes positions for as long as one is predictable, erasing a few bits as it goes.

Unlike the paper's, it never aborts. When its budget is spent it stops fixing, and when no candidate pair has the right
XOR at a position it draws the pair without that condition. It also reads the oracle at every position that it fixes,
even where it then erases a bit.
-/

noncomputable section
namespace BackdooredHashes
open Cryptography

/-- The simulator's state. -/
structure State (I : Type) where
  /-- A random candidate for the first table. -/
  X : Source I
  /-- A random candidate for the second table. -/
  Y : Source I
  /-- The free positions. -/
  U : Finset I
  /-- How many more queries the simulator may make. -/
  budget : ℕ

/-- What a position is fixed to: a bit or an erasure for each of the two tables. -/
abbrev Symbols := Option Bit × Option Bit

variable {I : Type} (P : Parameters)

namespace State
variable (σ : State I)

/-- A random pair of candidates from the rectangle. -/
def pairs : Law ((I → Bit) × (I → Bit)) := σ.X.prod σ.Y

/-- **Step 1.** Try the question on a random candidate, and discard the candidates that disagree with the answer. -/
def answer : Question I → Law (Bit × State I)
  | .aboutX f => σ.X.map fun x => (f x, { σ with X := σ.X.cond (f · = f x) })
  | .aboutY f => σ.Y.map fun y => (f y, { σ with Y := σ.Y.cond (f · = f y) })

/-- The simulator's choice of symbols for position `j`, where the random oracle has the bit `b`. It erases each of the
two with probability `η`, and if it erases neither, it makes their XOR equal to `b`. -/
def choice (j : I) (b : Bit) : Law Symbols :=
  (coin P.η).bind fun eraseX => (coin P.η).bind fun eraseY =>
    (if eraseX || eraseY then σ.pairs else σ.pairs.cond fun t => t.1 j + t.2 j = b).map fun t =>
      (if eraseX then none else some (t.1 j), if eraseY then none else some (t.2 j))

variable [DecidableEq I]

/-- Fix position `j` to the symbols `s`. -/
def fix (j : I) (s : Symbols) : State I := ⟨restrict σ.X j s.1, restrict σ.Y j s.2, σ.U.erase j, σ.budget - 1⟩

variable [Fintype I]

/-- The free positions at which a bit can be predicted from the rest of its table, even after random erasures. -/
def predictable : Finset I := σ.U.filter fun j => P.θ < max (extrinsic P.η σ.X σ.U j) (extrinsic P.η σ.Y σ.U j)

/-- The position to be fixed next, if there is one. -/
def next : Option I := if σ.budget = 0 then none else (σ.predictable P).toList.head?

variable {P σ} {j : I}

theorem of_next_eq_some (h : σ.next P = some j) :
    σ.budget ≠ 0 ∧ j ∈ σ.U ∧ P.θ < max (extrinsic P.η σ.X σ.U j) (extrinsic P.η σ.Y σ.U j) := by
  rw [next] at h
  split_ifs at h with spent
  exact ⟨spent, Finset.mem_filter.1 (Finset.mem_toList.1 (List.mem_of_head? h))⟩

theorem mem_of_next (h : σ.next P = some j) : j ∈ σ.U := (of_next_eq_some h).2.1

/-- Unless the budget is spent, a round ends with no predictable bit in either table. -/
theorem of_next_eq_none (h : σ.next P = none) (left : σ.budget ≠ 0) (hj : j ∈ σ.U) :
    extrinsic P.η σ.X σ.U j ≤ P.θ ∧ extrinsic P.η σ.Y σ.U j ≤ P.θ := by
  rw [next, ite_eq_right left, List.head?_eq_none_iff, Finset.toList_eq_nil] at h
  exact max_le_iff.1 (not_lt.1 (Finset.filter_eq_empty_iff.1 h hj))

theorem card_fix_lt (h : σ.next P = some j) (s : Symbols) : (σ.fix j s).U.card < σ.U.card :=
  Finset.card_erase_lt_of_mem (mem_of_next h)

/-- Induction along a chain reaction, from its end. -/
theorem chain_induction (P : Parameters) {motive : State I → Prop} (ended : ∀ σ, σ.next P = none → motive σ)
    (fixing : ∀ σ j, σ.next P = some j → (∀ s, motive (σ.fix j s)) → motive σ) (σ : State I) : motive σ :=
  match h : σ.next P with
  | none => ended σ h
  | some j => fixing σ j h fun s => chain_induction P ended fixing (σ.fix j s)
termination_by σ.U.card
decreasing_by exact card_fix_lt h s

end State

/-- The randomized algorithm that reads bit `j` of the oracle, and then goes on as `k` says. -/
def readThen {α : Type} (j : I) (k : Bit → Law (QueryAlg I Bit α)) : Law (QueryAlg I Bit α) := (Law.pi k).map (.ask j)

variable [Fintype I] [DecidableEq I]

/-- **Step 2**, the chain reaction. While there is a predictable position, read the oracle there and fix it. -/
def settle (σ : State I) : Law (QueryAlg I Bit (State I)) :=
  match _h : σ.next P with
  | none => Law.pure (.ret σ)
  | some j => readThen j fun b => (σ.choice P j b).bind fun s => settle (σ.fix j s)
termination_by σ.U.card
decreasing_by exact State.card_fix_lt _h s

section
variable {P} {σ : State I} {j : I}

theorem settle_of_none (h : σ.next P = none) : settle P σ = Law.pure (.ret σ) := by
  rw [settle]; split <;> simp_all

theorem settle_of_some (h : σ.next P = some j) :
    settle P σ = readThen j fun b => (σ.choice P j b).bind fun s => settle P (σ.fix j s) := by
  rw [settle]; split <;> simp_all

end

/-- Each query of the chain reaction is paid for out of the budget. -/
theorem settle_pays (σ : State I) (z : I → Bit) :
    ∀ A ∈ (settle P σ).support, (A.asked z).length + (A.run z).budget ≤ σ.budget := by
  induction σ using State.chain_induction (I := I) P with
  | ended σ h => simp [settle_of_none h]
  | fixing σ j h ih =>
    intro A hA
    rw [settle_of_some h] at hA
    obtain ⟨k, hk, rfl⟩ := Law.mem_support_map.1 hA
    obtain ⟨s, -, hs⟩ := Law.mem_support_bind.1 (Law.mem_support_pi.1 hk (z j))
    have rest : _ ≤ σ.budget - 1 := ih s _ hs
    have left := (State.of_next_eq_some h).1
    rw [QueryAlg.asked_ask, QueryAlg.run_ask, List.length_cons]
    omega

/-- **The simulator.** A round is an answer, followed by the chain reaction that it sets off. -/
def simulator : BitSimulator I (State I) where
  step σ f := (σ.answer f).bind fun a => (settle P a.2).map fun A => A.map (a.1, ·)
  budget := State.budget
  pays σ f A hA z := by
    obtain ⟨a, ha, hA⟩ := Law.mem_support_bind.1 hA
    obtain ⟨B, hB, rfl⟩ := Law.mem_support_map.1 hA
    have same : a.2.budget = σ.budget := by cases f <;> obtain ⟨x, -, rfl⟩ := Law.mem_support_map.1 ha <;> rfl
    simpa [same] using settle_pays P a.2 z B hB

/-- At the start all tables are candidates, and all positions are free. -/
def initial : State I := ⟨unif _, unif _, Finset.univ, P.T⟩

end BackdooredHashes
