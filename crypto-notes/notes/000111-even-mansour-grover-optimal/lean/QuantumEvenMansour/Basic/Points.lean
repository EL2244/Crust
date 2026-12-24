import Shared.Quantum.Definitions.Queries
import QuantumEvenMansour.Basic.Lengths

/-! # Points, entries and databases

Throughout the proof, `X` is the set of blocks and `ρ` the set of rounds. -/

namespace QuantumEvenMansour
open Equiv Finset
variable {ρ X : Type}

/-- A point is a round, a side (`false` for the inputs and `true` for the outputs) and a block. -/
abbrev Point (ρ X : Type) : Type := ρ × Bool × X

/-- The other point of the entry of `P` that contains `x`. -/
def answer (P : ρ → Perm X) (x : Point ρ X) : X := Shared.Quantum.bothWays (P x.1) x.2

/-- The input or the output of an entry. -/
def side (b : Bool) (e : X × X) : X := if b then e.2 else e.1

/-- The entry that joins the point `x` to the point `y` of the other side. -/
def entry (x : Bool × X) (y : X) : X × X := if x.1 then (y, x.2) else (x.2, y)

/-- A set of entries of one round. -/
abbrev Table (X : Type) : Type := Finset (X × X)

/-- The entries are pairwise disjoint. -/
def IsMatching (I : Table X) : Prop := ∀ e ∈ I, ∀ e' ∈ I, (e.1 = e'.1 ↔ e.2 = e'.2)

instance [DecidableEq X] (I : Table X) : Decidable (IsMatching I) := by unfold IsMatching; infer_instance

/-- The point `x` belongs to an entry. -/
def Recorded (I : Table X) (x : Bool × X) : Prop := ∃ y, entry x y ∈ I

instance [Fintype X] [DecidableEq X] (I : Table X) (x : Bool × X) : Decidable (Recorded I x) := by
  unfold Recorded; infer_instance

/-- The permutation `P` contains every entry of `I`. -/
abbrev Extends (P : Perm X) (I : Table X) : Prop := ∀ e ∈ I, P e.1 = e.2

/-- A set of entries for each round. -/
abbrev Database (ρ X : Type) : Type := ρ → Table X

/-- Each round has at most `t` entries, and they are disjoint. -/
def Bounded (t : ℕ) (I : Database ρ X) : Prop := ∀ c, IsMatching (I c) ∧ #(I c) ≤ t

/-- `t` is safely below √N. -/
def Few (X : Type) [Fintype X] (t : ℕ) : Prop := 100 * (t + 10) ^ 2 ≤ Fintype.card X

theorem IsMatching.mono {I J : Table X} (h : IsMatching I) (sub : J ⊆ I) : IsMatching J :=
  fun e he e' he' => h e (sub he) e' (sub he')

theorem Bounded.mono {s t : ℕ} {I : Database ρ X} (h : Bounded s I) (le : s ≤ t) : Bounded t I :=
  fun c => ⟨(h c).1, (h c).2.trans le⟩

theorem Few.mono [Fintype X] {s t : ℕ} (h : Few X t) (le : s ≤ t) : Few X s :=
  le_trans (by gcongr) h

theorem Few.sq_le [Fintype X] {t : ℕ} (h : Few X t) : t ^ 2 ≤ Fintype.card X :=
  ((Nat.pow_le_pow_left (t.le_add_right 10) 2).trans (Nat.le_mul_of_pos_left _ (by norm_num))).trans h

theorem Few.one_le_bits [Fintype X] {n t : ℕ} (h : Few X t) (size : Fintype.card X = 2 ^ n) : 1 ≤ n :=
  Nat.pos_of_ne_zero fun zero => by simpa [Few, size, zero] using h.mono t.zero_le

theorem recorded_iff {I : Table X} {x : Bool × X} : Recorded I x ↔ ∃ e ∈ I, side x.1 e = x.2 := by
  obtain ⟨_ | _, x⟩ := x <;> simp [Recorded, entry, side]

end QuantumEvenMansour
