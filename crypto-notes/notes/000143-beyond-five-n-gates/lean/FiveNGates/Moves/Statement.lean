import FiveNGates.RandomCuts.Regions

/-!
# What the moves achieve: the statement of Lemma 9.6

A party gains from holding an XOR gate, since two wires go in and one comes out. At a fork it is the other way around.
The regions of the full cut are the two color classes, with some small clusters of XOR gates and forks added or removed.
-/

noncomputable section

namespace FiveNGates

open Finset

/-- The sets `X`, `C` and `O` of the paper. The AND gates are among the others. -/
inductive Kind
  | xor | fork | other
  deriving DecidableEq

/-- The sign `σ`: wires in minus wires out, at a gate or a fork. -/
def Kind.sign : Kind → ℝ
  | fork => -1
  | _ => 1

/-- The bound `ν` on the cut probability of the rule. -/
def cutRate : ℝ := 0.08012
/-- The probability `s₊` or `s₋` that a vertex is the center of a selected star of a given color. -/
def starRate (color : Bool) : ℝ := if color then 0.00094 else 0.00075
/-- The probability `s* = s₊ + s₋` that an edge is a selected pair of a given color. -/
def pairRate : ℝ := 0.00169
/-- The fraction `P = ν / 2 - s*` of the saving that compression will realize. -/
def sendRate : ℝ := 0.03837

variable {V E : Type} [Fintype V] [Fintype E] {k : ℝ}

/-- The number `P_uv` that the count charges for a wire from `u` to `v`, along an edge that is cut with probability at
most `c`. -/
def RandomRegions.charge (X : RandomRegions V k) (ς : Bool) (c : ℝ) (u v : V) : ℝ := (c + X.holds ς u - X.holds ς v) / 2

/-- Lemma 9.6 (a), (b) and (c), for party `ς`, whose color has probability `ρ`. -/
structure RandomRegions.IsMoved (X : RandomRegions V k) (G : Multigraph V E) (kind : V → Kind) (ς : Bool) (ρ : ℝ)
    (c : E → ℝ) : Prop where
  le_rho : 0.49999 ≤ ρ
  /-- (a) The charge covers the chance of sending. -/
  sends_le : ∀ e, X.sends ς (G.tail e) (G.head e) ≤ X.charge ς (c e) (G.tail e) (G.head e)
  /-- (b) The moves are rare, and leave the other vertices alone. -/
  le_holds : ∀ v, ρ - 3 * pairRate ≤ X.holds ς v
  holds_other : ∀ v, kind v = .other → X.holds ς v = ρ
  le_cut : ∀ e, 2 * sendRate ≤ c e
  le_charge : ∀ e, kind (G.tail e) = .other ∨ kind (G.head e) = .other →
    sendRate ≤ X.charge ς (c e) (G.tail e) (G.head e)
  /-- (c) What the moves gain. -/
  gain :
    (3 * starRate (!ς) - starRate ς) * ∑ v, ind (kind v = .xor) +
      (3 * starRate ς - starRate (!ς)) * ∑ v, ind (kind v = .fork) -
      pairRate * ∑ e, ind (kind (G.tail e) = .other ↔ kind (G.head e) ≠ .other) ≤
        ∑ v, (kind v).sign * (X.holds ς v - ρ) + ∑ e, (cutRate - c e)

/-- Every cubic multigraph with three kinds of vertex has such regions, which overlap only in XOR gates and forks. -/
def HasMovedRegions (k : ℝ) : Prop :=
  ∀ (V E : Type) [Fintype V] [Fintype E] (G : Multigraph V E), G.IsRegularOfDegree 3 → ∀ kind : V → Kind,
    ∃ X : RandomRegions V k, (∀ R ∈ X.law.support, ∀ v, kind v = .other → ∃ ς, v ∉ R ς) ∧
      ∀ ς, ∃ ρ c, X.IsMoved G kind ς ρ c

end FiveNGates
