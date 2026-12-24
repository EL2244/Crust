import SemiHonest.Background.Tables

/-!
# Eve's notes, and the weights of views

Eve keeps a set of candidates for the view of each party, weighs them, and treats the two views as independent
(Definition 9.4). That is right for the pairs of views that do not interfere. The *potential* is the total weight of the pairs,
less a heavy fine for those that do.
-/

noncomputable section
namespace SemiHonest.Short
open Classical Finset

/-- What Eve has written down. A point is *public* if the table has its answer. Otherwise it is *deferred* if it has a group,
and *free* if not. -/
structure Notes (Z : Type) where
  table : Table Z Bool
  /-- The set `K(z)` that she chose when she deferred `z`. -/
  group : Z → Option (Finset Z)
  /-- In the current phase she has discarded the receiver's candidates that queried one of these points. -/
  banned : Finset Z

/-- A view consists of an input, a tape, and a table of queries and answers. -/
abbrev View (Z I S : Type) := (I × S) × Table Z Bool

variable {Z I S : Type}

namespace Notes
variable (τ : Notes Z)

def Free (z : Z) : Prop := τ.table z = none ∧ τ.group z = none

/-- The point `z`, together with its group if it has one. -/
def reach (z : Z) : Finset Z := insert z ((τ.group z).getD ∅)

/-- A party that has queried the points `d` covers `z`. -/
def Covers (d : Finset Z) (z : Z) : Prop := τ.table z = none ∧ ∃ z' ∈ τ.reach z, z' ∈ d

/-- Two parties interfere if they cover the same point. -/
def Interfere (d d' : Finset Z) : Prop := ∃ z, τ.Covers d z ∧ τ.Covers d' z

/-- The number of points that are no longer free. -/
def spent [Fintype Z] : ℕ := #{z | ¬τ.Free z}

end Notes

/-- The candidates for one party's view. Each has the probability of its input and tape, and every other view has 0. -/
@[ext] structure Side (Z I S : Type) where
  prior : View Z I S → ℝ
  prior_nonneg : ∀ u, 0 ≤ prior u

/-- Eve's thresholds, with `q ≪ p ≪ β ≪ r`. -/
structure Params where
  /-- A free point is heavy if the sender has queried it with probability above `q`. -/
  q : ℝ
  /-- A heavy point is deferred if the receiver has queried it with probability above `p`. -/
  p : ℝ
  /-- Eve gives up if her beliefs about the receiver drift by more than `β`. -/
  β : ℝ
  /-- A deferred point is released once the sender covers it with probability above `r`. -/
  r : ℝ
  /-- The number of free points that a phase may use up. -/
  quota : ℕ
  /-- The number of steps in a phase. -/
  steps : ℕ

/-- The thresholds suit parties with `k` queries and `L` inputs, and an error `γ` in each phase. -/
structure Params.Suit (c : Params) (k L : ℕ) (γ : ℝ) : Prop where
  one_le : 1 ≤ k
  γ_le : γ ≤ 1 / 2
  r_eq : c.r = 1 / (4 * k)
  q_pos : 0 < c.q
  q_le : c.q ≤ c.p
  p_le : c.p ≤ c.β
  β_small : 100 * k ^ 4 * c.β ≤ γ
  inputs_small : L * c.β ≤ γ
  p_small : 100 * k ^ 2 * c.p ≤ γ * c.β ^ 2
  quota_large : 100 * k ≤ γ * c.q * c.quota

variable [Fintype Z]

namespace Side
variable (A : Side Z I S)

/-- **Definition 9.4.** The weight of a view: the probability of its input, its tape and its answers, given the table `σ`. -/
def weight (σ : Table Z Bool) (u : View Z I S) : ℝ := A.prior u * σ.law.pr u.2.Agrees

/-- Discard the candidates that queried a point of `banned`. -/
def without (banned : Finset Z) : Side Z I S where
  prior u := if ∃ z ∈ banned, z ∈ u.2.dom then 0 else A.prior u
  prior_nonneg u := ite_nonneg le_rfl (A.prior_nonneg u)

def QueriesAtMost (k : ℕ) : Prop := ∀ u, A.prior u ≠ 0 → #u.2.dom ≤ k

variable [Fintype I] [Fintype S]

/-- The weight of the candidates that have the property `E`. -/
def mass (σ : Table Z Bool) (E : View Z I S → Prop) : ℝ := ∑ u, if E u then A.weight σ u else 0

def total (σ : Table Z Bool) : ℝ := ∑ u, A.weight σ u

/-- A random candidate covers each free point with probability at most `q`, and each deferred point with probability at most
`r`. -/
def Light (c : Params) (τ : Notes Z) : Prop :=
  ∀ z, A.mass τ.table (τ.Covers ·.2.dom z) ≤ (if τ.group z = none then c.q else c.r) * A.total τ.table

end Side

/-- The total weight of the pairs of candidates, less `1 / r` times the weight of the pairs that interfere. -/
def potential [Fintype I] [Fintype S] (c : Params) (A B : Side Z I S) (τ : Notes Z) : ℝ :=
  ∑ u, ∑ v, A.weight τ.table u * B.weight τ.table v * (1 - if τ.Interfere u.2.dom v.2.dom then 1 / c.r else 0)

/-- A learning phase starts just after a message. -/
structure Phase (Z I S : Type) where
  params : Params
  start : Notes Z
  sender : Side Z I S
  receiver : Side Z I S

namespace Phase
variable [Fintype I] [Fintype S] (ph : Phase Z I S)

/-- What holds at the start of every phase (Lemma 9.5(c)). -/
structure Ready (k : ℕ) (γ : ℝ) : Prop where
  suit : ph.params.Suit k (Fintype.card I) γ
  sender_few : ph.sender.QueriesAtMost k
  receiver_few : ph.receiver.QueriesAtMost k
  light : ph.receiver.Light ph.params ph.start

/-- The phase has done its job if it ends with the notes `τ`: no point is heavy for the sender, Eve has learned next to nothing
about the receiver's input, and she has kept to her quota. -/
structure Succeeds (τ : Notes Z) : Prop where
  light : ph.sender.Light ph.params τ
  input : ∀ y, (ph.receiver.without τ.banned).mass τ.table (·.1.1 = y) ≤
    ph.receiver.mass ph.start.table (·.1.1 = y) + ph.params.β * ph.receiver.total ph.start.table
  quota : τ.spent ≤ ph.start.spent + ph.params.quota

end Phase
end SemiHonest.Short
