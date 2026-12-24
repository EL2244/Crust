import Mathlib
/-! # Constraints in rounds

What the proof system proves, with no commitment in sight. The variables are the bits of a witness (W) and pads (P), which are
uniform elements of K that the prover does not choose. The plain case has no pad, no message and no further round. -/
noncomputable section
namespace Vrf.Vole
open Classical Polynomial

abbrev F2 := ZMod 2
abbrev Bits (ι : Type) := ι → F2
/-- φ has degree at most d on every line. Polynomials of total degree at most d do. -/
def LineDeg {K ι : Type} [Field K] (d : ℕ) (φ : (ι → K) → K) : Prop :=
  ∀ w v, ∃ p : K[X], p.natDegree ≤ d ∧ ∀ t, φ (w + t • v) = p.eval t
/-- Bits and pads as one point over K. -/
def up {K W P : Type} [Field K] [Algebra F2 K] (w : Bits W) (u : P → K) : W ⊕ P → K :=
  Sum.elim (fun k => algebraMap F2 K (w k)) u

/-- St is what the hashes cover. A message of M0 goes with the first message. A challenge of Ch comes with the first challenge
and its answer in Msg with the second message, and `more` such pairs follow, the newest first in the list. The quadratic
constraints go into the line check and the others into the degree check. -/
structure Rel (K W P : Type) where
  (St M0 Ch Msg NQ NH : Type) (more : ℕ)
  [finQ : Fintype NQ] [finH : Fintype NH] [finC : Fintype Ch] [neC : Nonempty Ch]
  quad : St → M0 → NQ → (W ⊕ P → K) → K
  high : St → M0 → List (Ch × Msg) → NH → (W ⊕ P → K) → K
attribute [instance] Rel.finQ Rel.finH Rel.finC Rel.neC
namespace Rel
variable {K W P : Type} [Field K] [Algebra F2 K] (R : Rel K W P)
structure Graded (d : ℕ) : Prop where
  quad : ∀ s m k, LineDeg 2 (R.quad s m k)
  high : ∀ s m l k, LineDeg d (R.high s m l k)
/-- The prover's further messages: the first, and one for each list of challenges so far (the newest first), given the pads. -/
abbrev Say := R.M0 × ((P → K) → List R.Ch → R.Msg)
def said (a : List R.Ch → R.Msg) : List R.Ch → List (R.Ch × R.Msg)
  | [] => []
  | c :: l => (c, a (c :: l)) :: said a l
/-- The string w meets all constraints, with these messages, on all pads and challenges. -/
def Holds (x : R.St × R.Say) (w : Bits W) : Prop := ∀ u, (∀ k, R.quad x.1 x.2.1 k (up w u) = 0) ∧
  ∀ l : List R.Ch, l.length = R.more + 1 → ∀ k, R.high x.1 x.2.1 (R.said (x.2.2 u) l) k (up w u) = 0

/-- Soundness round by round. The point x ranges over all of K, and not over bits alone. A doomed transcript stays doomed,
whatever the message, but for a share ε of the challenges, and at the end it fails a constraint. -/
structure Doom (ε : ℝ) where
  doomed : R.St → R.M0 → (W ⊕ P → K) → List (R.Ch × R.Msg) → Prop
  step : ∀ s m x l, doomed s m x l → 0 < l.length → l.length ≤ R.more →
    (Nat.card {c // ∃ a, ¬ doomed s m x ((c, a) :: l)} : ℝ) ≤ ε * Fintype.card R.Ch
  last : ∀ s m x l, doomed s m x l → l.length = R.more + 1 → ∃ k, R.high s m l k x ≠ 0
variable {R} {ε : ℝ} (D : R.Doom ε)
/-- The point x is no witness beside the message m, the first challenge c and its answer a: it fails a quadratic constraint,
or is doomed. -/
def Doom.Fails (s : R.St) (m : R.M0) (c : R.Ch) (a : R.Msg) (x : W ⊕ P → K) : Prop :=
  (∃ k, R.quad s m k x ≠ 0) ∨ D.doomed s m x [(c, a)]
/-- The statement is false: beside these messages, every point fails. -/
def Doom.False (s : R.St) (m : R.M0) (a : R.Msg) : Prop := ∀ c x, D.Fails s m c a x
variable (R)
/-- A point that meets all constraints is a string of bits on W. -/
def Boolean : Prop := ∀ s m l x, (∀ k, R.quad s m k x = 0) → (∀ k, R.high s m l k x = 0) → ∀ i, x (.inl i) ^ 2 = x (.inl i)
end Rel

/-- The plain case: a list of quadratic constraints and a list of others for each statement. -/
def plain {K W St NQ NH : Type} [Fintype NQ] [Fintype NH] (quad : St → NQ → (W → K) → K) (high : St → NH → (W → K) → K) :
    Rel K W Empty where
  St := St
  M0 := Unit
  Ch := Unit
  Msg := Unit
  NQ := NQ
  NH := NH
  more := 0
  quad s _ k x := quad s k (x ∘ .inl)
  high s _ _ k x := high s k (x ∘ .inl)
end Vrf.Vole
