import Vrf.Vole.AesHide.Proof.Good
/-! # The simulator with uniform strings: its state from the plain one and strings that are drawn last -/
noncomputable section
namespace Vrf.Vole.Cipher
open Classical Common Nizk Gadget Shape Fintype Finset
open scoped ENNReal
variable {P : Params} {σ : Type} (t ν : ℕ)

abbrev Pad (P : Params) := Ends P → Blk
def padLaw (P : Params) : ℕ → PMF (List (Pad P))
  | 0 => .pure [] | n + 1 => (unif (Pad P)).bind fun p => (padLaw P n).map (p :: ·)
def attach (p : Pad P) (m : (ops P).Made (faker P)) : (ops P).Made (padded P) := ⟨m.σ, m.π, (m.note, p), m.h, m.plan⟩
def withPads (l : List (P.St × Option ((ops P).Made (faker P)))) (ps : List (Pad P)) : List (P.St × Option ((ops P).Made (padded P))) :=
  List.zipWith (fun y p => (y.1, y.2.map (attach p))) l ps
def State.Guessed₂ (u : State P σ) (ps : List (Pad P)) : Prop :=
  ∃ x ∈ u.b.L, (x.1, P.S.cut x.2) ∈ u.asked.flatMap ((system₂ P t).guess (withPads (u.sim t) ps))
/-- The chance that the hidden cells do not fit, less the chance of a right guess. -/
def loss₂ (u : State P σ) (D : Log (V P)) : ℝ≥0∞ :=
  if u.b.stale then 0 else (if u.Stuck then 1 else mean (hiddenAll u.ms) fun l => ind (¬ Apart D l)) -
    mean (padLaw P u.made.length) fun ps => ind (u.Guessed₂ t ps)
variable (P)
def lastErr₂ (N n : ℕ) : ℝ≥0∞ := ν * (n * keys P) / 2 ^ 128 + (ν * N / 2 ^ 128) ^ 2 + n * (N + 2 * n) / 2 ^ 256
end Vrf.Vole.Cipher
