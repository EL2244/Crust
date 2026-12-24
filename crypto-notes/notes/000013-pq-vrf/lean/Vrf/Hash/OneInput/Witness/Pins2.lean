import Vrf.Hash.OneInput.Statement
/-! # Pins: the game of two proofs, and good shapes -/
noncomputable section
namespace Vrf.Hash.OneInput.Witness
open Classical Common Vrf.Core
/-- The game is won by two different proofs that both verify, whether or not their outputs differ. -/
def TwoProofs : Prop := ∀ (Q : Type) (R : Q → Type) (V : Verifier Q R) (E : Env Q R) A, twice V E A = E.Pr do
  let (c, p) ← A (); let v ← V.verify c.1 c.2.1 c.2.2; let w ← V.verify c.1 c.2.1 p
  pure (v ≠ none ∧ w ≠ none ∧ c.2.2 ≠ p)
theorem twoProofs : TwoProofs := fun _ _ _ _ _ => rfl
/-- A good shape meets these limits and no others. -/
def Good : Prop := ∀ (Msg : Type) (s : Shape Msg), s.Ok ↔ s.h ≤ 27 ∧ 0 < s.v ∧ s.v ≤ 32 ∧ s.top ≤ 65536 ∧ s.tries < 2 ^ 32 ∧ 0 < s.sum ∧
  ((16 ≤ s.n ∧ Function.Injective s.read ∧ ∀ m, s.given m = none) ∨
    s.tries = 0 ∧ Function.Injective s.given ∧ ∀ m, ∃ d ∈ s.given m, ∑ i, (d i : ℕ) = s.sum)
theorem good : Good := fun _ _ => ⟨fun ⟨a, b, c, d, e, f, g⟩ => ⟨a, b, c, d, e, f, g⟩, fun ⟨a, b, c, d, e, f, g⟩ => ⟨a, b, c, d, e, f, g⟩⟩
end Vrf.Hash.OneInput.Witness
