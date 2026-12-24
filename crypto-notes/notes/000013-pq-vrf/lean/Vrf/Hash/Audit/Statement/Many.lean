import Vrf.Hash.Audit.Statement
/-! # Many registrations, for classical queries (section 5 of the proofs of d-hash) -/
noncomputable section
namespace Vrf.Hash.Audit
open Classical Common Quantum Vrf.Core
variable {X Msg : Type} {k : Kind} (H : Pt k Half Msg → Prog X (Nodes X) Node)

/-- The registrar answers each message with a new salt from ν, and keeps the keys, newest first. The owner's last word names
a key by its place in that list, and shows two proofs, which `win` judges under that key. -/
def registry (ν : PMF Half) (win : k.Key Half → Fork k → Prog X (Nodes X) Prop) :
    Code Unit (Desk X k Half) (ℕ × Fork k) Unit (Nodes X) Prop where
  σ := List (k.Key Half)
  first _ := pure ((), [])
  host | .inl x, l => (·, l) <$> call x
       | .inr m, l => do let salt ← sample ν; (fun pk => (salt, pk :: l)) <$> audit H m.1 m.2 salt
  last f l := l[f.1]?.elim (pure False) (win · f.2)
/-- The second case: the narrow tree accepts both proofs, which differ in the head or in the path. -/
def twoWays (pk : k.Key Half) (f : Fork k) : Prog X (Nodes X) Prop := do
  let y ← head H pk.1 f.1 f.2.1.1; let y' ← head H pk.1 f.1 f.2.2.1
  let u ← accepts (th H pk.2.1) join k.h pk.2.2 f.1.1 (y, f.2.1.2)
  let u' ← accepts (th H pk.2.1) join k.h pk.2.2 f.1.1 (y', f.2.2.2)
  pure (u ∧ u' ∧ (y, f.2.1.2) ≠ (y', f.2.2.2))
/-- The chance of a win against one of the audited keys. -/
def among (E : Env X (Nodes X)) (win : k.Key Half → Fork k → Prog X (Nodes X) Prop) (A : Owner X k Half (ℕ × Fork k))
    (ν := unif Half) : ℝ := E.Pr ((registry H ν win).run A ())
/-- An owner makes q hashes and n registrations, in any order. The registrar's hashes lie under the salt it has just drawn,
one at each address, and are not counted. N adds the checks of the two proofs. A fork may also be a collision below the heads. -/
def Many : Prop := ∀ (X Msg : Type) k (e : Pt k Half Msg ↪ X) A (q n : ℕ),
  Law.Calls Sum.isLeft (A ()) q → Law.Calls Sum.isRight (A ()) n →
  let N : ℝ := q + 2 * (k.L + k.h + 1); let b := N / 2 ^ 128 + n ^ 2 / 2 ^ 129 + 3 * n * q / 2 ^ 192
  among (oracle e) (rom X) (twoWays (oracle e)) A ≤ b ∧ among (oracle e) (rom X) (forked (oracle e)) A ≤ b + birthday N
end Vrf.Hash.Audit
