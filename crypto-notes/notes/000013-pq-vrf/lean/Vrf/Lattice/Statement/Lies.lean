import Vrf.Lattice.Statement.Unique
/-! # Uniqueness against the output of Evaluate -/
noncomputable section
namespace Vrf.Lattice
open Classical Common Quantum Vrf.Core
variable (P : Params)

/-- The attacker chooses the seed. One call of KeyGen and two of the verifier count. -/
def NoLiesAnySeed : Prop := AnyKey P (Seed × Input × Bytes) fun A q d h => (rom P).Pr (do
    let c ← A (); let k ← expandSeed P c.1; let v ← verify P k.pk c.2.1 c.2.2; let y ← evaluate P k c.2.1
    pure (v ≠ none ∧ v ≠ some y)) ≤ work q d (h + 3) / 2 ^ P.T
/-- Honest keys, corrupted or not. One call for each key, 4096 for each of N requests and two of the verifier count. -/
def Truthful (S : Scheme Bytes fun _ => P.Stream) : Prop := ∀ (U : S.Users) (A : Attacker _ _ (Two _ (S.system U).Reply) _) (q d h N : ℕ),
  A.Caps Sum.isLeft 1 q d h → Sends Sum.isLeft A.shadow N →
    (S.system U).chance (rom P) (Scheme.lies U) A.shadow ≤ work q d (h + U.n + 4096 * N + 2) / 2 ^ P.T
def NoLies (rule : Rule) : Prop := Truthful P (scheme P rule)
end Vrf.Lattice
