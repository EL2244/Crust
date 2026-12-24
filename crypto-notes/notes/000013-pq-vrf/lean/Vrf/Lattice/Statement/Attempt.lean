import Vrf.Lattice.Statement.Laws
/-! # From the attempt as specified to the law `ends` (proofs.md, section 5) -/
noncomputable section
namespace Vrf.Lattice.Walk
open Classical Common Core

/-- Lemmas 5 and 6 together: on a fresh stream and a fresh challenge, the walk as specified ends close to the law `ends`. -/
def Attempt (P : Params) (e : ℝ) : Prop := ∀ rule, Precise P rule → ∀ S : Secrets P, S.Short P.a → S.s0.inner S.s0 = P.weight →
  statDist (do
    let s ← unif P.Stream; let ch ← unif P.Stream
    pure (walk rule S (challenge ch) (fun j => coin P s (P.draws + j)) (drawState P s))) (ends P) ≤ 2⁻¹ ^ e
/-- The chance that the walk survives. -/
def survival (P : Params) : ℝ := mass (ends P) {e | e.isSome}
def Survival : Prop := (0.6082 ≤ survival cat1 ∧ survival cat1 ≤ 0.6083) ∧ (0.688 ≤ survival cat3 ∧ survival cat3 ≤ 0.6881) ∧
  (0.6074 ≤ survival cat5 ∧ survival cat5 ≤ 0.6075) ∧ 0.6082 ≤ survival tight ∧ survival tight ≤ 0.6083
end Vrf.Lattice.Walk
