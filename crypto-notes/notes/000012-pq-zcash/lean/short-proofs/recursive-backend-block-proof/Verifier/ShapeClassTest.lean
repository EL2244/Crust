import Verifier.ProofChecker
/-! A Boolean test that a statement's last layer has a given shape, and so is one that the soundness proof covers.
The list v holds the code length n, the field sizes L and D, the interleaving b, the symbols j per component, the
sample's degree t, the number q of queries, the allowance sig0 for the denominator's degree, the grinding thresholds of
the sample, projection and query rounds, and a flag sp for the staggered form. -/
namespace TerminalVerifier
def clsB (v : List Nat) (a : Next × Ch) : Bool := let p := a.2.par.ly[a.2.ly]!; let L := p.i "L"; let D := p.i "D"; let b := p.i "k2"; let k1 := p.i "k" / b
  let hs := steps (p.v "ra") 1 64 0 (L * D); let m := k1 / D * b; let W := (KeccakLayerWeights.circ p a.1.jobs a.1.extra (KeccakLayerWeights.shape p a.1.jobs)).W
  v = [(p.v "dep").length * 2 ^ (p.v "dep").head!, L, D, b, k1 / D, p.i "t", p.i "q", p.i "sig0", p.i "thrpin", p.i "thrgam", p.i "thrq", p.i "sp"] ∧
  a.2.ly + 1 = a.2.par.ly.size ∧ a.2.par.g.i "lam" = 132 ∧ k1 = D * (k1 / D) ∧ (((W + L * D - 1) / (L * D) + m - 1) / m + 2) * (p.i "t" + b * D) ≤ 2 ^ 22 ∧
  0 ∉ p.v "ra" ∧ hs.foldl (fun _ s => s.2) (L * D) = 1 ∧ ∀ x ∈ hs, x.1 ≤ 9999
end TerminalVerifier
