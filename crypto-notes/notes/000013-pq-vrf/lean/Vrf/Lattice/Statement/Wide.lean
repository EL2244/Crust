import Vrf.Lattice.Statement.Secrecy
/-! # Other noise on the proof's samples (proofs.md, the remark before Theorem 4)

The claims of `Secrecy.lean`, with coefficients of a law ψ in the noise of the M further samples. The code of the reductions is the same,
so `Lifts` and `TestLifts` speak of it. -/
noncomputable section
namespace Vrf.Lattice.Claims.Step6
open Classical Common Core Quantum Streams Vrf.Streams
variable (S : Step6) [NeZero S.P.q] (ψ : PMF ℤ)
/-- Independent coefficients, ternary on the `bind` whole samples and of the law ψ on the others. -/
def noise : PMF (Fin (S.P.bind + S.M) → Ring S.Q') :=
  (each _ fun i => each 256 fun _ => if i.val < S.P.bind then tern else ψ : PMF (Vec _)).map (modq _)
/-- `term`, with that noise. -/
def termWith (v : Prop) (A : Player S.P Prop) : ℝ :=
  mlweShown (rom S.P) (ternaryVec S.Q' S.P.n6) (S.noise ψ)
    (fun u => (fun i => u (.castAdd _ i), fun n => S.shown (u (.natAdd _ n)))) fun z =>
    (S.rerand.reduction _ (some v)).run (S.around.run A) ((z.1.submatrix (.castAdd _) id, z.2.1), fun n => (z.1 (.natAdd _ n), z.2.2 n))
def latticesWith (A : Player S.P Prop) : ℝ := keyTerms S.P A + max |S.termWith ψ True A| |S.termWith ψ False A|
def SecrecyWith (root last : ℕ) : Prop := ∀ rule, Precise S.P rule → (simulator S.P rule).Still (fun _ => unif Output) 3 ∧
  Honest S.P fun A q d h N => (simulator S.P rule).delta (rom S.P) (fun _ => unif Output) A.shadow ≤
    S.latticesWith ψ A.shadow + rest root last q d (h + 2 * N + 8) N
def PseudorandomWith (root last : ℕ) : Prop := ∀ rule, Precise S.P rule → let U := user S.P rule; let μ := fun _ => unif Output
  ∀ (A : Attacker _ _ U.Tests Prop) (q d h N : ℕ), A.Caps Sum.isLeft 1 q d h → Sends Sum.isLeft A.shadow N → N ≤ 2 ^ 64 →
    |U.pseudorandom (rom S.P) μ A.shadow| ≤ S.latticesWith ψ ((U.answers μ true).run A.shadow) +
      S.latticesWith ψ ((U.answers μ false).run A.shadow) + 2 * rest root last q d (h + 2 * N + 8) N
def UnalteredWith (root last : ℕ) : Prop := ∀ rule, Precise S.P rule → Honest S.P fun A q d h N =>
  (user S.P rule).chance (rom S.P) (Scheme.mauls _) A.shadow ≤ work q d (h + 2 * N + 18) / 2 ^ S.P.T +
    S.latticesWith ψ ((tester S.P).run A.shadow) + rest root last q d (h + 2 * N + 18) N
end Vrf.Lattice.Claims.Step6
