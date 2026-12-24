import Vrf.Transparency.Cipher.Statement.Forms
/-! # What the reductions call, at each form of proof -/
noncomputable section
namespace Vrf.Transparency.Post
open Classical Common Fintype Vrf.Nizk Vrf.Vole Vrf.Core Vrf.Qrom Vrf.Math Nets
/-- The calls for one hash of a node or leaf: one, or 256 blocks of the cipher at most. -/
def Form.blocks {F : Vole.Whole} {Key Pub U Y S I : Type} {C : Keys F.G.K Key Pub U Y} {rel : S → Key × Key → Prop} {J : I → Job C rel} :
    Form F J → ℕ | .digests | .running _ => 1 | .trees .. | .numbered .. => 256
/-- **Counts.** With `v = 90,752 + 2r` and `c` counters, the prover makes at most `k(v + 2c)` calls, and the verifier and the simulator
`kv`. So the reductions of Theorems 2 and 4 keep the quantum queries to the oracles of the proofs, and add these calls for `n` proofs. -/
def FormCounts : Prop := ∀ (dm g cap c b r : ℕ) (Key Pub U Y S I : Type) [Fintype I] (C : Keys (covering (padded dm g cap c 1) b).G.K Key Pub U Y)
    (rel : S → Key × Key → Prop) (J : I → Job C rel) e (φ : Form _ J), Covered (covering (padded dm g cap c 1) b) → 256 ≤ b → cap ≤ 128 →
  (∀ i, Finite (J i).A.St ∧ (J i).z.steps.length ≤ r) →
  let Ψ := φ.suite e r; let np := φ.blocks * (90752 + 2 * r + 2 * c); let ns := φ.blocks * (90752 + 2 * r)
  Lawful Ψ.Γ Ψ.T np ns ns ∧
  ∀ (G X U' Y' : Type) (R : G → Type) [∀ x, Nonempty (R x)] [Nonempty U'] [Nonempty Y'] [Nonempty Pub] (N : ℕ)
    (L : Labelling R U' Y' Key Pub) pubs two (t q d h a m n : ℕ) (A : Front R X U' Y' Key Pub Ψ.V Ψ.P S N Prop),
    Fronts Sum.isRight q d h a m n A → Counted all Sum.isRight 1 q d (h + np * n) (namer L Ψ.Γ pubs Ψ.keep A) ∧
      Counted Prober.oracle (toMark Sum.isRight false) 1 q d (h + ns * n) (teller L Ψ.T two t (stored Ψ.keep A))
open Anchored in
/-- The same for the distinguisher on entry keys, in the anchored directory. -/
def SealerCounts : Prop := ∀ (X S C Sd : Type) [Fintype S] [Nonempty S] [Fintype Sd] [Nonempty Sd] [Inhabited C] long (N : ℕ) [NeZero N]
    (c b ν ν' D a u l s q d h first : ℕ) o o' e dig le cutA cut (hidden : X → Prop) bit
    (φ : Form (asconSet c b) (anchoredJobs _ S long (ν := ν) (ν' := ν') o o' D)), 256 ≤ b →
  let r := 39 * max ν ν' + 1110; let Ψ := φ.suite e r; let γ := Nets.cipher long
  ∀ A : Anchored.Attacker X _ S F320 _ C Ψ.P Sd Ψ.V N, (∀ r, r.length ≤ a → (cutA r).length ≤ s) → (∀ r, r.length ≤ a → (cut r).length ≤ s) →
  Orders A a u l → Asks Sum.isRight q d h A →
  Counted Sum.isLeft (Sum.elim Sum.isRight fun _ => false) 1 q d (h + φ.blocks * (90752 + 2 * r) * (u + l + (N - 1) * (3 * s + 2)))
    (sealer γ Ψ.T Ψ.keep (Anchored.run γ dig le cutA cut first hidden bit A))
end Vrf.Transparency.Post
