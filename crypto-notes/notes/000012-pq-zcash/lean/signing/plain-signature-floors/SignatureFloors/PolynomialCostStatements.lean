import SignatureFloors.JointCoinStatements
import RedrawFloors.RewindStatements
/-! # The unforgeability game written out, and the bounds at polynomial cost -/
open scoped Classical
noncomputable section
namespace PlainSigFloors

/-- A forger in the ordinary unforgeability game (EUF-CMA): it queries the oracle and the signer. -/
inductive Forger (X Y M S : Type) : Type 1
  | giveup : Forger X Y M S
  | out (m : M) (s : S) : Forger X Y M S
  | query (x : X) (k : Y → Forger X Y M S) : Forger X Y M S
  | sign (m : M) (k : S → Forger X Y M S) : Forger X Y M S
  | coin (Ω : Type) [Fintype Ω] (L : Law Ω) (k : Ω → Forger X Y M S) : Forger X Y M S

section
variable {X Y M R0 R C SK PK S : Type}

/-- At most N queries to the signer, and at most T to the oracle and the signer together. -/
def Forger.Cost : Forger X Y M S → ℕ → ℕ → Prop
  | .giveup, _, _ => True
  | .out _ _, _, _ => True
  | .query _ k, N, T => 1 ≤ T ∧ ∀ y, (k y).Cost N (T - 1)
  | .sign _ k, N, T => 1 ≤ N ∧ 1 ≤ T ∧ ∀ s, (k s).Cost (N - 1) (T - 1)
  | @Forger.coin _ _ _ _ _ _ _ k, N, T => ∀ ω, (k ω).Cost N T

variable [Fintype X] [Fintype Y] [Fintype M] [Nonempty M] [Fintype R0] [Fintype R] [Fintype C]

/-- The chance of a valid signature on an unsigned message.  The oracle f never changes. -/
def Scheme.forges (sc : Scheme X Y M R0 R SK PK S) (sk : SK) (pk : PK) (f : X → Y) :
    Forger X Y M S → List M → ℝ
  | .giveup, _ => 0
  | .out m s, signed => ind (m ∉ signed ∧ (sc.Ver pk m s).run f = true)
  | .query x k, signed => forges sc sk pk f (k (f x)) signed
  | .sign m k, signed =>
      sc.coin.E fun r => forges sc sk pk f (k ((sc.Sign sk m r).run f)) (m :: signed)
  | @Forger.coin _ _ _ _ _ _ L k, signed => L.E fun ω => forges sc sk pk f (k ω) signed

def Scheme.euf (sc : Scheme X Y M R0 R SK PK S) (B : PK → Forger X Y M S) : ℝ :=
  sc.EW fun r0 f => sc.forges (sc.sk r0 f) (sc.pk r0 f) f (B (sc.pk r0 f)) []

def CScheme.euf (sc : CScheme X Y M R0 R C SK PK S) (B : PK → Forger X Y M S) : ℝ :=
  sc.coinV.E fun c => (sc.fix c).euf B

/-- Level lam for qs signatures, for the advantage function `win`. -/
def HasLevel (win : (PK → Forger X Y M S) → ℝ) (lam : ℝ) (qs : ℕ) : Prop :=
  ∀ (B : PK → Forger X Y M S) (T : ℕ), 1 ≤ T → (∀ k, (B k).Cost qs T) → win B ≤ T / 2 ^ lam
end

/-- Polynomial cost, messages of lam bits, and 2^(ε lam) signatures. -/
def PolyRange (d : ℕ) (ε lam : ℝ) (Q0 q qs : ℕ) (M : Type) [Fintype M] : Prop :=
  Q0 ≤ lam ^ d ∧ q ≤ lam ^ d ∧ (2 : ℝ) ^ (ε * lam) ≤ qs ∧ (2 : ℝ) ^ lam ≤ Fintype.card M

/-- Plain forgers and the forgers of the ordinary game translate into each other with the same advantage (a plain forger with N, T calls gives a forger of cost N, N + T; a forger of cost N, T gives a plain forger with N, T calls). -/
def PlainGame : Prop :=
  ∀ (X Y M R0 R SK PK S : Type) [Fintype X] [Fintype Y] [Fintype M] [Nonempty M]
    [Fintype R0] [Fintype R] (N T : ℕ),
    (∀ A : PK → Early X Y M S, (∀ k, (A k).Plain ∧ (A k).Calls N T) →
      ∃ B : PK → Forger X Y M S, (∀ k, (B k).Cost N (N + T)) ∧
        ∀ sc : Scheme X Y M R0 R SK PK S, sc.euf B = sc.adv A) ∧
    ∀ B : PK → Forger X Y M S, (∀ k, (B k).Cost N T) →
      ∃ A : PK → Early X Y M S, (∀ k, (A k).Plain ∧ (A k).Calls N T) ∧
        ∀ sc : Scheme X Y M R0 R SK PK S, sc.adv A = sc.euf B

/-- At polynomial cost, v = Omega(lam^2 / log^2 lam), for every verifier. -/
def PolyQueries : Prop :=
  ∀ (d : ℕ) (ε : ℝ), 0 < ε → ∃ c lam0 : ℝ, 0 < c ∧
    ∀ (X Y M R0 R C SK PK S : Type) [Fintype X] [Fintype Y] [Fintype M] [Nonempty M]
    [Fintype R0] [Fintype R] [Fintype C] (sc : CScheme X Y M R0 R C SK PK S) (Q0 q v qs : ℕ) (lam : ℝ),
    lam0 ≤ lam → PolyRange d ε lam Q0 q qs M → sc.Joint Q0 q v → 1 / 2 ≤ sc.alpha →
    HasLevel sc.euf lam qs →
    c * lam ^ 2 / Real.logb 2 lam ^ 2 ≤ v

/-- At polynomial cost, l = Omega(lam^3 / log^2 lam), for deterministic verifiers with fixed queries. -/
def PolyLength : Prop :=
  ∀ (d : ℕ) (ε : ℝ), 0 < ε → ∃ c lam0 : ℝ, 0 < c ∧
    ∀ (X Y M R0 R SK PK S : Type) [Fintype X] [Fintype Y] [Fintype M] [Nonempty M]
    [Fintype R0] [Fintype R] (sc : Scheme X Y M R0 R SK PK S) (S0 : Finset S) (Q0 q qs l : ℕ) (lam : ℝ),
    lam0 ≤ lam → PolyRange d ε lam Q0 q qs M → sc.Joint Q0 q q → 1 / 2 ≤ sc.alpha →
    HasLevel sc.euf lam qs → sc.DetQuery →
    (∀ r0 f m r, (sc.Sign (sc.sk r0 f) m r).run f ∈ S0) → S0.card ≤ 2 ^ (l + 1) →
    c * lam ^ 3 / Real.logb 2 lam ^ 2 ≤ l

/-- Trees of cost lam^4 have level lam for 2^lam signatures, with v = O(lam^2 / log^2 lam). -/
def PolyTree : Prop := ∀ lam0 : ℝ,
  ∃ (X Y M R0 R SK PK S : Type) (_ : Fintype X) (_ : Fintype Y) (_ : Fintype M) (_ : Nonempty M)
    (_ : Fintype R0) (_ : Fintype R) (_ : Fintype S) (sc : Scheme X Y M R0 R SK PK S)
    (Q0 q v qs : ℕ) (lam : ℝ),
    lam0 ≤ lam ∧ PolyRange 4 1 lam Q0 q qs M ∧ sc.Joint Q0 q v ∧ v ≤ q ∧ sc.alpha = 1 ∧
    HasLevel sc.euf lam qs ∧ sc.DetQuery ∧ v ≤ 24 * lam ^ 2 / Real.logb 2 lam ^ 2

/-- With one query of key generation for each message, one verifier query reaches every level. -/
def TableScheme : Prop := ∀ (M : Type) [Fintype M] [Nonempty M] (lam : ℝ) (qs : ℕ),
  ∃ (X Y R0 R SK PK S : Type) (_ : Fintype X) (_ : Fintype Y) (_ : Fintype R0) (_ : Fintype R)
    (sc : Scheme X Y M R0 R SK PK S),
    sc.Joint (Fintype.card M) 1 1 ∧ sc.alpha = 1 ∧ HasLevel sc.euf lam qs
end PlainSigFloors
