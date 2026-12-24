import Mathlib
import Shared.ProofSystems.Tseitin
import FregeModP.Definitions.ProofSystem
import FregeModP.Definitions.Principles
import FregeModP.Definitions.Tseitin
import FregeModP.Definitions.Ranks
import FregeModP.Definitions.SequentCalculus
/-!
# Counting modulo a prime gives no short proof of the pigeonhole principle

The results of the introduction come first, then the two halves of the method, then the other bounds.
`F.NeedsSize Φ d S` says that every depth-`d` refutation of `Φ` has size at least `S`, and `∀ᶠ n in atTop` means
"for all large `n`".
-/
noncomputable section
namespace FregeModP
open ProofSystems Filter Real
open scoped Nat

/-- The exponent. For parity gates it is 1/12. -/
def ε (p : ℕ) : ℝ := 1 / (6 * logb 2 (p + 2))

/-! ## The results of the introduction -/

/-- **Theorem 1.1.** Depth-`d` refutations of the pigeonhole principle have size 2^Ω(n^(ε/(d+1))). -/
def PigeonholeLowerBound : Prop :=
  ∀ p : ℕ, p.Prime → ∀ (F : System p) (d : ℕ), ∃ c > (0 : ℝ), ∀ᶠ n : ℕ in atTop,
    F.NeedsSize (PHP (n + 1) n) d (2 ^ (c * (n : ℝ) ^ (ε p / (d + 1)))) ∧
    F.NeedsSize (FPHP (n + 1) n) d (2 ^ (c * (n : ℝ) ^ (ε p / (d + 1))))

/-- **The form of the bound is right.** For large `d` there are refutations of size 2^(n^O(1/d)), even without
counting gates. The paper cites this from Filmus, Pitassi and Santhanam, and it is proved here. -/
def PigeonholeUpperBound : Prop :=
  ∀ (p : ℕ) (F : System p), F.Complete → ∃ c : ℝ, ∀ᶠ d : ℕ in atTop, ∀ᶠ n : ℕ in atTop,
    ∃ lines, F.Refutation (PHP (n + 1) n) d lines ∧ (∀ A ∈ lines, A.ModFree) ∧
      (proofSize lines : ℝ) ≤ 2 ^ (n : ℝ) ^ (c / d)

/-- **Counting modulo `p` does show that pigeons and holes cannot be paired off**, in constant depth and polynomial
size, if their numbers differ modulo `p` (Sections 1 and 11.1). -/
def OntoUpperBound : Prop :=
  ∀ p ≥ 2, ∀ F : System p, F.Complete → ∃ d c : ℕ, ∀ m n, m % p ≠ n % p →
    F.RefutesInSize (ontoFPHP m n) d ((m + n) ^ c + c)

/-- **Theorem 12.1.** Counting modulo `q` is exponentially hard with gates for a prime that does not divide `q`. -/
def CountLowerBound : Prop :=
  ∀ p : ℕ, p.Prime → ∀ (F : System p) (d : ℕ), ∀ q ≥ 2, ¬p ∣ q → ∃ c > (0 : ℝ), ∀ᶠ N : ℕ in atTop, ¬q ∣ N →
    F.NeedsSize (Count q N) d (2 ^ (c * (N : ℝ) ^ (ε p / (d + 1))))

/-- **With MOD_q gates, the same formula has refutations of constant depth and polynomial size** (Section 12.1). -/
def CountUpperBound : Prop :=
  ∀ q ≥ 2, ∀ F : System q, F.Complete → ∃ d c : ℕ, ∀ N, ¬q ∣ N → F.RefutesInSize (Count q N) d (N ^ c + c)

/-- **The systems for different primes are incomparable** (Section 12.1). -/
def Incomparable : Prop :=
  ∀ p q : ℕ, p.Prime → q.Prime → p ≠ q → ∀ (F : System p) (G : System q), F.Complete → G.Complete →
    ¬F.Simulates G ∧ ¬G.Simulates F

/-- **Theorem 12.2.** Tseitin formulas modulo `q` are exponentially hard on connected graphs with a large grid minor. -/
def TseitinLowerBound : Prop :=
  ∀ p : ℕ, p.Prime → ∀ (F : System p) (d : ℕ), ∀ q ≥ 2, ¬p ∣ q → ∃ c > (0 : ℝ), ∀ᶠ N : ℕ in atTop,
    ∀ (V E : Type) [Fintype V] [Fintype E] (G : Multigraph V E),
      G.toSimpleGraph.Connected → IsMinor (grid N) G.toSimpleGraph →
      ∀ (w : ℕ) (Φ : CNF (E × Fin w)), IsTseitin q G Φ → F.NeedsSize Φ d (2 ^ (c * (N : ℝ) ^ (ε p / (d + 1))))

/-- **Theorem 12.2 for the usual Tseitin formula**, as the shared library defines it, and odd `p`. -/
def ParityTseitinLowerBound : Prop :=
  ∀ p : ℕ, p.Prime → p ≠ 2 → ∀ (F : System p) (d : ℕ), ∃ c > (0 : ℝ), ∀ᶠ N : ℕ in atTop,
    ∀ (V E : Type) [Fintype V] [Fintype E] [DecidableEq E] (G : Multigraph V E),
      G.toSimpleGraph.Connected → IsMinor (grid N) G.toSimpleGraph →
      ∀ charge : V → ZMod 2, ∑ z, charge z ≠ 0 →
        F.NeedsSize (Tseitin.formula G charge) d (2 ^ (c * (N : ℝ) ^ (ε p / (d + 1))))

/-! ## The method -/

/-- **Theorem 7.2: a short refutation leaves few survivors.** If the refutation has size `S`, then ρ(k, k+D) is at
most 2 S² p^-t times the largest dimension `M` in the degrees from `k` to `k + D`. -/
def SmallRank : Prop :=
  ∀ p : ℕ, p.Prime → ∀ F : System p, ∃ C > (0 : ℕ),
    ∀ (Ω : Type) [Fintype Ω] (E : Equations p Ω) [E.Filtered] (V : Type) (Φ : CNF V), ∀ c ≥ 1, E.Interprets c Φ →
    ∀ d lines, F.Refutation Φ d lines →
    ∀ k, ∀ t ≥ 1, ∀ D ≥ C * c * ((p - 1) * t) ^ (d + 1), ∀ M, (∀ j ∈ Finset.Icc k (k + D), E.dim j ≤ M) →
      p ^ t * E.rank k (k + D) ≤ 2 * proofSize lines ^ 2 * M

/-- **Theorem 8.1: the pigeons have many survivors.** On a nearly square board whose surplus m - n is divisible by
p^s, a share 1/(2n) of the largest dimension survives for 2^s - 1 degrees. -/
def LargeRank : Prop :=
  ∀ p : ℕ, p.Prime → ∀ a ≥ 1, ∀ s ≥ 1, ∀ n ≥ (7 * a * (p + 2) ^ s) ^ 6, ∀ m, m = n + a * p ^ s →
    (∀ k, (board p m n).dim k ≤ √(m ! * n !)) ∧
    ∃ k, √(m ! * n !) / (2 * n) ≤ (board p m n).rank k (k + (2 ^ s - 1))

/-- **Theorem 11.1: the two halves together** bound every CNF that follows in low degree from the equations of such
a board. -/
def ExplicitBound : Prop :=
  ∀ p : ℕ, p.Prime → ∀ F : System p, ∃ C > (0 : ℕ), ∀ a ≥ 1, ∀ s ≥ 1, ∀ t ≥ 1, ∀ n ≥ (7 * a * (p + 2) ^ s) ^ 6,
    ∀ (V : Type) (Φ : CNF V), ∀ c ≥ 1, (board p (n + a * p ^ s) n).Interprets c Φ →
    ∀ d, C * c * ((p - 1) * t) ^ (d + 1) < 2 ^ s → F.NeedsSize Φ d √(p ^ t / (4 * n))

/-- The paper's s_K(n), for large `n`: the largest `s` for which Theorem 8.1 applies to `n` holes and all `a ≤ K`. -/
def doublings (p K n : ℕ) : ℕ := sSup {s | (7 * K * (p + 2) ^ s) ^ 6 ≤ n}

/-- **Corollary 11.2.** With the largest `s`, such a CNF needs size 2^Ω(n^(ε/(d+1))). -/
def AsymptoticBound : Prop :=
  ∀ p : ℕ, p.Prime → ∀ (F : System p) (d : ℕ), ∀ K ≥ 1, ∀ c ≥ 1, ∃ γ > (0 : ℝ), ∀ᶠ n : ℕ in atTop,
    ∀ a ∈ Set.Icc 1 K, ∀ (V : Type) (Φ : CNF V), (board p (n + a * p ^ doublings p K n) n).Interprets c Φ →
      F.NeedsSize Φ d (2 ^ (γ * (n : ℝ) ^ (ε p / (d + 1))))

/-- **Proposition 11.6: the surplus matters.** For many fakes to survive for many degrees, it has to be divisible by
a large power of `p`, and to be small compared with `n`. -/
def SurplusMatters : Prop :=
  ∀ p : ℕ, p.Prime → ∀ m n k, n < m →
    (∀ s, p ^ s ∣ m - n → ¬p ^ (s + 1) ∣ m - n → (board p m n).rank k (k + p ^ s) = 0) ∧
    ∀ D, (board p m n).rank k (k + 2 * D) ≤ (n / m : ℝ) ^ D * (board p m n).dim (k + D)

/-! ## Other forms of the pigeonhole bound -/

/-- **Theorem 11.3.** Even a bijection is hard to refute if the surplus is the right power of `p`. -/
def OntoLowerBound : Prop :=
  ∀ p : ℕ, p.Prime → ∀ (F : System p) (d : ℕ), ∃ c > (0 : ℝ), ∀ᶠ n : ℕ in atTop,
    ∃ s, IsGreatest {s | (7 * (p + 2) ^ s) ^ 6 ≤ n} s ∧
      F.NeedsSize (ontoFPHP (n + p ^ s) n) d (2 ^ (c * (n : ℝ) ^ (ε p / (d + 1))))

/-- **Corollary 11.4.** The size is superpolynomial up to depth about ε log n / log log n. -/
def GrowingDepth : Prop :=
  ∀ p : ℕ, p.Prime → ∀ F : System p, ∀ γ < ε p, ∀ k : ℕ, ∀ᶠ n : ℕ in atTop,
    ∀ d : ℕ, d ≤ γ * logb 2 n / logb 2 (logb 2 n) → F.NeedsSize (FPHP (n + 1) n) d (n ^ k)

/-- **Corollary 11.5.** With `m` pigeons, n/(m - n) takes the place of `n`. -/
def ManyPigeons : Prop :=
  ∀ p : ℕ, p.Prime → ∀ (F : System p) (d : ℕ), ∃ c > (0 : ℝ), ∀ m n : ℕ, n < m → m ≤ 2 * n →
    F.NeedsSize (FPHP m n) d (2 ^ (c * (n / (m - n) : ℝ) ^ (ε p / (d + 1))))

/-- **A bound 2^(n^Ω(1/d)) also holds in the sequent calculus** with cut and with gates of unbounded fan-in, for
proofs of the pigeonhole tautology (a remark in Section 6.1). -/
def SequentLowerBound : Prop :=
  open SequentCalculus in
  ∀ p : ℕ, p.Prime → ∃ δ > (0 : ℝ), ∀ d : ℕ, ∀ᶠ n : ℕ in atTop,
    ∀ sequents, Proof (pigeonholeTautology p n) d sequents → (2 : ℝ) ^ (n : ℝ) ^ (δ / (d + 1)) ≤ sequentsSize sequents

end FregeModP
