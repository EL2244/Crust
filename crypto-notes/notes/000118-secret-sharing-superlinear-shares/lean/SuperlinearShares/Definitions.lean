import Mathlib
import Shared.Probability.Entropy.Definitions
import Shared.Complexity.Definitions.PolyTime

/-!
# Secret sharing

These are Definitions 9.4 and 9.5 of the paper. A `Law` is a probability distribution with finite support, and
entropy is measured in bits.
-/

noncomputable section

namespace SuperlinearShares

variable {P L K : Type}

/-! ## Access structures -/

/-- An access structure on the parties `P`: a family of nonempty sets that is closed under taking supersets. -/
structure AccessStructure (P : Type) where
  Authorized : Finset P → Prop
  mono : Monotone Authorized
  not_empty : ¬Authorized ∅

/-- A family of access structures is explicit if a Turing machine, given `n` in unary and a set of parties, decides
in polynomial time whether the set is authorized. -/
def Explicit (Γ : ∀ n, AccessStructure (Fin n)) : Prop :=
  Complexity.PolyDecidable {x : Σ n, Finset (Fin n) | (Γ x.1).Authorized x.2}

/-- In the access structure of a graph, a set of vertices is authorized if it contains an edge. -/
def AccessStructure.ofGraph (G : SimpleGraph P) : AccessStructure P where
  Authorized A := ∃ v ∈ A, ∃ w ∈ A, G.Adj v w
  mono _ _ h := fun ⟨v, hv, w, hw, edge⟩ => ⟨v, h hv, w, h hw, edge⟩
  not_empty := by simp

/-- The bipartite graph with parts `P` and `L` and edge set `E`. -/
def bipartiteGraph (E : Finset (P × L)) : SimpleGraph (P ⊕ L) :=
  .fromRel fun v w => ∃ e ∈ E, v = .inl e.1 ∧ w = .inr e.2

/-! ## Schemes -/

/-- A secret-sharing scheme for the parties `P`, with a secret in `K`: jointly distributed random variables, namely
the secret and one share for each party. Nothing is required to be linear, or efficient, or even computable. -/
structure Scheme (P K : Type) where
  {Ω Share : Type}
  law : Law Ω
  secret : Ω → K
  share : P → Ω → Share

namespace Scheme

variable (σ : Scheme P K)

/-- `X_A`, the shares of the parties in `A`. -/
def view (A : Finset P) (ω : σ.Ω) : A → σ.Share := fun v => σ.share v ω

/-- The distribution of `X_A` given that the secret is `s`. -/
def viewGiven (A : Finset P) (s : K) : Law (A → σ.Share) := (σ.law.cond (σ.secret · = s)).map (σ.view A)

/-- `H(S)`. -/
def secretEntropy : ℝ := (σ.law.map σ.secret).entropy

/-- `H(X_v)`. -/
def shareEntropy (v : P) : ℝ := (σ.law.map (σ.share v)).entropy

/-- The size of a share, in bits: the logarithm of the number of values that it takes. -/
def shareSize (v : P) : ℝ := Real.logb 2 (σ.law.map (σ.share v)).support.card

/-- The total share size. -/
def totalSize [Fintype P] : ℝ := ∑ v, σ.shareSize v

/-- A perfect scheme for `Γ`. The secret may have any distribution, as long as it is not constant. -/
structure IsPerfectFor (Γ : AccessStructure P) : Prop where
  uncertain : 0 < σ.secretEntropy
  correctness : ∀ A, Γ.Authorized A → σ.law.condEntropy σ.secret (σ.view A) = 0
  privacy : ∀ A, ¬Γ.Authorized A → σ.law.mutualInfo σ.secret (σ.view A) = 0

/-- A scheme with a one-bit secret realizes `Γ` with correctness error `δ` and privacy error `ε`. -/
structure Realizes (σ : Scheme P Bool) (Γ : AccessStructure P) (δ ε : ℝ) : Prop where
  uniform : σ.law.map σ.secret = unif Bool
  correctness : ∀ A, Γ.Authorized A →
    ∃ g : (A → σ.Share) → Bool, (σ.law.pr fun ω => g (σ.view A ω) ≠ σ.secret ω) ≤ δ
  privacy : ∀ A, ¬Γ.Authorized A → statDist (σ.viewGiven A false) (σ.viewGiven A true) ≤ ε

end Scheme

/-! ## Information ratios

The infima are over all perfect schemes. Since the infimum of the empty set of reals is `0`, a positive lower bound on
a ratio cannot hold vacuously. -/

/-- The total information ratio of `Γ`: the infimum of `∑ H(X_v) / H(S)`. -/
def AccessStructure.totalInformationRatio [Fintype P] (Γ : AccessStructure P) : ℝ :=
  sInf {ρ | ∃ (K : Type) (σ : Scheme P K), σ.IsPerfectFor Γ ∧ ρ = ∑ v, σ.shareEntropy v / σ.secretEntropy}

/-- The information ratio of `Γ`: the infimum of `max H(X_v) / H(S)`. -/
def AccessStructure.informationRatio [Fintype P] (Γ : AccessStructure P) : ℝ :=
  sInf {ρ | ∃ (K : Type) (σ : Scheme P K), σ.IsPerfectFor Γ ∧ ρ = ⨆ v, σ.shareEntropy v / σ.secretEntropy}

end SuperlinearShares
