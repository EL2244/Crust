import SuperlinearShares.Statements
import SuperlinearShares.Structures

/-!
# Tests of the definitions, and the paper's smaller results

These too are proved with no hypotheses, each under its own name in lower case.
-/

noncomputable section

namespace SuperlinearShares

open Finset AccessStructure Party

variable {P K V : Type}

/-! ## Tests of the definitions -/

/-- The lower bounds are not vacuous: every access structure has a scheme without errors, in both senses. -/
def SchemesExist : Prop :=
  ∀ (P : Type) [Fintype P] (Γ : AccessStructure P), ∃ σ : Scheme P Bool, σ.IsPerfectFor Γ ∧ σ.Realizes Γ 0 0

/-- For a one-bit secret, the definition by entropies and the definition by errors agree. -/
def PerfectIffNoErrors : Prop :=
  ∀ (P : Type) (Γ : AccessStructure P) (σ : Scheme P Bool),
    σ.Realizes Γ 0 0 ↔ σ.law.map σ.secret = unif Bool ∧ σ.IsPerfectFor Γ

/-- The scheme that runs a randomized dealer on a uniform secret. -/
def Scheme.ofDealer [Finite K] [Nonempty K] (deal : K → Law (P → V)) : Scheme P K where
  law := (unif K).bind fun s => (deal s).map fun x => (s, x)
  secret ω := ω.1
  share v ω := ω.2 v

/-- The lower bounds apply to the usual definition of a scheme, as a randomized algorithm that shares any given
secret. On a uniform secret, such a dealer gives a scheme whose errors are no larger. -/
def DealersGiveSchemes : Prop :=
  ∀ (P V : Type) (Γ : AccessStructure P) (deal : Bool → Law (P → V)) (δ ε : ℝ),
    (∀ A, Γ.Authorized A → ∃ g : (A → V) → Bool, ∀ s, ((deal s).pr fun x => g (x ·) ≠ s) ≤ δ) →
    (∀ A, ¬Γ.Authorized A →
      statDist ((deal false).map fun x (v : A) => x v) ((deal true).map fun x (v : A) => x v) ≤ ε) →
    (Scheme.ofDealer deal).Realizes Γ δ ε

/-- A dealer without errors, for any two or more secrets, gives a perfect scheme. -/
def DealersGivePerfectSchemes : Prop :=
  ∀ (P V K : Type) [Finite K] [Nontrivial K] (Γ : AccessStructure P) (deal : K → Law (P → V)),
    (∀ A, Γ.Authorized A → ∃ g : (A → V) → K, ∀ s, ∀ x ∈ (deal s).support, g (x ·) = s) →
    (∀ A, ¬Γ.Authorized A → ∀ s t, ((deal s).map fun x (v : A) => x v) = (deal t).map fun x (v : A) => x v) →
    (Scheme.ofDealer deal).IsPerfectFor Γ

/-- The shares of that scheme are no larger than the dealer's. -/
def DealersKeepSizes : Prop :=
  ∀ (P V K : Type) [Finite K] [Nonempty K] (deal : K → Law (P → V)) (v : P) (D : Finset V),
    (∀ s, ∀ x ∈ (deal s).support, x v ∈ D) → (Scheme.ofDealer deal).shareSize v ≤ log₂ #D

/-! ## Around the superlinear bound -/

/-- The condition `2δ + ε < 1` of Theorem 10.1 is necessary. Without it, one bit for each party always suffices. -/
def GapIsNecessary : Prop :=
  ∀ (P : Type) (Γ : AccessStructure P) (δ ε : ℝ), 0 ≤ δ → 0 ≤ ε → 1 ≤ 2 * δ + ε →
    ∃ σ : Scheme P Bool, σ.Realizes Γ δ ε ∧ ∀ v, σ.shareSize v ≤ 1

/-- **Proposition 10.2.** The Latin square alone, on `n = 3m` parties, has total information ratio at least `n²/9`
and information ratio at least `n/6`. -/
def LatinSquareBound : Prop :=
  ∀ m : ℕ, 0 < m →
    (∀ (K : Type) (σ : Scheme (Party m m) K), σ.IsPerfectFor (latinSquare m) →
      m ^ 2 * σ.secretEntropy ≤ ∑ a, (σ.shareEntropy (p a) + σ.shareEntropy (q a))) ∧
    (m : ℝ) ^ 2 ≤ (latinSquare m).totalInformationRatio ∧ (m : ℝ) / 2 ≤ (latinSquare m).informationRatio

/-- In a `k`-slice, all smaller sets are unauthorized and all larger sets are authorized. -/
def AccessStructure.IsSlice (Γ : AccessStructure P) (k : ℕ) : Prop :=
  ∀ A, (#A < k → ¬Γ.Authorized A) ∧ (k < #A → Γ.Authorized A)

/-- **Proposition 11.1.** One scheme for a slice at each position serves all the coalitions that the proof of the
superlinear bound looks at. -/
def SlicesSuffice : Prop :=
  ∀ (m d : ℕ) (size : ℝ), 0 < d → 1 ≤ size →
    (∀ (k : ℕ) (Γ : AccessStructure (Fin (2 * m))), Γ.IsSlice k →
      ∃ σ : Scheme (Fin (2 * m)) Bool, σ.Realizes Γ 0 0 ∧ ∀ v, σ.shareSize v ≤ size) →
    ∀ f : Finset (Fin (2 * m)) → Bool, ∃ σ : Scheme (Party m (2 * m)) Bool,
      σ.law.map σ.secret = unif Bool ∧ (∀ v, σ.shareSize v ≤ m * size) ∧
      ∀ (a b : Fin m) (Z : Finset (Fin (2 * m))), #Z = (a + b).val + d →
        if f Z then σ.law.condEntropy σ.secret (σ.view (coalition a b Z)) = 0
        else σ.law.mutualInfo σ.secret (σ.view (coalition a b Z)) = 0

/-! ## Around the bound for graphs -/

/-- Authorized sets miss at most a fraction `η₁` of the secret, and the others learn at most a fraction `η₂`. -/
structure Scheme.IsNearlyPerfectFor (σ : Scheme P K) (Γ : AccessStructure P) (η₁ η₂ : ℝ) : Prop where
  correctness : ∀ A, Γ.Authorized A → σ.law.condEntropy σ.secret (σ.view A) ≤ η₁ * σ.secretEntropy
  privacy : ∀ A, ¬Γ.Authorized A → σ.law.mutualInfo σ.secret (σ.view A) ≤ η₂ * σ.secretEntropy

/-- **Remark 12.4.** Theorem 12.1 for schemes that are not perfect. -/
def PointsAndLinesWithErrors : Prop :=
  ∀ (P : Finset (ℝ × ℝ)) (L : Finset (AffineSubspace ℝ (ℝ × ℝ))) (E : Finset (P × L)),
    (∀ ℓ ∈ L, Module.finrank ℝ ℓ.direction = 1) → (∀ e ∈ E, e.1.val ∈ e.2.val) →
    ∀ (K : Type) (σ : Scheme (P ⊕ L) K) (η₁ η₂ : ℝ), σ.IsNearlyPerfectFor (ofGraph (bipartiteGraph E)) η₁ η₂ →
      #E * ((1 - η₁ - 2 * η₂) * σ.secretEntropy) ≤ ∑ v, σ.shareEntropy v

/-- **Remark 12.5.** Theorem 12.1 is tight up to one secret for each line. -/
def BipartiteUpperBound : Prop :=
  ∀ (P L : Type) [Fintype P] [Fintype L] (E : Finset (P × L)),
    (∀ k : ℕ, 0 < k → ∃ σ : Scheme (P ⊕ L) (Fin k → Bool), σ.law.map σ.secret = unif (Fin k → Bool) ∧
      σ.IsPerfectFor (ofGraph (bipartiteGraph E)) ∧ σ.totalSize ≤ (#E + Fintype.card L) * k) ∧
    (ofGraph (bipartiteGraph E)).totalInformationRatio ≤ #E + Fintype.card L

/-- The forbidden graph access structure, in which any three parties may also learn the secret. -/
def AccessStructure.forbiddenGraph (G : SimpleGraph P) : AccessStructure P where
  Authorized A := (ofGraph G).Authorized A ∨ 2 < #A
  mono _ _ h := Or.imp ((ofGraph G).mono h) (·.trans_le (card_le_card h))
  not_empty := by simp [ofGraph]

/-- **Remark 12.6.** The expensive part is hiding the secret from large coalitions. If any three parties may learn it,
then the graphs of Corollary 12.2 need only shares of `O(log n)` bits. -/
def ForbiddenGraphsAreCheap : Prop :=
  ∃ G, IsHardFamily G ∧ ∀ n : ℕ, 3 ≤ n →
    ∃ σ : Scheme (Fin n) Bool, σ.Realizes (forbiddenGraph (G n)) 0 0 ∧ ∀ v, σ.shareSize v ≤ 3 * log₂ (2 * n)

end SuperlinearShares
