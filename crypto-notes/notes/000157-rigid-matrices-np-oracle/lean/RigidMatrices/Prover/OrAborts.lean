import RigidMatrices.Definitions
import RigidMatrices.Checking.Basic

/-!
# "Or the prover aborts"

The paper says "the prover computes X or aborts", where to abort is to output a matrix without a decomposition. With an
NP oracle, computing X is no harder than knowing that X exists, provided that X can be checked. So we say "`Q` holds, or
the prover aborts", and reason as though every matrix that the prover can get hold of had a decomposition.

The rules below say how the prover gets hold of things. `Prover.lean` turns each derivation into an algorithm.
-/

noncomputable section

namespace RigidMatrices

/-- On every input `γ`, either `Q γ` holds or the prover finds a matrix that is `Hard`. What is hard may depend on
`logOrder γ`. -/
inductive OrAborts {F : Type} [Data F] (Hard : ℕ → ∀ n, Square n F → Prop) : ∀ {Γ : Type} [Context Γ], (Γ → Prop) → Prop
  /-- A matrix that the prover can write down is not hard. -/
  | examine {Γ : Type} [Context Γ] {n : Γ → ℕ} (M : ∀ γ, Square (n γ) F) (hn : PolyAccessible n) (small : PolySize n)
      (hM : PolyAccessible M) : OrAborts Hard fun γ => ¬ Hard (logOrder γ) (n γ) (M γ)
  /-- Two computations are run one after the other. -/
  | combine {Γ : Type} [Context Γ] {P Q R : Γ → Prop} (hP : OrAborts Hard P) (hQ : OrAborts Hard Q)
      (follows : ∀ γ, P γ → Q γ → R γ) : OrAborts Hard R
  /-- A subroutine is called on a computed input. -/
  | comp {Γ Δ : Type} [Context Γ] [Context Δ] {Q : Δ → Prop} (h : OrAborts Hard Q) (g : Γ → Δ) (hg : PolyAccessible g)
      (order : ∀ γ, logOrder (g γ) = logOrder γ) : OrAborts Hard fun γ => Q (g γ)
  /-- The oracle decides whether to go on. -/
  | assume {Γ : Type} [Context Γ] {P : Γ → Prop} {Q : ∀ γ, P γ → Prop} (hP : InNP P)
      (h : OrAborts Hard fun x : Subtype P => Q x.1 x.2) : OrAborts Hard fun γ => ∀ h : P γ, Q γ h
  /-- A loop of polynomial length. -/
  | loop {Γ : Type} [Context Γ] {n : Γ → ℕ} {Q : ∀ γ, Fin (n γ) → Prop} (hn : PolyAccessible n) (small : PolySize n)
      (h : OrAborts Hard fun x : Σ γ, Fin (n γ) => Q x.1 x.2) : OrAborts Hard fun γ => ∀ i, Q γ i
  /-- Prefix search finds a witness. -/
  | search {Γ : Type} [Context Γ] {D : Γ → Type} [∀ γ, Data (D γ)] {R : ∀ γ, D γ → Prop} {Q : Γ → Prop}
      (hD : Guessable .poly D) (hR : InNP fun x : Σ γ, D γ => R x.1 x.2)
      (h : OrAborts Hard fun x : Σ γ, D γ => R x.1 x.2 → Q x.1) : OrAborts Hard fun γ => (∃ x, R γ x) → Q γ
  /-- Binary search finds the largest witness. -/
  | largest {Γ : Type} [Context Γ] {l : Γ → ℕ} {R : ∀ γ, (Fin (l γ) → Bool) → Prop} {Q : Γ → Prop}
      (hl : PolyAccessible l) (small : PolySize l) (hR : InNP fun x : Σ γ, Fin (l γ) → Bool => R x.1 x.2)
      (h : OrAborts Hard fun x : Σ γ, Fin (l γ) → Bool =>
        R x.1 x.2 → (∀ y, R x.1 y → Nat.ofBits y ≤ Nat.ofBits x.2) → Q x.1) :
      OrAborts Hard fun γ => (∃ x, R γ x) → Q γ

end RigidMatrices
