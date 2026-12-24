import NoAdvice.Objects.Notions
import ThreeXors.GeneralTheorem.Parameters.FamiliesOfSizedTrees

/-! # Pads for the trees of the scheme

The scheme draws its tree from a public string, after the length of a pad's key has been fixed. So pads are asked for
every set system that is computed later on. -/

open scoped Classical

noncomputable section
set_option synthInstance.maxSize 1024
namespace NoAdvice
open Pke Pke.Keys Pke.Schemes Pke.IndependentFactors Unif

variable {α α' : Type} [HasInput α] [HasInput α'] {e : α → Unif.Tree} {e' : α' → Unif.Tree} {ka m k : ℕ}

/-- With `lam` bits of key at each node, every computed set system on the tree B, cut off at any depth d, has pads for
arrays with 2^(4ku) rows and columns. -/
def TreePads (e : α → Unif.Tree) (B : α → Base ka m) (k : ℕ) (lam : α → ℕ) : Prop :=
  ∀ {α' : Type} [HasInput α'] {e' : α' → Unif.Tree} {φ : α' → α}, Extends e' e φ →
    ∀ {C : α' → Codes} [∀ a, (C a).IsCoded] (label : ∀ a, Fin (B (φ a)).n → (C a).Label)
      (col : ∀ a, Fin (B (φ a)).n → (B (φ a)).τ.Node → ∀ f, Fin ((B (φ a)).τ.cols f)),
    (USystem e' fun a => Shape.system (B (φ a)).floor (label a) (col a)) →
    ∀ {d : α' → ℕ}, PTime e' d → (∀ a, d a ≤ (Shape.system (B (φ a)).floor (label a) (col a)).last) →
    SecurePads e' (fun a => (Shape.system (B (φ a)).floor (label a) (col a)).padTree (B (φ a)).Index (d a) (lam (φ a)))
      fun a => 4 * (k * (B (φ a)).u)

theorem TreePads.pull {B : α → Base ka m} {lam : α → ℕ} (h : TreePads e B k lam) {φ : α' → α} (hφ : Extends e' e φ) :
    TreePads e' (fun a => B (φ a)) k fun a => lam (φ a) := fun hψ => h (hψ.trans hφ)

/-- The first of the three objects: pads for all trees on n coordinates, with g players on a floor and chunks of u bits.
For circuits this is `HasPads`. -/
def HasSecurePads (e : α → Unif.Tree) (n g u : α → ℕ) : Prop :=
  ∀ {ka m k : ℕ} [NeZero ka] (B : α → Base ka m), UBase e B → (∀ a, (B a).n = n a ∧ (B a).g = g a ∧ (B a).u = u a) →
    0 < k → k ≤ m → ∃ lam : α → ℕ, PTime e lam ∧ TreePads e B k lam

end NoAdvice
