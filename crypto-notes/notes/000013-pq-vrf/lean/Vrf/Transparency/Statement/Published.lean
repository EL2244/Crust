import Vrf.Transparency.Statement.Agreement
import Vrf.Transparency.Statement.Privacy
/-! # The audit of section 2, where the verifier checks the hashes of a public key

Roots hash `Pk`, the public key as it is published. A client computes its hashes from the oracle, so no function `pub` is fixed
before the run: the server wins if any `pub` lets it win. -/
noncomputable section
namespace Vrf.Transparency.Agreement.Published
open Classical Common Vrf.Nizk Merkle
variable {G₀ G U Y Key Pub Pk D N Z P K : Type} {R₀ : G₀ → Type} {R : G → Type} {V : Z → Type}
  (L : Labelling R₀ U Y Key Pub) (T : Tree Pk Y D N) (Γ : System L.rel V P K) (E : Env (G ⊕ Z) (Two R V))

/-- Two keys for one public key with its hashes, or a break of the tree's hash on published keys. -/
def Holds : Pub × Key × Key ⊕ Merkle.Break Pk Y D N → Prop
  | .inl b => b.2.1 ≠ b.2.2 ∧ L.opens b.1 b.2.1 ∧ L.opens b.1 b.2.2
  | .inr b => T.Holds b
/-- The public keys in the statements, each with two extracted keys. -/
def pairs (l : List (Says U Y Pub × P)) (w : List (Key × Key)) : List (Pub × Key × Key ⊕ Merkle.Break Pk Y D N) :=
  (l.flatMap (·.1.pubs) ×ˢ keys w ×ˢ keys w).map .inl
section
variable (B : World R V (Twice U Y Pub Pk D N P))
/-- Both lookups against one root are accepted and show different leaves. -/
def twice : ℝ := wins Γ E B (·.proofs) fun o => ∃ pub : Pk → Pub, Looks pub T (o.proofs.map (·.1)) o.root o.u o.a ∧
  Looks pub T (o.proofs.map (·.1)) o.root o.u o.a' ∧ o.a.2.leaf ≠ o.a'.2.leaf
def twiceFinder := finder Γ B (·.proofs) (fun o w =>
  pairs o.proofs w ++ (suspects (T.points o.a.1 o.a.2) (T.points o.a'.1 o.a'.2)).map .inr) (Holds L T)
end
variable (B : World R V (Run U Y Pub Pk D N P))
/-- The audit passes, both lookups are accepted, and they disagree. -/
def run : ℝ := wins Γ E B (·.proofs) fun o => (∃ pub : Pk → Pub, o.Passes pub T (o.proofs.map (·.1))) ∧ ¬ o.Agrees
def runFinder := finder Γ B (·.proofs) (fun o w => pairs o.proofs w ++
  (T.against (o.pk o.e) (o.leaves o.e) o.a.1 [o.a.2] ++ T.against (o.pk o.e') (o.leaves o.e') o.a'.1 [o.a'.2]).map .inr) (Holds L T)
/-- One root gives one answer, and entries stay, up to extraction and the finder. -/
def Agree : Prop := ∀ (G₀ G U Y Key Pub Pk D N Z P K : Type) (R₀ : G₀ → Type) (R : G → Type) (V : Z → Type)
    (L : Labelling R₀ U Y Key Pub) (T : Tree Pk Y D N) (Γ : System L.rel V P K) (E : Env (G ⊕ Z) (Two R V)),
  (∀ B : World R V _, let X : Trier R V _ _ P K _ := extractor B (·.proofs)
    ((∀ z, Γ.set Γ.start z = none) → twice L T Γ E B ≤ Γ.simExt E X + E.Pr ((·.isSome) <$> twiceFinder L T Γ B)) ∧
    FinderCosts Γ B (·.proofs.length) 0 X (twiceFinder L T Γ B) 0) ∧
  ∀ B : World R V _, let X : Trier R V _ _ P K _ := extractor B (·.proofs)
    ((∀ k p, (L.label k p).Injective) → T.Apart → (∀ z, Γ.set Γ.start z = none) →
      run L T Γ E B ≤ Γ.simExt E X + E.Pr ((·.isSome) <$> runFinder L T Γ B)) ∧
    FinderCosts Γ B (·.proofs.length) 0 X (runFinder L T Γ B) 0
end Vrf.Transparency.Agreement.Published
