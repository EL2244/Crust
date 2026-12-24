import Vrf.Nizk.Statement.Reductions
/-! # A server that is caught out, and the program that names the failure behind it -/
noncomputable section
namespace Vrf.Transparency
open Classical Common Vrf.Nizk
variable {G S W Z P K α β δ Br : Type} {RG : G → Type} {V : Z → Type} {rel : S → W → Prop} (Γ : System rel V P K)

/-- The server `B` wins if all proofs `l a` of its output verify and `win a` holds. -/
def wins (E : Env (G ⊕ Z) (Two RG V)) (B : World RG V α) (l : α → List (S × P)) (win : α → Prop) : ℝ := E.Pr do
  let a ← B
  let ok ← Γ.verdicts (l a)
  pure ((∀ v ∈ ok, v = true) ∧ win a)
/-- Run the server once, and hand each of its proofs to the extractor. -/
def extractor (B : World RG V α) (l : α → List (S × P)) : Trier RG V S W P K (α × List (Bool × Option W)) :=
  System.plain B >>= fun a => (a, ·) <$> checks (l a)
/-- Print the first break that holds among those that `suspects` lists from the output and the extracted witnesses. -/
def finder (B : World RG V α) (l : α → List (S × P)) (suspects : α → List W → List Br) (holds : Br → Prop) :
    World RG V (Option Br) :=
  (fun r => (suspects r.1.1 (r.1.2.filterMap (·.2))).find? holds) <$> Γ.ideal true (extractor B l)
/-- The keys in a list of witnesses. -/
def keys {Key : Type} (l : List (Key × Key)) : List Key := l.flatMap fun w => [w.1, w.2]
/-- If the server makes `q` queries to the oracles of the proofs and gives `p` proofs, then `X` makes `q` queries and `p + m` checks,
with no simulated proof and no call for guesses. The finder adds the verifier's queries, and `n` calls of other oracles. -/
def FinderCosts (B : World RG V α) (size : α → ℕ) (m : ℕ) (X : Trier RG V S W P K β) (finder : World RG V δ) (n : ℕ) : Prop :=
  ∀ q p, Law.Calls Sum.isRight B q → Leaves (size · ≤ p) B →
    X.Fits q 0 (p + m) ∧ Law.Calls (· matches .guesses) X 0 ∧
    (∀ g np nv ns, Γ.Lawful g np nv ns → Law.Calls Sum.isRight finder (q + nv * (p + m))) ∧
    ∀ o k, Law.Calls (Sum.elim o fun _ => false) B k → Law.Calls (Sum.elim o fun _ => false) finder (k + n)
end Vrf.Transparency
