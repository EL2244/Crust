import Vrf.Transparency.Statement.Privacy
/-! # The world in which all late generations are ideal

A call is *late* if its flag is set. The distinguishers for hidden entries (Theorem 4) run in this world. -/
noncomputable section
namespace Vrf.Transparency.Labelling
open Classical Common Vrf.Nizk Vrf.Core
variable {G X U Y Key Pub Z P K S α : Type} {R : G → Type} {V : Z → Type} {N : ℕ}
  (L : Labelling R U Y Key Pub) {rel : S → Key × Key → Prop} (Γ : System rel V P K)

/-- Late generations are ideal and late proofs are simulated. The rest is as in the real back. -/
def lateBack : (c : Back ((G ⊕ X) ⊕ Z) X S N) → Held X Y Key Pub N →
    Trier (Pubs R X U) V S (Key × Key) P K (c.Reply (Hashes R X U V) Y Key Pub P × Held X Y Key Pub N)
  | .pass c, s => (·, s) <$> System.plain (call c)
  | .pub j true, s => (fun p => (p, { s with fakes := Function.update s.fakes j (some p) })) <$>
      System.plain (left (left (L.keyless j (s.fakes j))))
  | .pub j false, s => (fun k => (k.2, { s with keys := Function.update s.keys j (some k) })) <$>
      System.plain (left (left (L.key j (s.keys j))))
  | .label j true x, s => do
      let p ← System.plain (left (left (L.keyless j (s.fakes j))))
      (fun r => (r.1, { s with tables := Function.update s.tables j r.2 })) <$> L.draw p x (s.tables j)
  | .label j false x, s => do
      let k ← System.plain (left (left (L.key j (s.keys j)))); let u : U ← call (Try.other (Sum.inr x))
      pure (L.label k.1 k.2 u, s)
  | .key j, s => pure ((s.keys j).map (·.1), s)
  | .prove σ _ _ true, s => (·, s) <$> call (Try.simulate σ)
  | .prove σ j j' false, s => (·, s) <$> match s.keys j, s.keys j' with
    | some k, some k' => System.plain (own (Γ.prove σ (k.1, k'.1)))
    | _, _ => pure none
def allIdeal (F : Front R X U Y Key Pub V P S N α) : World (Pubs R X U) V α :=
  (·.1.1) <$> Γ.ideal false (F.serve (L.lateBack Γ) ⟨fun _ => none, fun _ => none, fun _ => [], []⟩)
end Vrf.Transparency.Labelling
