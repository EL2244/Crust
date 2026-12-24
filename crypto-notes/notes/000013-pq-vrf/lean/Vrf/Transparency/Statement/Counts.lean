import Vrf.Transparency.Statement.Privacy
/-! # What the distinguisher of Theorem 2 asks, counted by the calls of the front -/
noncomputable section
namespace Vrf.Transparency
open Classical Common Vrf.Nizk Vrf.Core

/-- For any front: the queries to the oracles of the proofs, the labels asked of the generation under test, these with the
hashes of inputs, and the guesses that are tried. -/
def Counts : Prop := ∀ (G X U Y Key Pub Z P K S : Type) (R : G → Type) (V : Z → Type) (N : ℕ) (L : Labelling R U Y Key Pub)
    (rel : S → Key × Key → Prop) (Γ : System rel V P K) (read : K → Key × Key) (pubs : S → List Pub) (two test : Bool)
    (t g np nv ns q n : ℕ) (F : Front R X U Y Key Pub V P S N Prop), Γ.Lawful g np nv ns → F.Fits q n →
  let D := L.teller Γ read pubs two test t F
  Law.Calls (· matches .pass (.inr _)) D (q + n * max np ns) ∧
  (∀ m, Law.Calls (· matches .label ..) F m → Law.Calls (· matches .label _) D m) ∧
  (∀ m, Law.Calls (fun | .pass (.inl (.inr _)) | .label .. => true | _ => false) F m →
    Law.Calls (fun | .pass (.inl (.inr _)) | .label _ => true | _ => false) D m) ∧
  ∀ (σ : Type) h (s : σ), ∀ r ∈ (lawWith h (L.trial Γ two t F) s).support, r.1.2.2.length ≤ g * (q + n * max np ns)

/-- For the front of the game, where a key takes at most `k` calls: the calls to the oracles of key generation, and all calls
that are passed on. -/
def Passes : Prop := ∀ (G X U Y Key Pub Z P K : Type) (R : G → Type) (V : Z → Type) (N : ℕ) [NeZero N]
    (L : Labelling R U Y Key Pub) (Γ : System L.rel V P K) (read : K → Key × Key) (cut : List (Y × Y) → List (List (Y × Y)))
    (b two test : Bool) (t g np nv ns q n k m m' : ℕ) (A : Attacker R X U Y Key Pub V P N) (f : Prop × Option (Fin N) → Prop),
  Γ.Lawful g np nv ns → (∀ l, ∀ s ∈ cut l, s ⊆ l) → (run cut b A).Fits q n →
  (∀ j, Law.Calls (fun _ => true) (L.keygen j) k ∧ Law.Calls (fun _ => true) (L.fake j) k) →
  Law.Calls (· matches .pass (.inl (.inl _))) (run cut b A) m →
  Law.Calls (fun | .pass (.inl (.inr _)) | .label .. => true | _ => false) (run cut b A) m' →
  let D := L.teller Γ read Says.pubs two test t (f <$> run cut b A)
  Law.Calls (· matches .pass (.inl (.inl _))) D (m + N * k) ∧ Law.Calls (· matches .pass _) D (m + N * k + m' + (q + n * max np ns))
end Vrf.Transparency
