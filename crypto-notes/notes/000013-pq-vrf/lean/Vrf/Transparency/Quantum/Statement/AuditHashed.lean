import Vrf.Transparency.Quantum.Statement.TreeHash
/-! # The audit where the tree's hash is a random oracle -/
noncomputable section
namespace Vrf.Transparency.Post
open Classical Common Vrf.Nizk Vrf.Core Vrf.Qrom Merkle Agreement
/-- In the mean over the tree's hash, a server wins with the error of soundness, the chance of naming a public key with two keys, and
the bound on collisions. The primed counts are for the hash, labels have `t` bits, and trees have at most `m` leaves. -/
def AuditHashed : Prop := ∀ (G₀ G U Y Key Pub Pk D N Z P K : Type) (R₀ : G₀ → Type) (R : G → Type) (V : Z → Type)
    [Fintype (Point Pk Y D N)] [Fintype N] [Nonempty N] (L : Labelling R₀ U Y Key Pub) (pub : Pk → Pub) (zero : N) (bits : List (Y → Bool))
    (Γ : System L.rel V P K) (E : Env G R) (E₀ : Env Z V) ε (q d h q' d' h' m : ℕ),
  Nonempty (Says U Y Pub × P) → Nonempty (Point Pk Y D N) → (∀ s π, NoDraw (Γ.verify s π)) → Whole E → Whole E₀ → Sound Γ E₀ ε →
  let W := beside E E₀; let t := bits.length
  let T (g : Point Pk Y D N → N) : Tree Pk Y D N := ⟨g, zero, bits⟩
  let hits (k : ℕ) := (work q' d' (h' + k + 3) ^ 2 + work q' d' (h' + k + 3)) / Fintype.card N
  (∀ B, Counted all (Sum.elim (fun _ => false) Sum.isRight) 1 q d h B → Counted all Sum.isLeft 1 q' d' h' B →
    overHashes (fun g => Twice.forks L pub (T g) Γ W (Select.given g B)) ≤
      ε q d h + overHashes (fun g => doubles L.opens W (Twice.namer pub (Select.given g B))) + hits (2 * (t + 3))) ∧
  ∀ B, (∀ k p, (L.label k p).Injective) → (∀ g, (T g).Apart) → Counted all (Sum.elim (fun _ => false) Sum.isRight) 1 q d h B →
    Counted all Sum.isLeft 1 q' d' h' B → Leaves (fun o => (o.leaves o.e).length ≤ m ∧ (o.leaves o.e').length ≤ m) B →
    overHashes (fun g => Run.forks L pub (T g) Γ W (Select.given g B)) ≤
      ε q d h + overHashes (fun g => doubles L.opens W (Run.namer pub (Select.given g B))) + hits (2 * (2 * (t + 3) + (t + 2) * m))
end Vrf.Transparency.Post
