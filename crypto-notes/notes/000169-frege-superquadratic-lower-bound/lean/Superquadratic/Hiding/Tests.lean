import Shared.Probability.Basic
import Superquadratic.Hiding.Assignment
/-!
# What it means to look like two decoys

Lemma 9.4 compares two distributions conditioned on the lowest rows of the planted labeling. It is stated here through the
tests to which it will be applied, and the tests may look at those rows.
-/
namespace Superquadratic
variable [Parameters]

/-- The property φ of λ₀ and another labeling looks only at the tiles of λ₀ up to height ρ t, and at the tiles of the other
labeling within distance ρ t of x. -/
def IsTest (t : ℕ) (x : Site) (φ : Labeling → Labeling → Prop) : Prop :=
  ∀ l₀ l₀' l l', (∀ y : Site, y.height.val ≤ ρ t → tile l₀ y = tile l₀' y) →
    (∀ y, x.dist y ≤ ρ t → tile l y = tile l' y) → (φ l₀ l ↔ φ l₀' l')

/-- The labeling l near x and the labeling l' near y pass any two tests with the same probability as two independent
decoys. Both labelings may depend on the planted seed and on the seed of a new decoy. -/
def LikeTwoDecoys (T : Tables) (t : ℕ) (l : Seed → Seed → Labeling) (x : Site) (l' : Seed → Seed → Labeling) (y : Site) :
    Prop :=
  ∀ φ φ', IsTest t x φ → IsTest t y φ' →
    ((unif Seed).ex fun seed => (unif Seed).pr fun d => φ (planted seed) (l seed d) ∧ φ' (planted seed) (l' seed d)) =
      (unif Seed).ex fun seed =>
        ((unif Seed).pr fun d => φ (planted seed) (decoy T d)) * (unif Seed).pr fun d => φ' (planted seed) (decoy T d)

end Superquadratic
