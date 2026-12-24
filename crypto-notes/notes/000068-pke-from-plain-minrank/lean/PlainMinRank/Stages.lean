import PlainMinRank.Garbling.Parts

/-!
# The stages of the proof

These are the claims that one part of the proof hands to the next, with all sizes written as exponents of `q`. A hard point
(`HardAt`) gives common-support pads (`HasPadsOfAllShapes`). With the other two primitives, they give noisy relations
(`HasRelations`), which are the gates of the garblings that make the instances uniform.
-/

noncomputable section
namespace PlainMinRank
open Complexity Cryptography

/-- MinRank is hard at the point `(x, y)`, at every scale. -/
def HardAt (l : Filter Scale) (x y : ℝ) : Prop :=
  ∀ n k r : ℕ, 0 < n → x * n ≤ k → y * n ≤ r →
    ∀ᶠ s in l, s.tests.Near s.ε (minRank (s.q ^ n) (s.q ^ n) (s.q ^ k) (s.q ^ r)) (unif _)

/-- There is a pad on families of `J` matrices of size `p × m`, with `K` public families, whose noise is a compression family. -/
abbrev Tests.FamilyPad (𝒟 : Tests) (ε : ℝ) (p J m K a w : ℕ) : Prop :=
  𝒟.Pad (V := Fin J → Mat p m) ε K (compression a w)

/-- Common-support pads exist in all shapes: a secret of length `q ^ (ρ g)` serves for noise that is a factor `q ^ g` below full
rank, however large the matrices are. -/
def HasPadsOfAllShapes (l : Filter Scale) (ρ lam g₀ : ℕ) : Prop :=
  ∀ p d g : ℕ, g₀ ≤ g → ρ * g ≤ d → lam * d ≤ p → ∀ᶠ s in l,
    s.tests.FamilyPad s.ε (s.q ^ p) (s.q ^ d) (s.q ^ p) (s.q ^ (ρ * g)) (s.q ^ (p - g)) (s.q ^ (p - g))

/-- There is a noisy relation of length `K` on families of `b` matrices of size `p × m`, whose noise `L R j + Y j X` has inner
dimensions `(a, w)`. The factor `Y` is uniform, and independent of the secret and the other factors. -/
def Tests.FloodedRelation (𝒟 : Tests) (ε : ℝ) (p m b K a w : ℕ) : Prop :=
  ∃ (Ω : Type) (μ : Law Ω) (Z : Ω → (Fin b → Mat p w) → (Fin K → Fin b → Mat p m) × (Fin b → Mat p m)) (ψ : Ω → Str K)
    (L : Ω → Mat p a) (R : Ω → Fin b → Mat a m) (X : Ω → Mat w m),
    𝒟.Near ε (μ.bind fun ω => law (Z ω)) (unif _) ∧
    ∀ ω Y, (Z ω Y).2 = codeword (Z ω Y).1 (ψ ω) + fun j => L ω * R ω j + Y j * X ω

/-- The conclusion of Lemma 11.4, for all sizes up to `q ^ W`: there are such relations whose length exceeds `m / w` by a factor
`q ^ overhead`, and whose first inner dimension is a factor `q ^ gain` below `p`. -/
def HasRelations (l : Filter Scale) (W overhead gain : ℕ) : Prop :=
  ∀ p m b w, p ≤ W → m ≤ W → b ≤ W → overhead ≤ w → w ≤ m → overhead ≤ p → b + overhead ≤ p + w → ∀ᶠ s in l,
    s.tests.FloodedRelation s.ε (s.q ^ p) (s.q ^ m) (s.q ^ b) (s.q ^ (m - w + overhead)) (s.q ^ (p - gain)) (s.q ^ w)

end PlainMinRank
