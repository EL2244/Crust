import Vrf.Transparency.Statement.Merkle
import Vrf.Transparency.Statement.Finder
import Vrf.Transparency.Cipher.Statement.Totals
/-! # Pins: what one root fixes, what a finder may call, and where a total passes 1/2 -/
noncomputable section
namespace Vrf.Transparency.Witness
open Common Vrf.Nizk Merkle

/-- Two accepted paths for one label show one key and one leaf, and an accepted path shows the key and the leaf of its tree. -/
theorem roots_pin : (OneRoot ↔ ∀ (Pk Y D N : Type) (T : Tree Pk Y D N) root pk pk' π π', T.Accepts root pk π → T.Accepts root pk' π' →
      π.y = π'.y → (∀ b ∈ suspects (T.points pk π) (T.points pk' π'), ¬ T.Holds b) → pk = pk' ∧ π.leaf = π'.leaf) ∧
    (Binds ↔ ∀ (Pk Y D N : Type) (T : Tree Pk Y D N) pk pk' l πs y v, T.Apart → (l.map (·.1)).Nodup →
      T.Shows (T.root pk l) pk' πs y v → (∀ b ∈ T.against pk l pk' πs, ¬ T.Holds b) → pk' = pk ∧ v = find l y) :=
  ⟨Iff.rfl, Iff.rfl⟩
/-- The extractor of a finder simulates no proof and makes no call for guesses. -/
theorem extractor_pin {G S W Z P K α β δ : Type} {RG : G → Type} {V : Z → Type} {rel : S → W → Prop} (Γ : System rel V P K)
    (B : World RG V α) (size m) (X : Trier RG V S W P K β) (f : World RG V δ) (n q p) (h : FinderCosts Γ B size m X f n)
    (a : Law.Calls Sum.isRight B q) (b : Leaves (size · ≤ p) B) : X.Fits q 0 (p + m) ∧ Law.Calls (· matches .guesses) X 0 :=
  ⟨(h q p a b).1, (h q p a b).2.1⟩
/-- A total that reaches `2^n` is at most 1/2 there and above 1/2 at twice the work. -/
theorem reaches_pin (b : ℝ → ℝ) (n : ℕ) : Post.Reaches b n ↔ (∀ W, 0 ≤ W → W ≤ 2 ^ n → b W ≤ 1 / 2) ∧ 1 / 2 < b (2 ^ (n + 1)) := Iff.rfl
end Vrf.Transparency.Witness
