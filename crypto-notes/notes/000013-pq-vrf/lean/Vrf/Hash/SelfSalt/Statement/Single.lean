import Vrf.Hash.SelfSalt.Statement
/-! # Bias on late inputs, below the cost of a fork -/
noncomputable section
namespace Vrf.Hash.SelfSalt
open Classical Common Quantum.Textbook Vrf.Core
variable {w m : ℕ} {D : Type}

/-- The ideal of `Allowed`, where each slot has at most one value. -/
def AllowedOne [Fintype D] (L : ℕ) (want : (Fin m → Key w) → Node → List (Shown m L D) → Prop) (ε : ℝ) : Prop :=
  ∀ k β (C : Fin m → Set (List (Str w))), (∀ i t, (values (C i) t).Subsingleton) →
  mass (unif (Fin m × Fin L × Str w × D → Node)) {R | ∃ l : List (Fin m × Fin L × Str w × D),
    (∀ c ∈ l, c.2.2.1 ∈ values (C c.1) c.2.1) ∧ want k β (l.map fun c => (c.1, c.2.1, c.2.2.2, R c))} ≤ ε
/-- `Unbiased` against that ideal. The second term pays for two equal values among the calls before the beacon. -/
def UnbiasedOne : Prop := ∀ (w : ℕ) [Fact (w ≤ 32)] (X Msg D : Type) [Fintype D] (e : Point w Msg ↪ X) (m L s q q' : ℕ)
  (inp : Fin m → Node → D → Msg) want (ε : ℝ) (A : Owner X w m D), L < 2 ^ 32 →
  (∀ i β d i' β' d', inp i β d = inp i' β' d' → i = i' ∧ β = β' ∧ d = d') → AllowedOne L want ε →
  Calls A.first q → (∀ σ β, Calls (A.rest σ β) q') →
  steers e L inp want s A ≤ ε + q ^ 2 / 256 ^ w + q / 2 ^ 256 + m * (q' + s + 1) / 256 ^ w
/-- One output in a set T, at a fixed key, slot and datum, is allowed with the mass of T and with no less. At 136 bits an owner
of up to 2^20 keys with up to 2^60 calls on each side of the beacon shows it with chance at most that mass and 2^-15. -/
def Feed : Prop := ∀ (m L : ℕ) (D : Type) [Fintype D] (i : Fin m) (t : Fin L) (d : D) (T : Set Node),
  let want (_ : Fin m → Key 17) (_ : Node) (l : List (Shown m L D)) := ∃ y ∈ T, (i, t, d, y) ∈ l
  (∀ ε, AllowedOne L want ε ↔ mass (unif Node) T ≤ ε) ∧
  ∀ (X Msg : Type) (e : Point 17 Msg ↪ X) (s : ℕ) (inp : Fin m → Node → D → Msg) (A : Owner X 17 m D),
    m ≤ 2 ^ 20 → L < 2 ^ 32 → s < 2 ^ 60 → (∀ i β d i' β' d', inp i β d = inp i' β' d' → i = i' ∧ β = β' ∧ d = d') →
    Calls A.first (2 ^ 60) → (∀ σ β, Calls (A.rest σ β) (2 ^ 60)) → steers e L inp want s A ≤ mass (unif Node) T + 1 / 2 ^ 15
end Vrf.Hash.SelfSalt
