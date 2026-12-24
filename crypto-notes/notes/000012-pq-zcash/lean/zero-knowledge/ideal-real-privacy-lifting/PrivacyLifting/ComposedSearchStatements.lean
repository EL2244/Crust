import PrivacyLifting.Statements
/-! Statements: search with h = g∘f, and reopening on equal list names. -/
open Finset Classical
namespace SearchSampler noncomputable section variable {X V : Type}
def unif (Y : Type) [Fintype Y] : Y → ℝ := fun _ => 1 / Fintype.card Y
def Many {n : ℕ} (a : Fin n → X) : Prop := n ≤ 2 * (univ.image a).card             -- at least n/2 values
def Game {k l : ℕ} (g : X → V) (t : Fin k → X) (s : Fin l → X) : Prop := Miss (g ∘ t) (g ∘ s) ∧ Many t ∧ Many s
/-- Search with h = g∘f, any f: words and g have any joint law μ; tries (law Q) and table (T³) are independent of them. -/
def SearchComposed : Prop := ∀ (W X V Ω : Type) [Fintype W] [Fintype Ω] (f : W × W × W → X) (g : Ω → X → V) (T : W → ℝ) (Q : W × W → ℝ) (μ : Ω → ℝ)
  (N N' n n' ρ : ℕ) (w : Ω → Fin ρ → W) (ε' ε'' εg : ℝ), IsLaw T → IsLaw Q → IsLaw μ → 2 * √N + 1 ≤ n → 2 * √N' + 1 ≤ n' → let ν := both T (both T T)
  (∀ r, pr (both μ (iid Q n')) (fun z => Rep fun i => f (w z.1 r, z.2 i)) ≤ ε') → pr (iid ν n) (fun b => Rep fun j => f (b j)) ≤ ε'' →
  (∀ r, pr (both μ (both (iid Q N') (iid ν N))) (fun z => Game (g z.1) (fun i => f (w z.1 r, z.2.1 i)) (fun j => f (z.2.2 j))) ≤ εg) →
  pr (both μ (both (iid (iid Q N') ρ) (iid ν N))) (fun z => ∃ r, Miss (fun i => g z.1 (f (w z.1 r, z.2.1 r i))) (fun j => g z.1 (f (z.2.2 j))))
    ≤ 5 * ε'' + ρ * (5 * ε' + εg)
/-- Lists s, t are fixed; g is g₀ on A and uniform elsewhere. -/
def RandG : Prop := ∀ (X V : Type) [Fintype X] [Fintype V] [Nonempty V] (N N' : ℕ) (s : Fin N → X) (t : Fin N' → X) (A : Finset X) (g₀ : X → V),
  Many s → Many t → 4 * A.card ≤ min N N' → 4 ∣ N → 4 ∣ N' → let δ : ℝ := 1 / Fintype.card V
  pr (unif (X → V)) (fun g => Miss (A.piecewise g₀ g ∘ t) (A.piecewise g₀ g ∘ s)) ≤ N * δ / 2 + Real.exp (-δ * N * N' / 32)
/-- RandG in the shape of ε_g: a program with coins c asks uniform g on A and names w, both fixed by the answers; lists use fresh coins (law ξ). -/
def Asked : Prop := ∀ (C Z W X V : Type) [Fintype C] [Fintype Z] [Fintype X] [Fintype V] [Nonempty V] (κ : C → ℝ) (ξ : Z → ℝ) (N N' : ℕ) (s : Z → Fin N → X)
  (t : W → Z → Fin N' → X) (A : C × (X → V) → Finset X) (w : C × (X → V) → W), IsLaw κ → IsLaw ξ → (∀ ω, 4 * (A ω).card ≤ min N N') → 4 ∣ N → 4 ∣ N' →
  (∀ c g g', (∀ x ∈ A (c, g), g' x = g x) → A (c, g') = A (c, g) ∧ w (c, g') = w (c, g)) → let δ : ℝ := 1 / Fintype.card V
  pr (both (both κ (unif (X → V))) ξ) (fun z => Game z.1.2 (t (w z.1) z.2) (s z.2)) ≤ N * δ / 2 + Real.exp (-δ * N * N' / 32)
def Heads : Prop := ∀ (W : Type) [Zero W] (H : Hs W) (P : W → Prop), (∀ x y z w u v, L H [x, y, z] = L H [w, u, v] → Gather H (L H [x, y, z]) (L H []) (L H [w])) ∧ ∀ n m, (∃ x, P x) → Opens H n m → (∀ w ∈ m, ∃ x y z u v, P x ∧ P y ∧ P z ∧ L H [x, y, z] = L H [w, u, v]) → Stamp H P n
end end SearchSampler
