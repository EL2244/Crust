import Vrf.Math.Late.Main
/-! # Pins: the engine and planting by slots, written out for players with layers -/
noncomputable section
namespace Vrf.Late.Witness
open Classical Common Common.Subgaussian Vrf.Nizk Vrf.Qrom

/-- The bound of the engine, for q slots of j calls in d layers and h classical calls. -/
theorem engineSpelled {Q K α : Type} {R : Q → Type} {C : K → Type} [Fintype K] (Γ : Game R C) (a o : Q → Bool) ν (p : Prog Q R α)
    (out : α → Γ.τ → Prop) (j q d h : ℕ) (ε : ℝ) (e : 0 ≤ ε) (ok : Γ.Ok a o ν ε) (c : Counted a o j q d h p) :
    |(mean (Γ.first a ν p) fun r => ind (out r.1 r.2 ∧ ¬ Γ.bad r.2)).toReal -
      (mean (Γ.second a ν p) fun r => ind (out r.1 r.2.1 ∧ ¬ Γ.bad r.2.1)).toReal| ≤ √(Core.work (j * q) d h * ε) :=
  engine Q K α R C Γ a o ν p out j q d h ε e ok c
/-- The bound of planting has three terms. -/
theorem plantsSpelled {G Z St P K : Type} [Fintype K] {RG : G → Type} {V : Z → Type} side once τ good (Γ : Slots V St P K)
    (p : Asker RG V St Unit P Prop) (j q d h : ℕ) (ε : ℝ) (e : 0 ≤ ε) (ok : Γ.Ok τ good ε) (c : Plays j q d h p) :
    |won (play side once τ Γ.serveL p) - won (play side once τ Γ.serveR p)| ≤
      √(Core.work (j * q) d h * ε) + lost (play side once τ Γ.serveR p) + (mean τ fun g => ind (¬ good g)).toReal :=
  plants G Z St P K RG V side once τ good Γ p j q d h ε e ok c
/-- The bounds on spoiled books and on tables that are not good. -/
theorem booksSpelled {G Z St P K : Type} {RG : G → Type} {V : Z → Type} side once (τ : PMF (Table V))
    (serve serve' : Table V → St → PMF (Out V P K)) (p : Asker RG V St Unit P Prop) :
    (∀ (n : ℕ) (η δ : ℝ), 0 ≤ η → 0 ≤ δ → Law.Calls (· matches .prove ..) p n → (∀ g s, mean (serve g s) (fun r => ind r.flag) ≤ .ofReal η) →
      (∀ g s (l : Book V St P K), (once → ∀ y ∈ l, y.1 ≠ s) → (∀ y ∈ l, y.2 ∈ (serve g y.1).support) →
        mean (serve g s) (fun r => ind (∃ k ∈ r.key, ∃ y ∈ l, k ∈ y.2.key)) ≤ l.length * .ofReal δ) →
      lost (play side once τ serve p) ≤ n * η + n ^ 2 / 2 * δ) ∧
    ∀ good : Table V → Prop, (∀ g s, good g → serve g s = serve' g s) →
      |won (play side once τ serve p) - won (play side once τ serve' p)| ≤ (mean τ fun g => ind (¬ good g)).toReal :=
  ⟨fun n η δ a b c => spoils G Z St P K Prop RG V side once τ serve p n η δ a b (by convert c using 2 <;> (rename_i x; cases x <;> rfl)),
    congr G Z St P K RG V side once τ serve serve' p⟩
/-- Any finite family of points may be overwritten. -/
theorem overwriteSpelled {Z I : Type} [Fintype Z] [Fintype I] {V : Z → Type} (ν : (z : Z) → PMF (V z)) (S : Z → Prop) (pos : Table V → I → Z)
    (a : ∀ g, Function.Injective (pos g)) (b : ∀ g i, S (pos g i)) (c : ∀ g g', (∀ z, ¬ S z → g z = g' z) → pos g = pos g') :
    ((pi ν).bind fun g => (pi fun i => ν (pos g i)).map fun y z => if e : ∃ i, pos g i = z then e.choose_spec ▸ y e.choose else g z) = pi ν :=
  overwrite Z I V ν S pos a b c
end Vrf.Late.Witness
