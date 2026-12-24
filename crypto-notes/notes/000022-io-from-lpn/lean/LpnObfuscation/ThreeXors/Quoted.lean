import Mathlib
import ThreeXors.Statements.GeneralTheorem
import ThreeXors.Statements.Quantum

/-! # The demands of Three XORs, against circuits with extra gates (Section 8.2)

These definitions and statements are those of the Lean proof of Three XORs, in its own vocabulary, except that every attacker
may use the extra gates `G`. The file is a step of the proof and need not be trusted. -/
namespace LpnObfuscation.Quoted
open ThreeXors CircuitObfuscation Classical
open Generic (all inv Tables Window Blind Span Steps In IsNode tiers steps path setOf U Room place)

variable (G : ExtraGates.Gates)

/-- No circuit of size s with the extra gates G distinguishes X from Y with advantage above ε. -/
def Ind {Ω Ω' ι : Type} (l : List Ω) (X : Ω → Bits ι) (l' : List Ω') (Y : Ω' → Bits ι) (s : ℕ) (ε : ℚ) : Prop :=
  ∀ A : Bits ι → Bits Unit, ExtraGates.HasCircuit G A s →
    let d := prob l (fun ω => A (X ω) () = 1) - prob l' fun ω => A (Y ω) () = 1
    d ≤ ε ∧ -d ≤ ε

/-- The value of X at a uniform key is indistinguishable from a uniform string. -/
def Pseudorandom {r : ℕ} {ι : Type} (X : Fin (r + 1) → Bits ι) (s : ℕ) (ε : ℚ) : Prop :=
  Ind G (List.finRange _) X (all fun _ => True) id s ε

/-! ## The three demands -/

/-- **(Pads)** -/
def Pads (κ ω z n s : ℕ) (ε : ℚ) : Prop :=
  ∀ col : Steps → Fin n → ℕ, (∀ μ x r, In κ ω z r x.val → col μ x < Generic.columns κ ω z r) →
  ∀ e ≤ tiers κ * steps κ, ∀ (D : Window n) (S : Steps × Fin ω → Window n),
  let Y := all fun η : Steps × Fin ω => IsNode κ ω z η.1 ∧ η.1.length < e
  let Mask := Span fun g => ∃ ν, IsNode κ ω z ν ∧ ν.length = e ∧ Blind (fun x => D x ∨ path κ ω z col ν x) g
  ∃ (r : ℕ) (P Q : Fin (r + 1) → Steps × Fin ω → Bits (Fin (4 * (ω * (ω * z)))) → Table n),
    (∀ k, ∀ η ∈ Y, ∀ α, Blind (fun x => D x ∨ setOf κ ω z col η.1 x ∧ ¬S η x) (P k η α) ∧
      Blind (fun x => D x ∨ setOf κ ω z col η.1 x ∧ S η x) (Q k η α)) ∧
    Ind G (pairs (List.finRange (r + 1)) (all fun ζ : Tables _ n => ∀ α β, Mask (ζ α β)))
      (fun (k, ζ) => Tables.flat fun α β x => ζ α β x + (Y.map fun η => P k η α x * Q k η β x).sum)
      (all fun t : Tables _ n => ∀ α β, Blind D (t α β)) Tables.flat s ε

/-- **(Shallow)** -/
def ShallowWeakPrf (n w D L : ℕ) : Prop :=
  ∃ (lam π : ℕ) (f : Bits (Fin (lam + π)) → Fin 2), lam ≤ 2 ^ w ∧ π ≤ 2 ^ w ∧
    (∃ base c o, ∀ x, f x = level (w := 2 ^ w) base c x D o) ∧ HasProgram f (2 ^ w) ∧
    ∃ (r : ℕ) (H : Fin (r + 1) → Bits (Fin lam) → Fin (2 ^ (4 * n + 3)) → Bits (Fin π)),
      (∀ ρ a i, ∃ (p : ℕ) (g : Fin 2 → Fin 2), ∀ k, H ρ k a i = g (nth k p)) ∧
      Ind G (ι := Fin (2 ^ (4 * n + 3)) × Fin π ⊕ Fin (2 ^ (4 * n + 3))) (pairs (List.finRange (r + 1)) (bits lam))
        (fun (ρ, k) => Sum.elim (fun (a, i) => H ρ k a i) fun a => f (append k (H ρ k a)))
        (pairs (pairs (List.finRange (r + 1)) (bits lam)) (bits _))
        (fun ((ρ, k), y) => Sum.elim (fun (a, i) => H ρ k a i) y) (2 ^ L) (inv L)

/-- **(Hint)** -/
def HintIsHard (y L : ℕ) : Prop := ¬ExtraGates.HintSolved G (2 ^ y) ((2 ^ y) ^ 3) (2 ^ L)

/-- The hypothesis of the construction in the setting (W, j), at the scale z and the level L. -/
def Hypothesis (κ W j z L : ℕ) : Prop :=
  Pads G κ (2 ^ j) z (U κ j * z) (2 ^ L) (inv L) ∧ ShallowWeakPrf G (U κ j * z) (W * z) W L ∧
    HintIsHard G ((W + 1) * z) L

/-! ## Sufficient conditions -/

/-- A matrix with low rank at two scales gives pads (Proposition 8.1). -/
def IdentityGivesPads : Prop := ∀ κ j z n T τ Λ b s ε, Room κ j z n T (τ + 1) Λ → b ≤ 2 ^ j * z →
  (∀ f, b ≤ f → f ≤ 2 * n → ∃ (r : ℕ) (θ : Fin (r + 1) → Tables n n),
    Pseudorandom G (fun k => (θ k).flat) s ε ∧
    ∀ k (p : Fin n → Option (Fin T × Fin f)), (∀ ξ ξ' i i' c, p ξ = some (i, c) → p ξ' = some (i', c) → ξ = ξ') →
      ∀ a, ∃ e : Fin (2 ^ (τ * f + 2 ^ j * z)) → Bits (Fin n) → (Fin T → Bits (Fin f)) → Fin 2,
      ∀ o, ∃ (W : Fin (2 ^ (τ * f + 2 ^ j * z)) → (Fin T → Bits (Fin f)) → Fin 2)
          (h : Fin (2 ^ Λ) → Fin T → Bits (Fin n) → (Fin T → Bits (Fin f)) → Fin 2),
        (∀ ι i x y y', (∀ i', i' ≠ i → y i' = y' i') → h ι i x y = h ι i x y') ∧
        ∀ x y, θ k a (place p o y) x = (sum _ fun c => e c x y * W c y) + sum _ fun ι => prod _ fun i => h ι i x y) →
  Pads G κ (2 ^ j) z n s (((2 ^ (2 ^ j * z) : ℕ) : ℚ) * ε)

/-- The generalized hint problem of φ, with v + 1 hidden bits and labels of M bits, is solved in size Z
(Definition 8.3). -/
def PlantedSolved {p v M : ℕ} (φ : Bits (Fin p ⊕ Fin (v + 1)) → Bits (Fin (v + 1) × Fin M)) (Z : ℕ) : Prop :=
  ∃ (r : ℕ) (S : Fin (r + 1) → Bits (Fin p ⊕ Fin (v + 1) × Fin 2 × Fin M) → Bits Unit),
    (∀ ω, ExtraGates.HasCircuit G (S ω) Z) ∧ ∀ ρ x, 1 / 2 + 1 / (Z : ℚ) ≤
      prob (pairs (List.finRange (r + 1)) (tuples (tuples (bits M) 2) (v + 1))) fun (ω, z) =>
        S ω (Sum.elim ρ fun (a, b, j) => if b = x a then φ (Sum.elim ρ x) (a, j) else z a b j) () = x 0

/-- A solver for the hint problem solves every generalized hint problem whose map has a small ordinary circuit. -/
def HintIsUniversal : Prop := ∀ p v M T s Z (φ : Bits (Fin p ⊕ Fin (v + 1)) → Bits (Fin (v + 1) × Fin M)),
  HasCircuit φ T → v + 1 ≤ M → T + p ≤ s → ExtraGates.HintSolved G M s Z → PlantedSolved G φ Z

end LpnObfuscation.Quoted
