import ShannonKEM.DecryptionFailures.NoiseWeight.SwappingHalves
import ShannonKEM.DecryptionFailures.NoiseWeight.Coarse.OverlapConditions
/-! The conditions of the coarse bound. The positions are split into a *zone*, which has all
positions that vectors of the key share, and the rest, where the vectors are disjoint. Each of the
`l` vectors has `o` ones in the zone and `a` outside, and `e` positions outside are empty. `Out` and
`Zone` are inequalities between tables indexed by the noise weight, and `Chain` strings them
together. `Split` and `Chained` state what follows, and are proved in `OnePass.lean` and
`EveryKey.lean`. -/
noncomputable section
namespace ShannonKEM.NoiseLaw
open Classical Counting Scheme
/-- This is the condition for one more error outside the set of positions `α` of `Split`, which
contains all shared positions. The functions `P`, `F` and `F'` bound the values for `T - 1`, `T` and
`T + 1` errors. -/
def Out (l a e T : ℕ) (P F F' : ℕ → ℚ) : Prop := ∃ v g : ℕ → ℚ, (∀ w, w < l → F (w + 1) ≤ v w ∧ F w + g (w + 1) ≤ v (w + 1)) ∧
  ∀ w, w ≤ l → l * a * v w + e * F w ≤ a * (w * g w) + T * P w + (l * a + e - T) * F' w
/-- This is the condition for one error fewer inside the set of positions `α` of `Split`. The value
is `W - s * cut` for `j + 1` errors and `W' - s' * cut` for `j` errors, where `cut` counts the
positions shared by a secret vector whose noise bit is one and a secret vector whose noise bit is
zero. -/
def Zone (l a e o c Q T j : ℕ) (F W W' : ℕ → ℚ) (s s' : ℚ) : Prop := ∃ (v g y : ℕ → ℚ) (r p η : ℚ),
  (0 ≤ s ∧ 0 ≤ s' ∧ p ≤ s * (2 * o - 2 * c - j) ∧ (j + 1) * (l * a + e + 1 - T) * s' ≤ T * (η + (l * o - 4 * o + 2 * c) * s)) ∧
  (∀ w, w + 2 ≤ l → W (w + 2) + W w ≤ 2 * W (w + 1) + p + y w ∧ W (w + 2) + W w ≤ 2 * W (w + 1) + p + y (w + 2)) ∧
  (∀ w, w < l → W (w + 1) ≤ v w ∧ W w + g (w + 1) ≤ v (w + 1) ∧ y (w + 1) ≤ 2 * y w ∧ y w ≤ 2 * y (w + 1)) ∧
  ∀ w, w ≤ l → 0 ≤ y w ∧ r ≤ W w ∧ g w + η + 2 * W w ≤ 2 * v w + p + y w ∧ η ≤ 2 * p + 3 * y w ∧
    T * (l * o * v w + Q * y w - o * (w * g w) - j * r) ≤ (j + 1) * (l * a + e + 1 - T) * (W' w - F w)
/-- All the conditions that are left when `j` errors lie inside the zone and `T` outside. Each step
moves one error out. With none inside, the value at noise weight 0 has to be at most `z`. -/
def Chain (l a e o c Q : ℕ) (z : ℚ) : ℕ → ℕ → (ℕ → ℚ) → (ℕ → ℚ) → (ℕ → ℚ) → ℚ → Prop
  | 0, T, _, F, W, s => ∃ W' s', Zone l a e o c Q T 0 F W W' s s' ∧ W' 0 ≤ z
  | j + 1, T, P, F, W, s => ∃ W' s' F', Zone l a e o c Q T (j + 1) F W W' s s' ∧ Out l a e T P F F' ∧ Chain l a e o c Q z j (T + 1) F F' W' s'
/-- This states the bound on the distribution of the noise weight when the positions are split into
a set `α`, which contains all shared positions, and the rest `β`. -/
def Split : Prop := ∀ (l a e o c Q t : ℕ) (z s : ℚ) (P φ W : ℕ → ℚ) (α β : Type) [Fintype α] [Fintype β] (u : Table (Fin l) (α ⊕ β)), Nat.card α = l * o → Nat.card β = l * a + e →
  (∀ i, (cn fun x => u i (.inl x) = 1) = o ∧ (cn fun x => u i (.inr x) = 1) = a) → (∀ x, Basic.mu u (.inr x) ≤ 1) → (∑ x, (2 : ℚ) ^ Basic.mu u (.inl x)) ≤ 2 * (l * o) + Q →
  (∀ i k, i ≠ k → (cn fun x => u i (.inl x) = 1 ∧ u k (.inl x) = 1) ≤ c) →
  l * a + e + 3 * t ≤ 2 * e → Chain l a e o c Q z t 0 P φ W s → (∑ f : OfWeight (α ⊕ β) t, φ (Basic.noiseWeight u f.1)) ≤ z * Nat.choose (l * a + e) t
/-- This states the bound on the distribution of the noise weight for every key that passes the
overlap test. -/
def Chained : Prop := ∀ (l a e o c Q t : ℕ) (C : OverlapBounds) (z s : ℚ) (P φ W : ℕ → ℚ), C.B2 ≤ o → C.B3 ≤ c → C.B1 ≤ l * o + (l * a + e) + l * (o + a) + Q → l * a + e + 3 * t ≤ 2 * e →
  Chain l a e o c Q z t 0 P φ W s → ∀ (κ : Type) [Fintype κ], Nat.card κ = l * o + (l * a + e) → ∀ u : Table (Fin l) κ, (∀ i, (cn fun x => u i x = 1) = o + a) → Passes C u →
  (∑ f : OfWeight κ t, φ (Basic.noiseWeight u f.1)) ≤ z * Nat.choose (l * a + e) t
end ShannonKEM.NoiseLaw
