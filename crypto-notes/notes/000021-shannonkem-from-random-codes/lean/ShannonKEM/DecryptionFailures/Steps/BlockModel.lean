import ShannonKEM.GeneralForm.Channel
import ShannonKEM.Specification.Fields.MinimumDistance
import ShannonKEM.DecryptionFailures.NoiseWeight.Coarse.Conditions
/-! This file defines the statements that connect the parts of the failure bound. `CoarseNoiseBound`
bounds the distribution of the weight of the noise for every key in a class. For one polynomial of
the message code, in a model of the inner blocks defined here, `One` concerns the rank of the
correct symbol and the reliability of a single block, and `Beat` bounds the probability that the
correct polynomial is not the nearest. -/
noncomputable section
namespace ShannonKEM.Slots
open Classical Counting ReedSolomon Scheme
variable {κ Ω : Type} {l G b h u : ℕ}
/-! The following definitions concern the keys. -/
/-- Four bounds on the overlap of the vectors of a key, which define a class of keys (see `In`). -/
structure Rung where (Q U o c : ℕ)
/-- The paper's q(ν) = 2^ν - 1 - ν, with ν cut off at 6. -/
def bend (v : ℕ) : ℕ := 2 ^ min v 6 - 1 - min v 6
/-- The key lies in the class `ρ`, which bounds the sum of q(ν), the excess of the multiplicities
over 6, the positions that one vector shares, and those that two vectors have in common. -/
def In [Fintype κ] (ρ : Rung) (e : Table (Fin l) κ) : Prop := (∑ x, (bend (onesAt e x) : ℚ)) ≤ ρ.Q ∧ (∑ x, ((onesAt e x - 6 : ℕ) : ℚ)) ≤ ρ.U ∧
  (∀ i, Nat.card {x // e i x = 1 ∧ 2 ≤ onesAt e x} ≤ ρ.o) ∧ ∀ i j, i ≠ j → Nat.card {x // e i x = 1 ∧ e j x = 1} ≤ ρ.c
/-- The value of `w` is always at most `l`, and for each triple `(A, B, τ)` in `As` it lies in the
interval `[A, B]` with probability at most `τ / 2^s`. -/
def WeightBounds (w : Ω → ℕ) (l s : ℕ) (As : List (ℕ × ℕ × ℕ)) : Prop := (∀ ω, w ω ≤ l) ∧ ∀ p ∈ As, (Pr fun ω => p.1 ≤ w ω ∧ w ω ≤ p.2.1) * 2 ^ s ≤ p.2.2
/-- For every key of the class `ρ`, the noise caused by a uniform vector of weight `t` obeys the
bounds `As`. -/
def CoarseNoiseBound (n l ta t : ℕ) (ρ : Rung) (s : ℕ) (As : List (ℕ × ℕ × ℕ)) : Prop := ∀ (κ : Type) [Fintype κ], Nat.card κ = n → ∀ u : Table (Fin l) κ, (∀ i, (cn fun x => u i x = 1) = ta) → In ρ u →
  WeightBounds (fun f : OfWeight κ t => Basic.noiseWeight u f.1) l s As
/-! The following definitions concern one of the two polynomials, and take the message to be 0. A
pair of symbols, of type `Num h u`, consists of a symbol of this polynomial and the `u` bits that
follow it. -/
/-- An inner message: a symbol of this polynomial, and the `u` bits that belong to the next one. -/
abbrev Num (h u : ℕ) : Type := Symbol h × Symbol u
/-- The slots `σ c r` are an additive function of the inner message `r`, and each component in which
`r` has to select slot 0 takes away `b` bits of its freedom. -/
structure Mds (σ : Fin G → Num h u → Symbol b) : Prop where
  add : ∀ c r r', σ c (r.1 + r'.1, r.2 + r'.2) = σ c r + σ c r'
  few : ∀ Z : Fin G → Prop, (cn fun r => ∀ c, Z c → σ c r = 0) ≤ 2 ^ (h + u - b * cn Z)
/-- The product by the multiplier that 32 random bits choose is additive and injective, and maps a
nonzero symbol to a nearly uniform nonzero one. -/
structure Mult (f : Symbol 32 → Symbol h → Symbol h) : Prop where
  add : ∀ g a a', f g (a + a') = f g a + f g a'
  inj : ∀ g a, f g a = 0 → a = 0
  even : ∀ a a', a ≠ 0 → (cn fun g => f g a = a') ≤ 2 ^ 32 / (2 ^ h - 1) + 1
/-- The input of an inner block consists of the noise of its components, a fresh string for each
slot, a tie-breaking value, and the bits that determine its multiplier. -/
abbrev BlockInput (Ω : Type) (G b l h : ℕ) : Type := (Fin G → Ω) × (Fin G → Symbol b → Fin l → Bit) × Symbol h × Symbol 32
/-- The paper's distance d(r). Slot 0 contributes the noise weight `w c`, and any other slot the
weight of its fresh string. -/
def dis (w : Fin G → ℕ) (σ : Fin G → Num h u → Symbol b) (X : Fin G → Symbol b → Fin l → Bit) (r : Num h u) : ℕ := ∑ c, if σ c r = 0 then w c else cn fun x => X c (σ c r) x = 1
/-- The metric of the symbol `a`: the least distance of its inner messages, clipped. -/
def sc (lo clip : ℕ) (w : Ω → ℕ) (σ : Fin G → Num h u → Symbol b) (f : Symbol 32 → Symbol h → Symbol h) (ξ : BlockInput Ω G b l h) (a : Symbol h) : ℕ :=
  max lo (min clip (⨅ e, dis (fun c => w (ξ.1 c)) σ ξ.2.1 (f ξ.2.2.2 a, e)))
variable (L : Level) (G b l u s : ℕ) (As : List (ℕ × ℕ × ℕ))
/-- The numbers `N` bound the rank and the reliability in one block, for all noise that obeys `As`. -/
def One (N : Nums) : Prop := ∀ (Ω : Type) [Fintype Ω] [Nonempty Ω] (w : Ω → ℕ) (σ : Fin G → Num L.h u → Symbol b) f, WeightBounds w l s As → Mds σ → Mult f →
  Facts (fun ξ : BlockInput Ω G b l L.h => symbolRank (sc L.lo L.clip w σ f ξ) ξ.2.2.1 0) (fun ξ => reliability L.theta (sc L.lo L.clip w σ f ξ)) L.most N
/-- For all noise that obeys `As`, the polynomial 0 fails to be the nearest with probability at most
`δ`. -/
def Beat (n e : ℕ) (δ : ℚ) : Prop := ∀ (Ω : Type) [Fintype Ω] [Nonempty Ω] (w : Ω → ℕ) (σ : Fin G → Num L.h u → Symbol b) f, WeightBounds w l s As → Mds σ → Mult f →
  ∀ v : (Fin L.k → Symbol L.h) → Fin n → Symbol L.h, Lin e v → (Pr fun ξ : Fin n → BlockInput Ω G b l L.h => ¬ Nearest v (fun i => sc L.lo L.clip w σ f (ξ i)) fun _ => 0) ≤ δ
end ShannonKEM.Slots
