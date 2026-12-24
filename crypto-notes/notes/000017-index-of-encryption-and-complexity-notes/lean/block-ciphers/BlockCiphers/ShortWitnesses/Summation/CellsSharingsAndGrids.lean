import Mathlib
import BlockCiphers.ShortWitnesses.Summation.CiphertextsSharesAndSummation

/-! Shares and keys are built from four structures defined here. `Cells` gives positions, restrictions of bit
strings to them, and basic functions; a `Sharing` distributes one function over the cells; a `Grid` splits functions
over the positions according to the owners of cells. An `Encoding` is a perfect randomized encoding of degree three.
-/

open scoped Classical

noncomputable section

namespace Pke.Kdm

/-- The word z satisfies the literal of j. -/
abbrev On {Lt B : Type} (z : Lt → F2) (j : (Lt × F2) × B) : Prop := j.1.2 = z j.1.1

/-- Words are bit strings indexed by Lt. A cell consists of a position and a value of the restriction of words
to that position. -/
structure Cells : Type 1 where
  (Θ Lt U : Type) (Fs : Str)
  [finΘ : Fintype Θ] [finLt : Fintype Lt] [finU : Fintype U] [neΘ : Nonempty Θ] [neLt : Nonempty Lt]
  restr : (Lt → F2) → Θ → Fs
  basic : (Lt → F2) → U → F2

attribute [instance] Cells.finΘ Cells.finLt Cells.finU Cells.neΘ Cells.neLt

namespace Cells
variable (g : Cells) {O : Type}

/-- The type of words. -/
abbrev Word : Type := g.Lt → F2
/-- One coefficient vector per cell. -/
abbrev Shares : Type := g.Θ × g.Fs → g.U → F2
/-- The space spanned by the basic functions. -/
abbrev span : Submodule F2 (g.Word → F2) := Submodule.span F2 (Set.range fun u z => g.basic z u)

/-- Φ is a sum over the positions of functions in the span, each being zero outside the cells that j owns. -/
def Owned (own : g.Θ × g.Fs → O) (j : O) (Φ : g.Word → F2) : Prop :=
  ∃ T : g.Θ → g.Word → F2, (∀ θ, T θ ∈ g.span) ∧ ∑ θ, T θ = Φ ∧ ∀ θ z, own (θ, g.restr z θ) ≠ j → T θ z = 0

/-- A random sharing of a function of words. The value at z is recovered from the shares at the cells of z.
If multiples of functions Φ j owned by j are added, the share of each cell changes by a fixed vector times
the bit of the owner of that cell. -/
structure Sharing (O : Type) [Fintype O] : Type 1 where
  Coin : Type
  [finite : Finite Coin] [nonempty : Nonempty Coin]
  deal : Coin → (g.Word → F2) → g.Shares
  corr : (g.Θ × g.Fs → O) → (O → g.Word → F2) → g.Shares
  opens : ∀ σ, ∀ Ψ ∈ g.span, ∀ z, ∑ θ, ∑ u, g.basic z u * deal σ Ψ (θ, g.restr z θ) u = Ψ z
  switch : ∀ own Ψ Φ, (∀ j, g.Owned own j (Φ j)) → ∀ β : O → F2,
    (law fun σ c => deal σ Ψ c + β (own c) • corr own Φ c) = law fun σ => deal σ (Ψ + ∑ j, β j • Φ j)

attribute [instance] Sharing.finite Sharing.nonempty

end Cells

/-- Products of four functions of C lie in the span of the basic functions. The product of zero X j with a
function vanishing at X is owned by j. -/
structure Grid (D : Type) : Type 1 extends Cells where
  C : Submodule F2 ((Lt → F2) → F2)
  zero : (Lt → F2) → D → (Lt → F2) → F2
  own : (Lt → F2) → Θ × Fs → D
  restr_affine : IsAffine restr
  one_mem : 1 ∈ C
  coord_mem : ∀ l, (fun z => z l) ∈ C
  zero_mem : ∀ X j, zero X j ∈ C
  zero_self : ∀ X j, zero X j X = 1
  pow_le : C ^ 4 ≤ toCells.span
  split : ∀ X j, ∀ Ξ ∈ C ^ 4, Ξ X = 0 → toCells.Owned (own X) j (zero X j * Ξ)

/-- A perfect encoding of degree 3 that uses exactly E coins and outputs exactly E bits. For two inputs with
equal value, swap x x' matches their coins. -/
structure Encoding {α : Type} [Bits α] (f : α → F2) (E : ℕ) : Type where
  enc : α × (Fin E → F2) → Fin E → F2
  dec : (Fin E → F2) → F2
  swap : α → α → Equiv.Perm (Fin E → F2)
  deg : ∀ e, DegLE (fun p => enc p e) 3
  dec_circ : HasCirc dec E
  dec_enc : ∀ p, dec (enc p) = f p.1
  enc_swap : ∀ x x' ρ, f x = f x' → enc (x', swap x x' ρ) = enc (x, ρ)

end Pke.Kdm
