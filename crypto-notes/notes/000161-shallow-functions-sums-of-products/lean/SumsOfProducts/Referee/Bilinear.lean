import SumsOfProducts.Knowledge

/-! # What it means to divide a function between a referee and a team -/

noncomputable section

namespace SumsOfProducts

open Set

variable {Ω I J O O' : Type} [Fintype I] [Fintype J] {k : ℕ}

/-- The bilinear map with the coefficients `B`, applied to two lists of functions. -/
def bilinear (B : O → I → J → 𝔽₂) (x : I → Ω → 𝔽₂) (y : J → Ω → 𝔽₂) (o : O) : Ω → 𝔽₂ :=
  ∑ i, ∑ j, B o i j • (x i * y j)

/-- The inclusion (7.3). The referee knows the strings `y i`, and sees `x` only through the bilinear maps `B` and `B'`
under the masks `w` and `w' i`. The member `i` of the team knows `x`, the masks, and all the strings but `y i`. Whatever
the masks are, every function of `x` and `y` is a sum of functions that are known to one party each. -/
def Divides [Fintype O] (B : O → I → Fin k × J → 𝔽₂) (B' : O' → J → I ⊕ O → 𝔽₂) : Prop :=
  ∀ (Ω : Type) [Finite Ω] (x : I → Ω → 𝔽₂) (y : Fin k → J → Ω → 𝔽₂) (w : O → Ω → 𝔽₂) (w' : Fin k → O' → Ω → 𝔽₂),
    let ζ := w + bilinear B x (Function.uncurry y)
    let ζ' i := w' i + bilinear B' (y i) (Sum.elim x w)
    let referee := 𝒟 ((⋃ i, range (y i)) ∪ range ζ ∪ ⋃ i, range (ζ' i))
    let member i := 𝒟 (range x ∪ range w ∪ (⋃ i', range (w' i')) ∪ ⋃ i' ≠ i, range (y i'))
    𝒟 (range x ∪ ⋃ i, range (y i)) ≤ referee ⊔ ⨆ i, member i

end SumsOfProducts
