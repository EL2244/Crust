import LogDepthKeys.Statements
import LogDepthKeys.Classes.Definitions

/-! # Other classes and other assumptions -/

noncomputable section

namespace LogDepthKeys

open Complexity Filter Real

/-- What else holds of the protocols of Theorem 1.1. -/
structure HandlesAllCases (c : ℝ) (P : ℕ → Protocol) : Prop where
  /-- One protocol serves for every hard problem (Section 2.1). With no assumption, all of `NC^(1+c)` reduces to any
  eavesdropper who has a noticeable advantage at all large sizes. -/
  reduces : ∀ (E : ∀ n, Str (P n).length → F2) (K : ℕ), (∀ᶠ n : ℕ in atTop, 1 / n ^ K ≤ advantage (P n).session (E n)) →
    ∀ g ∈ Family.NC (1 + c), g.ReducesTo (Family.mk _ E)
  /-- Theorem 6.2. They are infinitely often secure against every closed class that does not contain `NC^(1+c)`. -/
  other_classes : ∀ 𝒞 : Set Family, ClosedUnderReductions 𝒞 → ¬Family.NC (1 + c) ⊆ 𝒞 → InfinitelyOftenSecure P 𝒞
  /-- Section 5. They are secure at all large sizes, if some family in `NC^(1+c)` needs depth `ω(log n)`. -/
  all_sizes : ∀ g ∈ Family.NC (1 + c), (∀ K : ℕ, ∀ᶠ n : ℕ in atTop, ¬HasCircuitOfDepth (g.fn n) (K * logb 2 n)) →
    HiddenFromNC1 (fun n => (P n).session) Set.univ

/-- **Theorem 6.2 and Section 5.** The same protocols meet Theorem 1.1 and all of the above. -/
def OtherAssumptions : Prop := ∃ c > (0 : ℝ), ∃ P : ℕ → Protocol, IsLogDepthKeyAgreement P ∧ HandlesAllCases c P

/-- **Theorem 6.2, continued.** It applies to `NC¹`, `L/poly`, `⊕L/poly` and `AC¹`. -/
def ClosedClasses : Prop := ∀ 𝒞 ∈ [Family.NC 1, Family.L, Family.ParityL, Family.AC1], ClosedUnderReductions 𝒞

/-- **A function that is only just too deep** (Section 2.1). For every `e > 1`, the assumption `NC ≠ NC¹` says that some
family of depth `O(logᵉ n)` is outside `NC¹`. So it does not matter whether it is read for languages or for families. -/
def JustTooDeep : Prop := ∀ e > (1 : ℝ), (Separation ↔ ¬Family.NC e ⊆ Family.NC 1)

/-- **The assumption follows from that of Degwekar, Vaikuntanathan and Vasudevan** (Section 1). -/
def WeakerAssumption : Prop := Family.ParityL ⊆ Family.NC 2 ∧ (¬Family.ParityL ⊆ Family.NC 1 → Separation)

/-- **The assumption holds if some context-free language cannot be recognized in logarithmic depth** (Section 1). -/
def ContextFreeExample : Prop := ∀ L : Lang, Language.IsContextFree L → L ∈ NC 2 ∧ (L ∉ NC 1 → Separation)

/-- The same for any alphabet, whose letters are written as blocks of bits. -/
def ContextFreeAnyAlphabet : Prop :=
  ∀ (T : Type) (L : Language T), L.IsContextFree → ∀ (k : ℕ) (letter : Str k → T),
    Family.ofLanguage L letter ∈ Family.NC 2 ∧ (Family.ofLanguage L letter ∉ Family.NC 1 → Separation)

/-- **These protocols need the assumption** (Section 5). If `NC = NC¹`, their attack runs in logarithmic depth. -/
def BrokenByCollapse : Prop :=
  ∀ P : ℕ → Protocol, IsLogDepthKeyAgreement P → ¬Separation → ∃ K : ℕ, ∀ᶠ n : ℕ in atTop,
    ∃ E, HasCircuitOfDepth E (K * logb 2 n) ∧ 1 / 2 - (n : ℝ) ^ (-logb 2 n / 2) ≤ advantage (P n).session E

end LogDepthKeys
