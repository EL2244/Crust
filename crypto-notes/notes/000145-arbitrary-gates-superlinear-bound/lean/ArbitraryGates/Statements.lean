import ArbitraryGates.Definitions
import Shared.Complexity.Definitions.PolyTime

/-! # What is proved -/

noncomputable section
namespace ArbitraryGates
open Complexity Filter Real

/-! ## The three bounds, for a function of at most `n` bits -/

section
variable {α β : Type} [Bits α] [Bits β]

/-- Every circuit with arbitrary gates for `f` has at least n (log n)ᶜ wires. -/
def NeedsManyWires (f : α → β) (n : ℕ) (c : ℝ) : Prop := ∀ s : ℕ, HasWires f s → n * logb 2 n ^ c ≤ s

/-- Even with εn common bits, some bit of `f` takes at least (log n)ᶜ probes. -/
def NeedsManyProbes (f : α → β) (n : ℕ) (ε c : ℝ) : Prop := ∀ d : ℕ, HasProbes f ⌊ε * n⌋₊ d → logb 2 n ^ c ≤ d

/-- For all k ≤ c log log n / log log log n, neither `f` nor its negation is a disjunction of 2^(εn) k-CNFs, and `f` is
not a threshold function of k-CNFs with a total weight of 2^(εn). -/
def NeedsManyCNFs (f : α → F2) (n : ℕ) (ε c : ℝ) : Prop :=
  ∀ k m : ℕ, k ≤ c * logb 2 (logb 2 n) / logb 2 (logb 2 (logb 2 n)) → m ≤ (2 : ℝ) ^ (ε * n) →
    ¬IsOrOfCNFs f k m ∧ ¬IsOrOfCNFs (fun x => 1 + f x) k m ∧ ¬IsThresholdOfCNFs f k m

end

/-! ## The lower bounds -/

/-- **Theorem 1.1 (arbitrary gates).** -/
def WireBound : Prop := ∃ c > 0, ∀ᶠ n in atTop, NeedsManyWires (sortingMap n) n c

/-- **Corollary 1.2.** For infinitely many powers of two W, the same bound holds for sorting W numbers of C log W
bits. -/
def NumberSortingBound : Prop :=
  ∃ c > 0, ∃ C ≥ 1, ∃ᶠ l : ℕ in atTop, NeedsManyWires (sortNumbers (2 ^ l) (C * l)) (2 ^ l * (C * l)) c

/-- **Theorem 5.1 (common bits).** -/
def CommonBitsBound : Prop := ∃ ε > 0, ∃ c > 0, ∀ᶠ n in atTop, NeedsManyProbes (sortingMap n) n ε c

/-- **Theorem 5.2 (disjunctions of CNFs).** -/
def CNFBound : Prop := ∃ ε > 0, ∃ c > 0, ∀ᶠ n in atTop, NeedsManyCNFs (sortingParity n) n ε c

/-- In particular the exponent does not fade: one ε serves for every constant width. -/
def OneExponentForAllWidths : Prop :=
  ∃ ε > (0 : ℝ), ∀ k, ∀ᶠ n : ℕ in atTop, ∀ m : ℕ, IsOrOfCNFs (sortingParity n) k m → (2 : ℝ) ^ (ε * n) < m

/-- **The front page.** No control string is needed: for all large `n`, there is one block length at which all three
bounds hold. They are measured in `n`, and the input has at most `n` bits, even with the string Z. -/
def SomeBlockLengthIsHard : Prop :=
  ∃ ε > 0, ∃ c > 0, ∃ L ≥ 2, L.isPowerOfTwo ∧ ∀ᶠ n in atTop, ∃ j ≥ 1, ∃ T,
    len (Keys L j T × Words L j T × Words L j T) ≤ n ∧
    NeedsManyWires (sortBlocks L j T) n c ∧ NeedsManyProbes (sortBlocks L j T) n ε c ∧
    NeedsManyCNFs (sortingForm L j T) n ε c

/-! ## The central step -/

/-- **Small circuits are not lucky (Section 2).** There is one ε such that, for every `K`, some block length of at most
2^poly(K) has this property. However many blocks there are, an ordinary circuit with Kn gates sorts less than a 2^(-εn)
fraction of the n-bit inputs. -/
def NoLuckyCircuits : Prop :=
  ∃ ε > (0 : ℝ), ∃ L ≥ 2, L.isPowerOfTwo ∧ ∃ C : ℕ, ∀ K : ℕ, ∃ j ≥ 1, blockLength L j ≤ 2 ^ (K + 2) ^ C ∧ ∀ T ≥ 1,
    let n := len (Keys L j T × Words L j T)
    ∀ guess : Keys L j T × Words L j T → Words L j T, HasCirc guess (K * n) →
      (unif _).pr (fun x => guess x = sortBlocks L j T x) < (2 : ℝ) ^ (-(ε * n))

/-- **Theorem 6.3 (the correlation bound).** Among the first `t` levels there is one at which bₜᶜ gates for each bit do
not predict the sorting form. In the paper the number of blocks is one of 2, 4, 8, …; here it is any positive number. -/
def CorrelationBound : Prop :=
  ∃ c > (0 : ℝ), ∃ L ≥ 2, L.isPowerOfTwo ∧ ∀ᶠ t in atTop, ∃ j ≥ 1, j ≤ t ∧ ∀ T ≥ 1,
    let ν := len (Words L j T)
    ∀ (guess : Keys L j T × Words L j T × Words L j T → F2) (s : ℕ),
      HasCirc guess s → s ≤ (addressLength L t : ℝ) ^ c * ν →
      correlation guess (sortingForm L j T) < (2 : ℝ) ^ (-(ν / L ^ 15 : ℝ))

/-! ## Upper bounds -/

/-- Both functions are computable in polynomial time. -/
def Explicit : Prop :=
  (PolyTime fun x : Σ n, Fin n → F2 => sortingMap x.1 x.2) ∧ PolyTime fun x : Σ n, Fin n → F2 => sortingParity x.1 x.2

/-- Sorting networks compute both functions with O(n log³ n) ordinary gates, and hence Φₙ with O(n log³ n) wires. -/
def SortingNetworkBound : Prop :=
  ∃ C : ℕ, ∀ n, let s := C * n * Nat.log 2 n ^ 3
    HasCirc (sortingMap n) s ∧ HasCirc (sortingParity n) s ∧ HasWires (sortingMap n) s

/-- At every fixed block length, O(n log² n) wires sort an input of `n` bits. -/
def BlockSortingNetworkBound : Prop :=
  ∃ C : ℕ, ∀ L ≥ 2, ∀ j T, let n := len (Keys L j T × Words L j T)
    HasWires (sortBlocks L j T) (C * n * Nat.log 2 n ^ 2)

end ArbitraryGates
