import ThresholdCircuits.Regions.Strings
import ThresholdCircuits.Tower.Defs
import ThresholdCircuits.Expansions.Defs

/-!
# Dividing a tiling into regions

This file states what the paper's section "Regions" achieves, and `Regions/Main.lean` proves it from rerouting.

After `J` stages, a tiling on `V (n + J)` has become a sum of networks on `V n`, whose vertices are the regions. Each
edge carries a string of tokens in each direction. The lengths of the strings vary from term to term. In total they are
shorter, by a factor of about `2 ^ J`, than the tokens of the tiling, while the work inside the regions has hardly
grown.
-/

noncomputable section

namespace ThresholdCircuits

open Finset Shared

/-- What each vertex receives along an edge (`false`) is what its neighbour sends (`true`). -/
def Matched {Gen V α : Type} (act : Gen → V → V) (s : V → Gen × Bool → α) : Prop :=
  ∀ v g, s v (g, false) = s (act g v) (g, true)

/-- The entry of a vertex of a tiling, as a function of its input, its own token and those of its neighbours. It has at
most `2 N` binary digits, and a formula of size `s` and degree `m`. -/
structure IsTemplate {Gen Ω I : Type} {N : ℕ} (code : Code (Bits N)) (cells : Ω → I → ℕ) (s m : ℕ)
    (T : Ω → Bits N → (Gen → Bits N) → ℤ) : Prop where
  abs_le : ∀ ω z nb, |T ω z nb| ≤ 2 ^ (2 * N)
  cheap : Cheap (fun x : Ω × (Option Gen → Bits N) => Sum.elim (cells x.1) (code.cells x.2)) s m
    fun x => T x.1 (x.2 none) fun g => x.2 (some g)

/-- A sum of networks on `V n`. The vertices of the original graph are `Top`, and each of them has an input in `Ω`. -/
structure Regions (𝒯 : Tower) (n : ℕ) (Top Token Ω : Type) where
  /-- There is one network for each branch, that is, for each sequence of kept colours. -/
  Branch : Type
  /-- The original vertices in one region. -/
  Child : Type
  /-- A few bits that tell a region about its place in the tower. -/
  Place : Type
  /-- What a region reports about the outcomes of its routers. -/
  Label : Type
  /-- The linear inequalities that the labels must satisfy. -/
  Check : Type
  [branchFintype : Fintype Branch] [childFintype : Fintype Child] [placeFintype : Fintype Place]
  [labelFintype : Fintype Label] [checkFintype : Fintype Check]
  /-- No string is longer than this. -/
  bound : ℕ
  child : Branch → 𝒯.V n × Child ≃ Top
  place : Branch → 𝒯.V n → Place → Bool
  /-- All regions have the same entries. -/
  entry : Branch → Label → (Child → Ω) → (Place → Bool) → (𝒯.Gen × Bool → List Token) → ℤ
  counters : Label → Counters
  check : Label → Check → ℤ
  least : Branch → Check → ℤ

namespace Regions

attribute [instance] branchFintype childFintype placeFintype labelFintype checkFintype

variable {𝒯 : Tower} {n : ℕ} {Top Token Ω I : Type} (𝓡 : Regions 𝒯 n Top Token Ω)

/-- The labels pass the checks, which say above all that the colours were chosen greedily. -/
def Valid (b : 𝓡.Branch) (d : 𝒯.V n → 𝓡.Label) : Prop := ∀ k, 𝓡.least b k ≤ ∑ v, 𝓡.check (d v) k

/-- A term consists of a branch and, for each region, a label and the strings on its edges. -/
abbrev Term : Type := 𝓡.Branch × (𝒯.V n → 𝓡.Label × (𝒯.Gen × Bool → Str Token 𝓡.bound))

open Classical in
/-- The value of a term on the input `y`. -/
def value (y : Top → Ω) (t : 𝓡.Term) : ℤ :=
  if 𝓡.Valid t.1 (fun v => (t.2 v).1) ∧ Matched 𝒯.act fun v k => ((t.2 v).2 k).1 then
    ∏ v, 𝓡.entry t.1 (t.2 v).1 (fun c => y (𝓡.child t.1 (v, c))) (𝓡.place t.1 v) fun k => ((t.2 v).2 k).1
  else 0

/-- The cells of the input of a region. -/
def cells (cells : Ω → I → ℕ) (ω : (𝓡.Child → Ω) × (𝓡.Place → Bool)) : 𝓡.Child × I ⊕ 𝓡.Place → ℕ :=
  Sum.elim (fun p => cells (ω.1 p.1) p.2) fun p => (ω.2 p).toNat

/-- The regions `𝓡` are what `J` stages make of the tiling with the template `T`, in the rounds `R`. -/
structure IsDivision {J N : ℕ} (𝓡 : Regions 𝒯 n (𝒯.V (n + J)) (Bits N) Ω) (cost : 𝓡.Label → ℕ)
    (T : Ω → Bits N → (𝒯.Gen → Bits N) → ℤ) (code : Code (Bits N)) (cells : Ω → I → ℕ) (R : Rounds)
    (C s m few : ℕ) : Prop where
  /-- The tiling expands into the terms. -/
  expands : ∀ y,
    Expands R.count (𝒯.tiling fun v => T (y v)) (fun t : 𝓡.Term => ∑ v, 𝓡.counters (t.2 v).1) (𝓡.value y) 1
  /-- The cost of a region bounds its degree. -/
  cheap : ∀ b d, CheapOnStrings code (𝓡.cells cells) s (m * cost d) fun ω => 𝓡.entry b d ω.1 ω.2
  /-- It also bounds `2 ^ J` times the length of its strings. -/
  short : ∀ b d ω p x, 𝓡.entry b d ω p x ≠ 0 → ∀ k, 2 ^ J * ((x k).length + 1) ≤ cost d ∧ (x k).length ≤ 𝓡.bound
  /-- The total cost is about the number of vertices of the tiling. -/
  total : ∀ b d, 𝓡.Valid b d →
    ∑ v, (cost (d v) : ℝ) ≤ C * (J + 1) ^ 2 * Fintype.card (𝒯.V (n + J)) + R.excess (∑ v, 𝓡.counters (d v))
  /-- Everything else is at most exponential in `J`, or at most `few`. -/
  cards : ∀ x ∈ [Fintype.card 𝓡.Branch, Fintype.card 𝓡.Child, Fintype.card 𝓡.Place, 𝓡.bound], x ≤ 2 ^ (C * (J + 1))
  checks : Fintype.card 𝓡.Check ≤ C * (J + 1)
  labels : Fintype.card 𝓡.Label ≤ few
  bounds : ∀ d, cost d ≤ 2 ^ (C * (J + 1)) ∧ (𝓡.counters d).Bounded few ∧ ∀ k, |𝓡.check d k| ≤ few

end Regions

/-- **Tilings can be divided into regions.** The functions `size` and `degree` of the width `N` of a token say what the
routers add to the formulas. The rounds are cheap, and they do not depend on the tiling. -/
def Tower.HasRegions (𝒯 : Tower) (code : ∀ N, Code (Bits N)) (size degree : ℕ → ℕ) : Prop :=
  ∃ (C : ℕ) (few : ℕ → ℕ), QuasiPolyBounded few ∧ ∀ J N : ℕ, 2 ^ (C * (J + 1)) ≤ N →
    ∃ R : Rounds, R.count ≤ C * J ∧ R.total ≤ 1 / N ∧
      ∀ (n s m : ℕ) (Ω I : Type) (cells : Ω → I → ℕ) (T : Ω → Bits N → (𝒯.Gen → Bits N) → ℤ),
        IsTemplate (code N) cells s m T → ∃ (𝓡 : Regions 𝒯 n (𝒯.V (n + J)) (Bits N) Ω) (cost : 𝓡.Label → ℕ),
          𝓡.IsDivision cost T (code N) cells R C (s * size N) (m + degree N) (few N)

/-- Regions exist, both when formulas read single bits and when they read whole tokens. -/
def Tower.DividesIntoRegions (𝒯 : Tower) : Prop :=
  (∃ size degree, QuasiPolyBounded size ∧ PolyBounded degree ∧ 𝒯.HasRegions bitCode size degree) ∧
    ∃ C, 𝒯.HasRegions wordCode (fun N => 2 ^ (C * N)) fun _ => C

end ThresholdCircuits
