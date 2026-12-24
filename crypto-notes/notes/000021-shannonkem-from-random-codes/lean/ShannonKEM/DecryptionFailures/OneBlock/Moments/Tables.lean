import ShannonKEM.DecryptionFailures.OneBlock.Moments.NearCodewords
/-! This file defines tables of scaled upper bounds for one inner block: for each clipped noise
weight, they bound its probability and the first and, optionally, second moments of the number of
wrong pairs of symbols near the received strings. `Line.Ok` and `Lines` say when such a table is
valid, and `Feeds` and `Diag` say that a computation supplies valid bounds. -/
noncomputable section
namespace ShannonKEM.Slots
open Classical Counting ReedSolomon NoiseLaw
variable {Ω : Type} {G b h u : ℕ} (l : ℕ) (w : Ω → ℕ) (σ : Fin G → Num h u → Symbol b)
/-- The parameters of a table. Each digit has `B` bits, and the scale is `2 ^ S`. Weights up to `d0`
count as `d0`, and weights from `d1` on count as `d1`. -/
structure Win where (B S d0 d1 : ℕ)
/-- A noise weight, clipped to the window of the table. -/
def Win.cl (v : Win) (x : ℕ) : ℕ := max v.d0 (min v.d1 x)
/-- The line of the table for one noise weight. It holds the bound `f` for the probability of that
weight, the bounds `a` for the first moments and, if `two` is true, the bounds `p` and `q` for the
second moments. -/
structure Line where
  (f q : ℕ)
  (a p : V)
  two : Bool
/-- The line holds upper bounds, scaled by `2 ^ v.S`, on the probability of the clipped noise weight
`d` and on the moments at that weight. -/
def Line.Ok (v : Win) (d : ℕ) (x : Line) : Prop := (Pr fun ξ : Cols Ω G b l => v.cl (wt l w ξ) = d) * 2 ^ v.S ≤ x.f ∧ ∃ A P, NoiseLaw.Has v.B x.a A ∧ NoiseLaw.Has v.B x.p P ∧
  (∀ y, y ≤ v.d1 → (avg fun ξ : Cols Ω G b l => ind (v.cl (wt l w ξ) = d) * (cn (Near l w σ ξ y) : ℕ)) * 2 ^ v.S ≤ A y) ∧
  (x.two = true → v.d0 < d → d < v.d1 → (m2 l w σ d d d + m2 l w σ d (d + 1) (d + 1)) * 2 ^ v.S ≤ x.q ∧ ∀ y, y ≤ d → (m2 l w σ d y d + m2 l w σ d y (d + 1)) * 2 ^ v.S ≤ P y)
/-- The list holds valid lines for the weights `d`, `d + 1`, ..., `v.d1`, in this order. -/
def Lines (v : Win) : ℕ → List Line → Prop
  | d, [] => v.d1 < d
  | d, x :: X => x.Ok l w σ v d ∧ Lines v (d + 1) X
variable (G b h u) (s : ℕ) (As : List (ℕ × ℕ × ℕ))
/-- The computation `run` passes valid lines on to its continuation. -/
def Feeds (v : Win) (run : (List Line → Bool) → Bool) : Prop := ∀ k, run k = true → ∃ X, k X = true ∧
  ∀ (Ω : Type) [Fintype Ω] [Nonempty Ω] (w : Ω → ℕ) (σ : Fin G → Num h u → Symbol b), WeightBounds w l s As → Mds σ → Lines l w σ v v.d0 X
/-- The analogue of `Feeds` for the mean number of wrong pairs of symbols whose distance is less
than the noise weight plus `j` minus `G * l`, for each `j ≤ n`. -/
def Diag (B S n : ℕ) (run : (V → Bool) → Bool) : Prop := ∀ k, run k = true → ∃ x A, k x = true ∧ NoiseLaw.Has B x A ∧
  ∀ (Ω : Type) [Fintype Ω] [Nonempty Ω] (w : Ω → ℕ) (σ : Fin G → Num h u → Symbol b), WeightBounds w l s As → Mds σ →
    ∀ j, j ≤ n → (avg fun ξ : Cols Ω G b l => ((cn (Near l w σ ξ (wt l w ξ + j - G * l)) : ℕ) : ℚ)) * 2 ^ S ≤ A j
end ShannonKEM.Slots
