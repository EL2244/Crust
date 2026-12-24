import ShannonKEM.DecryptionFailures.Steps.BlockModel
/-! This file defines moments of the number of wrong pairs of symbols that are near the received
strings in one inner block. The moment `m1` counts the wrong pairs at distance less than `y`, and
`m2` counts the ordered choices of two different wrong pairs at distances less than `y` and `y'`,
respectively. Each is the average of its count times the indicator that the block has noise weight
`d`. -/
noncomputable section
namespace ShannonKEM.Slots
open Classical Counting ReedSolomon
variable {Ω : Type} {G b h u : ℕ} (l : ℕ) (w : Ω → ℕ) (σ : Fin G → Num h u → Symbol b)
/-- The distribution of `w` is at most `ψ` at every point. -/
def Point (ψ : ℕ → ℚ) : Prop := (∀ ω, w ω ≤ l) ∧ ∀ v, (Pr fun ω => w ω = v) ≤ ψ v
/-- What determines the distances in a block: the noise of each component, and the string of each
slot. -/
abbrev Cols (Ω : Type) (G b l : ℕ) : Type := (Fin G → Ω) × (Fin G → Symbol b → Fin l → Bit)
/-- The noise weight of the inner block is `wt`, and `Near` holds for the wrong pairs of symbols at
distance less than `y`. -/
def wt (ξ : Cols Ω G b l) : ℕ := ∑ c, w (ξ.1 c)
/-- The inner message `r` belongs to a wrong symbol, and its distance is below `y`. -/
def Near (ξ : Cols Ω G b l) (y : ℕ) (r : Num h u) : Prop := r.1 ≠ 0 ∧ dis (fun c => w (ξ.1 c)) σ ξ.2 r < y
/-- The expected number of near inner messages, on the event that the noise weight is `d`. -/
def m1 (d y : ℕ) : ℚ := avg fun ξ : Cols Ω G b l => ind (wt l w ξ = d) * (cn (Near l w σ ξ y) : ℕ)
/-- The same for ordered pairs of distinct inner messages, with distances below `y` and `y'`. -/
def m2 (d y y' : ℕ) : ℚ := avg fun ξ : Cols Ω G b l => ind (wt l w ξ = d) * (cn fun p : Num h u × Num h u => p.1 ≠ p.2 ∧ Near l w σ ξ y p.1 ∧ Near l w σ ξ y' p.2 : ℕ)
end ShannonKEM.Slots
