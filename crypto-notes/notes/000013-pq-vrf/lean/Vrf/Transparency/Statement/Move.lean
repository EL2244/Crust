import Common.Prog
/-! # Labels must move (section 6)

The old labelling and all oracles are fixed. A key is seen through its labelling. The new key may be chosen after the entries. -/
noncomputable section
namespace Vrf.Transparency
open Common Finset
open scoped Classical

variable {U Y : Type} [Fintype U] [Nonempty U]

/-- The labelling `L` agrees with the old one on at most an `ε` share of the inputs. -/
def Private (old L : U → Y) (ε : ℝ) : Prop := (#{u | L u = old u} : ℝ) ≤ ε * Fintype.card U
/-- How many of the entries `x` keep their labels under `L`. -/
def staying {N : ℕ} (old L : U → Y) (x : Fin N → U) : ℕ := #{i | L (x i) = old (x i)}
/-- The probability, over `N` independent uniform entries, that some labelling in `keys` keeps at least `M` of them in place. -/
def stayChance (old : U → Y) (keys : Finset (U → Y)) (N M : ℕ) : ℝ :=
  ((unif (Fin N → U)).toOuterMeasure {x | ∃ L ∈ keys, M ≤ staying old L x}).toReal

/-- **Labels must move.** With at most `2^κ` private keys, the chance is at most `2^κ·C(N, M)·ε^M ≤ 2^κ·(eNε/M)^M`. -/
def MustMove : Prop :=
  ∀ (U Y : Type) [Fintype U] [Nonempty U] (old : U → Y) (keys : Finset (U → Y)) (κ N M : ℕ) (ε : ℝ), 0 ≤ ε →
    #keys ≤ 2 ^ κ → (∀ L ∈ keys, Private old L ε) →
    stayChance old keys N M ≤ 2 ^ κ * (N.choose M * ε ^ M) ∧ N.choose M * ε ^ M ≤ (Real.exp 1 * N * ε / M) ^ M
/-- The figure of README section 7: with 256-bit keys and a share of `2^-40`, more than 50 of `10^11` entries stay in place with
probability at most `2^-128`. -/
def MustMoveFigure : Prop :=
  ∀ (U Y : Type) [Fintype U] [Nonempty U] (old : U → Y) (keys : Finset (U → Y)),
    #keys ≤ 2 ^ 256 → (∀ L ∈ keys, Private old L (1 / 2 ^ 40)) → stayChance old keys (10 ^ 11) 51 ≤ 1 / 2 ^ 128

end Vrf.Transparency
