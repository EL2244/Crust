import RecursiveVerifier.Fold
import Region.NarrowFrontDefs
/-! The second table of the fold: index = row lane (6 bits), bit (6), row (g), block (b), word (8), selector (2). Definitions. -/
open Finset
namespace RecursiveVerifier
open TowerProofs
variable {K Cell : Type} [Field K]
def t6 {α} (g b : ℕ) (F : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → α) (i : ℕ) : α := t4 g b (F (i % 2 ^ 6) (i / 2 ^ 6 % 2 ^ 6)) (i / 2 ^ 6 / 2 ^ 6)
/-- the region's table on 12 + (g + b + 8 + 2) variables -/
def Mz (g b : ℕ) (M2 : ℕ → ℕ → ℕ → ℕ → ℕ → K) : ℕ → K := t6 g b fun l c x y z q => M2 q l x c (z + 256 * y)
/-- a weight: lane tables, points of row, block, word, selector table -/
def wz (g b : ℕ) (A B : ℕ → K) (x y z k : List K) : ℕ → K := t6 g b fun l c X Y Z q => A l * B c * (eqT x X * eqT y Y * eqT z Z * k.getD q 0)
/-- the blocks below n -/
def ltS (x r : List K) (n : ℕ) : K := ∑ i ∈ range n, eqT x i * eqT r i
namespace Fx
variable (P : Fx K Cell) (g : ℕ) (u a : K) (t w r : List K) (s : ℕ → K)
/-- true v3 and its weight; w, r = coins over words, blocks -/
def V3 : K := ∑ c ∈ range 64, mle (w ++ r.take P.s) (P.M3 u a t c) * s c
def w3 : ℕ → K := wz g P.s (P.N.lag u) s (t.take (8 + P.s)) (r.take P.s) w [a, a ^ 2, 1]
end Fx
end RecursiveVerifier
