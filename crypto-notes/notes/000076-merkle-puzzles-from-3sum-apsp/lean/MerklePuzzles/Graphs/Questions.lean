import MerklePuzzles.Definitions.Problems
import MerklePuzzles.Cost.Computes

/-!
# The two questions to which all the problems on graphs reduce

Both have to be answered for all weights of `O(log n)` bits, at the cost `n ^ (a + o(1))` and with negligible error.
Each part of the graph has `v` vertices.
-/

namespace MerklePuzzles

variable [Scale] [Model]

/-- Is there a `k`-clique of weight zero? -/
def FindsCliques (k : ℕ) (v : ℕ → ℕ) (good : Filter ℕ) (a : ℝ) : Prop :=
  ∀ (W : ℕ → ℕ) [Param W], Computes good a fun N (w : Weights k (v N) (W N)) => decide (∃ c, cliqueWeight w c = 0)

/-- Which edges lie in a triangle of weight zero? -/
def FindsTriangles (v : ℕ → ℕ) (good : Filter ℕ) (a : ℝ) : Prop :=
  ∀ (W : ℕ → ℕ) [Param W],
    Computes good a fun N (w : Weights 3 (v N) (W N)) (x y : Fin (v N)) => decide (∃ z, cliqueWeight w ![x, y, z] = 0)

end MerklePuzzles
