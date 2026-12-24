import Vrf.Transparency.Cipher.Statement.Trees
import Vrf.Transparency.Quantum.Statement.Modes
/-! # Theorems 2 and 4 in numbers

Twelve generations, lookups of three labels, `2^40` proofs and `2^20` counters or more. `W` bounds the work of every reduction, and
each assumption takes the value of its own game for an ideal primitive. -/
noncomputable section
namespace Vrf.Transparency.Post
/-- Hiding for one shape, on hashed trees with digests or on trees from a cipher, with the term for numbers that meet. -/
def shapeErr (trees : Bool) (W : ℝ) : ℝ := if trees then cipherErr (1 / 2 ^ 160) W (2 ^ 40) + (2 ^ 40) ^ 2 / 2 ^ 128 else
  hideErr (1 / 2 ^ 160) W (2 ^ 40) + Vole.chained (1812 + 3) (2 ^ 256) W (2 ^ 40)
/-- The bound is at most 1/2 up to the work `2^n`, and above it at `2^(n + 1)`. -/
def Reaches (b : ℝ → ℝ) (n : ℕ) : Prop := (∀ W, 0 ≤ W → W ≤ 2 ^ n → b W ≤ 1 / 2) ∧ 1 / 2 < b (2 ^ (n + 1))
/-- Five shapes and 48 steps in Theorem 2, six shapes and 24 steps with two on entry keys in Theorem 4. -/
def Totals : Prop := ∀ trees : Bool,
  Reaches (fun W => 2 * (5 * shapeErr trees W) + 24 * (4 / 2 ^ 184) + 48 * modeFigure 1 W) 110 ∧
  Reaches (fun W => 2 * (5 * shapeErr trees W) + 24 * (10 / 2 ^ 128) + 48 * √(W / 2 ^ 128)) (if trees then 113 else 114) ∧
  Reaches (fun W => 2 * (6 * shapeErr trees W) + 24 * (4 / 2 ^ 184) + 24 * modeFigure 1 W + 2 * modeFigure 4 W + 2 * (2 ^ 40) ^ 2 / 2 ^ 320)
    (if trees then 111 else 112)
/-- The audits on whole transcripts, with the values for second keys and for the tree's hash, and Theorem 3 at `ε_s = 2^-128`. The
numbered form serves `2^62` proofs, and not `2^63`. -/
def AuditTotals : Prop :=
  Reaches (fun W => 5 * (3 * W / 2 ^ 128) + W / 2 ^ 184 + (W ^ 2 + W) / 2 ^ 256) 123 ∧
  Reaches (fun W => 5 * (3 * W / 2 ^ 128) + 2 * W / 2 ^ 128 + (W ^ 2 + W) / 2 ^ 256) 122 ∧
  Reaches (fun W => 6 * (3 * W / 2 ^ 128) + W / 2 ^ 128 + W / 2 ^ 184) 122 ∧
  (∀ W n : ℝ, 0 ≤ W → W ≤ 2 ^ 100 → 0 ≤ n → n ≤ 2 ^ 62 → 12 * cipherErr (1 / 2 ^ 160) W n + 2 * n ^ 2 / 2 ^ 128 ≤ 1 / 2) ∧
  1 / 2 < 12 * cipherErr 0 0 (2 ^ 63) + 2 * (2 ^ 63) ^ 2 / 2 ^ 128
end Vrf.Transparency.Post
